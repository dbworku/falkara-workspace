import { Array, Option, Result, Schema } from 'effect';
import { UiStruct } from 'effect/ui';
import { HtmlCommand } from 'effect/ui/html';

import { canvas } from '#src/CanvasView';
import * as Design from '#src/Design';
import {
  EditorMessage,
  type EditorModel,
  type Entity,
  type Origin,
  type Toast,
  type View,
  boundsOf,
  boundsOfBox,
  fitOf,
  roomOf,
  isExpert,
  problemsOf,
  selectedBoxesOf,
} from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';
import type * as Palette from '#src/Palette';
import * as Typing from '#src/Typing';

/** The Command that fits the view to boxes of the design: it measures the canvas panel as the browser lays it out now, so that a fit right after the palette or the inspector folds, or the window is resized, takes the panel as it is, not as the browser last told of it, which it does only after the layout. */
export const fitting = (ids: ReadonlyArray<string>) =>
  HtmlCommand.measure(canvas, (rect) =>
    EditorMessage.CompletedMeasureFit({
      ids,
      panel: Option.match(rect, {
        onNone: () => null,
        onSome: (rect) => ({ x: rect.x, y: rect.y, width: rect.width, height: rect.height }),
      }),
    }),
  );

/** How many designs the history keeps before the one on the canvas, the oldest given up first, so that a long session keeps its model small. */
export const historyDepth = 100;

/** What recording a change of the design changes, of a kind or of none: the design as it stands joins the designs undo goes back to, and redo has nothing to go forward to; but a change of the same kind as the one just before it joins that one, so that a parameter written letter by letter, or a box moved key by key, is undone in one step. Every change leaves the start screen. */
export const recorded = (model: EditorModel, kind: string | null) =>
  ({
    history:
      kind !== null && kind === model.edit
        ? model.history
        : { past: [...model.history.past, model.design].slice(-historyDepth), future: [] },
    edit: kind,
    // A change of the design leaves the start screen, so that a canvas emptied again is blank.
    started: true,
  }) satisfies UiStruct.EvolveFields<EditorModel>;

/** How long a notification of a success stays before it goes by itself, in milliseconds, while the pointer does not rest on it. */
export const toastDuration = 4000;

/** What showing a notification changes: it joins the others, numbered after every one shown before, and one that says the same goes, so that a step repeated shows its outcome once. */
export const withToast = (
  model: EditorModel,
  kind: Toast['kind'],
  text: string,
  action: Toast['action'] = null,
) =>
  ({
    toasts: [
      ...model.toasts.filter((toast) => toast.text !== text),
      {
        id: model.toastCount + 1,
        kind,
        text,
        action,
        paused: false,
        remaining: toastDuration,
        shownAt: null,
      },
    ],
    toastCount: model.toastCount + 1,
  }) satisfies UiStruct.EvolveFields<EditorModel>;

/** What selecting a box or a wire alone changes, or nothing: no other box stays selected with it. */
export const selecting = (entity: Entity | null) =>
  ({ selected: entity, also: [] }) satisfies UiStruct.EvolveFields<EditorModel>;

/** What a step to a view the person asked for changes: the view, which the canvas glides to. */
export const gliding = (view: View) =>
  ({ view, gliding: true }) satisfies UiStruct.EvolveFields<EditorModel>;

/** What placing a box of a primitive at a place of the canvas changes, after a count of boxes placed before it: the design gains the box, numbered after every box placed before it so that no id is given twice, at the place, with every parameter of the primitive empty; the box is selected alone, so that the inspector shows it at once and the arrow keys move it; and the canvas highlights it as it appears, so that the eye finds it. */
export const withBox = (placed: number, primitive: Palette.Primitive, place: Design.Position) =>
  ({
    design: Design.add({
      id: `box-${placed + 1}`,
      primitive: primitive.name,
      position: place,
      parameters: Object.fromEntries(primitive.parameters.map(({ name }) => [name, ''])),
    }),
    placed: placed + 1,
    ...selecting({ _tag: 'Box', id: `box-${placed + 1}` }),
    inserted: `box-${placed + 1}`,
  }) satisfies UiStruct.EvolveFields<EditorModel>;

/** What deleting every selected box changes, in one step of the history: the design loses them and their wires, and nothing the person was doing keeps naming any of them. */
export const withoutSelection = (model: EditorModel) =>
  selectedBoxesOf(model).reduce<EditorModel>(
    (current, id) => UiStruct.evolve(current, withoutBox(id, current.design)),
    { ...model, ...recorded(model, null), also: [] },
  );

/** What clearing the canvas changes, in one step of the history, and nothing while it holds no box: the design loses every box and wire, nothing the person was doing on it stays, nor anything Lean said of it, and a notification says so, with the action that undoes it. The file keeps its name and the design its package, as a cleared design is one changed. */
export const withoutEverything = (model: EditorModel): EditorModel =>
  model.design.boxes.length === 0
    ? model
    : UiStruct.evolve(model, {
        ...recorded(model, null),
        design: (design) => ({ ...design, boxes: [], wires: [] }),
        ...selecting(null),
        connecting: null,
        drawing: null,
        renaming: null,
        draft: null,
        expanded: [],
        inserted: null,
        refused: null,
        check: null,
        problem: null,
        ...withToast(model, 'success', 'Cleared the canvas.', 'undo'),
      });

/** What undo changes: the design before the last change comes back, and the one on the canvas is what redo goes forward to; what the person was doing on the design changed is done with. Where no change came before, nothing. */
export const undone = (model: EditorModel): EditorModel =>
  Option.match(Array.last(model.history.past), {
    onNone: () => model,
    onSome: (design) =>
      UiStruct.evolve(model, {
        design,
        history: {
          past: model.history.past.slice(0, -1),
          future: [model.design, ...model.history.future],
        },
        edit: null,
        started: true,
        ...selecting(null),
        connecting: null,
        renaming: null,
        refused: null,
        inserted: null,
      }),
  });

/** The design the text of a design file holds, where it is one the editor could have made: a text the schema of the design file decodes, whose wires unify and close no loop through no delay, as the editor draws them by whether the checker elaborates the texts of Lean; else the reason it is not. A diagram of signals, `*.wiring.json`, is one such file. */
export const designOf = (text: string, expert: boolean): Result.Result<Design.Design, string> =>
  Schema.decodeResult(Design.DesignJson)(text).pipe(
    Result.mapError((error) => `The file holds no design: ${error.message}`),
    Result.flatMap((design) =>
      Typing.solve(design, expert).pipe(
        Result.mapBoth({
          onSuccess: () => design,
          onFailure: (refusal) =>
            `The wire from ${refusal.wire.from.port} of ${refusal.wire.from.box} into ${refusal.wire.to.port} of ${refusal.wire.to.box} ${refusal._tag === 'Mismatch' ? `does not unify: the output gives ${Typing.format(refusal.from)}, and the input takes ${Typing.format(refusal.to)}.` : 'closes a loop through no delay.'}`,
        }),
      ),
    ),
  );

/**
 * The change that opens the design of a file in place of the one on the canvas, the view fitted to its boxes but never larger than their own size, or from the origin at its own size while the browser has not given the size of the panel; nothing the person was doing to the design before stays, nor anything said of it. A box placed next is numbered after the highest number the file gives a box, so that no id is given twice.
 *
 * @param origin The repository the file was opened from, where it was.
 */
export const opened = (
  model: EditorModel,
  name: string,
  design: Design.Design,
  origin?: Origin,
) => ({
  ...recorded(model, null),
  design,
  placed: Math.max(
    0,
    ...design.boxes.map((box) =>
      /^box-[1-9][0-9]*$/.test(box.id) ? Number(box.id.slice('box-'.length)) : 0,
    ),
  ),
  ...selecting(null),
  connecting: null,
  dragging: null,
  drawing: null,
  dragged: false,
  renaming: null,
  view: Option.getOrElse(
    fitOf(
      model,
      design,
      design.boxes.map((box) => box.id),
      1,
    ),
    () => ({ x: 0, y: 0, zoom: 1 }),
  ),
  gliding: false,
  panning: null,
  file: origin === undefined ? { name, design } : { name, design, origin },
  draft: null,
  expanded: [],
  refused: null,
  check: null,
  problem: null,
  ...withToast(model, 'success', `Opened ${name}.`),
});

/** The change that says why a file was refused, the design on the canvas left as it is. */
export const refused = (model: EditorModel, name: string, reason: string) =>
  withToast(model, 'error', `Could not open ${name}. ${reason}`);

/** The boxes of ids with the wires between them, which a copy keeps. */
export const copyOf = (design: Design.Design, ids: ReadonlyArray<string>) => ({
  boxes: design.boxes.filter((box) => ids.includes(box.id)),
  wires: design.wires.filter((wire) => ids.includes(wire.from.box) && ids.includes(wire.to.box)),
});

/** What placing copied boxes again changes, in one step of the history: every box is placed anew, numbered after every box placed before, with its wires between the copies, its top left corner at a place drawn to the grid, or, where no place is given, the copy offset from where the boxes were copied; the copies are selected together. */
export const withCopy = (
  model: EditorModel,
  copy: NonNullable<EditorModel['clipboard']>,
  place: Design.Position | null,
) => {
  const corner = Geometry.union(copy.boxes.map(boundsOfBox));
  if (corner === undefined) return model;
  const offset =
    place === null
      ? { x: Geometry.copyOffset, y: Geometry.copyOffset }
      : {
          x: Geometry.snap(place).x - corner.x,
          y: Geometry.snap(place).y - corner.y,
        };
  const ids = Object.fromEntries(
    copy.boxes.map((box, index) => [box.id, `box-${model.placed + index + 1}`]),
  );
  const boxes = copy.boxes.map((box) => ({
    ...box,
    id: ids[box.id] ?? box.id,
    position: { x: box.position.x + offset.x, y: box.position.y + offset.y },
  }));
  return UiStruct.evolve(model, {
    ...recorded(model, null),
    design: (design) => ({
      ...design,
      boxes: [...design.boxes, ...boxes],
      wires: [
        ...design.wires,
        ...copy.wires.map((wire) => ({
          from: { box: ids[wire.from.box] ?? wire.from.box, port: wire.from.port },
          to: { box: ids[wire.to.box] ?? wire.to.box, port: wire.to.port },
        })),
      ],
    }),
    placed: model.placed + boxes.length,
    selected: Option.getOrNull(
      Option.map(Array.head(boxes), (box): Entity => ({ _tag: 'Box', id: box.id })),
    ),
    also: boxes.slice(1).map((box) => box.id),
  });
};

/** What stepping to a problem of the last check changes: the next after the one stepped to last, going round to the first; its box selected, or the wire into its port where one enters it, and the view gliding to it, no smaller than its own size, as large as the panel shows it whole; or, for a problem of the design as a whole, which no box names, a notification of it. */
export const withProblem = (model: EditorModel) => {
  const problems = problemsOf(model);
  if (problems.length === 0) return model;
  const index = ((model.problem ?? -1) + 1) % problems.length;
  const problem = problems[index];
  if (problem === undefined) return model;
  if (problem.box === undefined)
    return UiStruct.evolve(model, {
      problem: index,
      ...withToast(model, 'error', problem.message),
    });
  const entity: Entity = model.design.wires.some(
    (wire) => wire.to.box === problem.box && wire.to.port === problem.port,
  )
    ? { _tag: 'Wire', to: { box: problem.box, port: problem.port ?? '' } }
    : { _tag: 'Box', id: problem.box };
  return UiStruct.evolve(model, {
    problem: index,
    ...selecting(entity),
    ...Option.match(
      Option.map(
        Option.all([
          Option.fromNullishOr(model.panel),
          boundsOf(model.design, isExpert(model), entity),
        ]),
        ([panel, bounds]) =>
          Geometry.fit(bounds, roomOf(model, panel), Math.max(model.view.zoom, 1)),
      ),
      { onNone: () => ({}), onSome: gliding },
    ),
  });
};

/** What deleting the box of an id from a design changes: the design loses the box and its wires, and nothing the person was doing keeps naming either, the selection neither the box nor a wire of it, and no refusal a wire into or out of it. */
export const withoutBox = (id: string, design: Design.Design) =>
  ({
    design: Design.remove(id),
    selected: (selected) =>
      selected === null ||
      (selected._tag === 'Box'
        ? selected.id === id
        : selected.to.box === id ||
          design.wires.some(
            (wire) =>
              wire.from.box === id &&
              wire.to.box === selected.to.box &&
              wire.to.port === selected.to.port,
          ))
        ? null
        : selected,
    also: (also) => also.filter((other) => other !== id),
    connecting: (connecting) => (connecting?.box === id ? null : connecting),
    dragging: (dragging) => (dragging?.box === id ? null : dragging),
    drawing: (drawing) => (drawing?.from.box === id ? null : drawing),
    renaming: (renaming) => (renaming?.box === id ? null : renaming),
    hoveredWire: null,
    refused: (refused) =>
      refused?.wire.from.box === id || refused?.wire.to.box === id ? null : refused,
  }) satisfies UiStruct.EvolveFields<EditorModel>;

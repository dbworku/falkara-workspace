import { Clipboard } from '@effect/platform-browser';
import { Command, Component, Head, Subscription, UiStruct } from '@effect/ui';
import { HtmlCommand, HtmlFiles, HtmlSubscription } from '@effect/ui/html';
import {
  Array,
  Clock,
  Duration,
  Effect,
  Exit,
  Layer,
  Option,
  Result,
  Schema,
  Stream,
  Struct,
} from 'effect';
import { FetchHttpClient, HttpClient, HttpClientRequest, HttpClientResponse } from 'effect/http';

import { Capabilities } from '#src/Capabilities';
import * as Design from '#src/Design';
import * as Diagnostics from '#src/Diagnostics';
import {
  EditorDef,
  EditorMessage,
  type EditorModel,
  type Entity,
  type Pointer,
  type Toast,
  type View,
  type ZoomDirection,
  activeOf,
  aimedOf,
  boundsOf,
  boundsOfBox,
  boxName,
  boxAt,
  fitOf,
  groupKey,
  groupsOf,
  isOpen,
  itemsOf,
  invalidOf,
  isDirty,
  isRunOffered,
  marqueedOf,
  outlineActiveOf,
  outlineRowsOf,
  parameterTypeOf,
  placementOf,
  pointerOf,
  problemsOf,
  quickOptionsOf,
  rejectedOf,
  selectedBoxesOf,
  toCanvas,
} from '#src/EditorDefinition';
import {
  boxElement,
  canvas,
  fileItem,
  firstPort,
  menuItem,
  outlineName,
  outlineRow,
  paletteItem,
  quickAddField,
  refusalOf,
  renameField,
  searchField,
  view,
} from '#src/EditorView';
import * as Geometry from '#src/Geometry';
import * as Palette from '#src/Palette';
import * as Run from '#src/Run';
import { KeptJson, keep } from '#src/Session';
import { localStorage } from '#src/Storage';
import * as Typing from '#src/Typing';
import * as Value from '#src/Value';

/** The Command that fits the view to boxes of the design: it measures the canvas panel as the browser lays it out now, so that a fit right after the palette or the inspector folds, or the window is resized, takes the panel as it is, not as the browser last told of it, which it does only after the layout. */
const fitting = (ids: ReadonlyArray<string>) =>
  HtmlCommand.measure(canvas, (rect) =>
    EditorMessage.CompletedMeasureFit({
      ids,
      panel: Option.match(rect, {
        onNone: () => null,
        onSome: (rect) => ({ x: rect.x, y: rect.y, width: rect.width, height: rect.height }),
      }),
    }),
  );

/** The Command that zooms the view a way about the centre of the canvas panel: it works out the level to go to from the view as it is, the next level in or out, or the size of the canvas itself, and measures the panel, whose centre nothing else gives. */
const zoomAboutCentre = (view: View, direction: typeof ZoomDirection.Type) =>
  HtmlCommand.measure(canvas, (rect) =>
    EditorMessage.CompletedMeasureZoom({
      zoom:
        direction === 'reset'
          ? 1
          : direction === 'in'
            ? Option.getOrElse(
                Array.findFirst(Geometry.zoomLevels, (level) => level > view.zoom),
                () => Geometry.maximumZoom,
              )
            : Option.getOrElse(
                Array.findLast(Geometry.zoomLevels, (level) => level < view.zoom),
                () => Geometry.minimumZoom,
              ),
      centre: Option.match(rect, {
        onNone: () => null,
        onSome: (rect) => ({ x: rect.width / 2, y: rect.height / 2 }),
      }),
    }),
  );

/**
 * How the view is shown while pointers press the canvas, from how it was and where they were as the last of them pressed. One pointer pans it by how far it went. Two, as two fingers, zoom it by how far apart they went, within the smallest and the largest zoom, and pan it by how far their midpoint went, so that the point of the canvas that lay between them stays between them; they wait for the panel to be measured, which places their midpoint in the panel, and two that pressed at one place zoom nothing.
 */
const pannedView = (
  panning: NonNullable<EditorModel['panning']>,
  pointers: ReadonlyArray<Pointer>,
): View => {
  const [firstAnchor, secondAnchor] = panning.anchor;
  const [first, second] = pointers;
  if (firstAnchor === undefined || first === undefined) return panning.from;
  if (secondAnchor === undefined || second === undefined) {
    return {
      x: panning.from.x + first.x - firstAnchor.x,
      y: panning.from.y + first.y - firstAnchor.y,
      zoom: panning.from.zoom,
    };
  }
  if (panning.origin === null) return panning.from;
  const apart = Math.hypot(secondAnchor.x - firstAnchor.x, secondAnchor.y - firstAnchor.y);
  const zoom =
    apart === 0
      ? panning.from.zoom
      : Math.min(
          Math.max(
            (panning.from.zoom * Math.hypot(second.x - first.x, second.y - first.y)) / apart,
            Geometry.minimumZoom,
          ),
          Geometry.maximumZoom,
        );
  // The point of the canvas between the pointers as they pressed, and where their midpoint is now in the panel.
  const between = {
    x:
      ((firstAnchor.x + secondAnchor.x) / 2 - panning.origin.x - panning.from.x) /
      panning.from.zoom,
    y:
      ((firstAnchor.y + secondAnchor.y) / 2 - panning.origin.y - panning.from.y) /
      panning.from.zoom,
  };
  return {
    x: (first.x + second.x) / 2 - panning.origin.x - between.x * zoom,
    y: (first.y + second.y) / 2 - panning.origin.y - between.y * zoom,
    zoom,
  };
};

/** How many designs the history keeps before the one on the canvas, the oldest given up first, so that a long session keeps its model small. */
const historyDepth = 100;

/** What recording a change of the design changes, of a kind or of none: the design as it stands joins the designs undo goes back to, and redo has nothing to go forward to; but a change of the same kind as the one just before it joins that one, so that a parameter written letter by letter, or a box moved key by key, is undone in one step. */
const recorded = (model: EditorModel, kind: string | null) =>
  ({
    history:
      kind !== null && kind === model.edit
        ? model.history
        : { past: [...model.history.past, model.design].slice(-historyDepth), future: [] },
    edit: kind,
  }) satisfies UiStruct.EvolveFields<EditorModel>;

/** How long a notification of a success stays before it goes by itself, in milliseconds, while the pointer does not rest on it. */
const toastDuration = 4000;

/** What showing a notification changes: it joins the others, numbered after every one shown before, and one that says the same goes, so that a step repeated shows its outcome once. */
const withToast = (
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
const selecting = (entity: Entity | null) =>
  ({ selected: entity, also: [] }) satisfies UiStruct.EvolveFields<EditorModel>;

/** What a step to a view the person asked for changes: the view, which the canvas glides to. */
const gliding = (view: View) =>
  ({ view, gliding: true }) satisfies UiStruct.EvolveFields<EditorModel>;

/** What placing a box of a primitive at a place of the canvas changes, after a count of boxes placed before it: the design gains the box, numbered after every box placed before it so that no id is given twice, at the place, with every parameter of the primitive empty; the box is selected alone, so that the inspector shows it at once and the arrow keys move it; and the canvas highlights it as it appears, so that the eye finds it. */
const withBox = (placed: number, primitive: Palette.Primitive, place: Design.Position) =>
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

/** What placing a box of the option of the quick search at the place it was opened changes, in one step of the history: the box with the middle of its header at the place, drawn to the grid, as a box dropped from the palette lies; or, where a wire was released there, with the input port the wire enters at the place, and the wire drawn into it. The search closes. */
const withQuickBox = (
  model: EditorModel,
  quickAdd: NonNullable<EditorModel['quickAdd']>,
  option: { readonly primitive: Palette.Primitive; readonly port: string | null },
) => {
  // The row of the input port the wire enters, among the inputs of the box as the design with it places it.
  const index = Option.match(
    Palette.ofBox(
      [...model.design.boxes, { primitive: option.primitive.name }],
      option.primitive.name,
    ),
    {
      onNone: () => -1,
      onSome: (placed) => placed.inputs.findIndex((port) => port.name === option.port),
    },
  );
  const place = Geometry.snap(
    quickAdd.from === null || index < 0
      ? {
          x: quickAdd.at.x - Geometry.boxWidth / 2,
          y: quickAdd.at.y - Geometry.headerHeight / 2,
        }
      : {
          x: quickAdd.at.x,
          y: quickAdd.at.y - Geometry.headerHeight - Geometry.portHeight * (index + 0.5),
        },
  );
  const placedBox = withBox(model.placed, option.primitive, place);
  const design = placedBox.design(model.design);
  return {
    ...recorded(model, null),
    ...placedBox,
    design:
      quickAdd.from === null || option.port === null
        ? design
        : Design.connect({
            from: quickAdd.from,
            to: { box: `box-${model.placed + 1}`, port: option.port },
          })(design),
    quickAdd: null,
  } satisfies UiStruct.EvolveFields<EditorModel>;
};

/** What deleting every selected box changes, in one step of the history: the design loses them and their wires, and nothing the person was doing keeps naming any of them. */
const withoutSelection = (model: EditorModel) =>
  selectedBoxesOf(model).reduce<EditorModel>(
    (current, id) => UiStruct.evolve(current, withoutBox(id, current.design)),
    { ...model, ...recorded(model, null), also: [] },
  );

/** The boxes of ids with the wires between them, which a copy keeps. */
const copyOf = (design: Design.Design, ids: ReadonlyArray<string>) => ({
  boxes: design.boxes.filter((box) => ids.includes(box.id)),
  wires: design.wires.filter((wire) => ids.includes(wire.from.box) && ids.includes(wire.to.box)),
});

/** What placing copied boxes again changes, in one step of the history: every box is placed anew, numbered after every box placed before, with its wires between the copies, its top left corner at a place drawn to the grid, or, where no place is given, the copy offset from where the boxes were copied; the copies are selected together. */
const withCopy = (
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
const withProblem = (model: EditorModel) => {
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
        Option.all([Option.fromNullishOr(model.panel), boundsOf(model.design, entity)]),
        ([panel, bounds]) => Geometry.fit(bounds, panel, Math.max(model.view.zoom, 1)),
      ),
      { onNone: () => ({}), onSome: gliding },
    ),
  });
};

/** Where a box of a primitive chosen in the palette is placed: in the middle of the view where the browser has given the size of the canvas panel, else a little down and to the right of the last from the top left corner of the view; on the grid, and moved down and to the right by two steps until no box of the design lies exactly there, so that it never hides one. */
const insertionOf = (model: EditorModel, primitive: Palette.Primitive): Design.Position => {
  const start = Geometry.snap(
    model.panel === null
      ? {
          x:
            -model.view.x / model.view.zoom +
            Geometry.firstBoxOffset +
            Geometry.nextBoxOffset * (model.placed % Geometry.nextBoxCount),
          y:
            -model.view.y / model.view.zoom +
            Geometry.firstBoxOffset +
            Geometry.nextBoxOffset * (model.placed % Geometry.nextBoxCount),
        }
      : {
          x: (model.panel.width / 2 - model.view.x) / model.view.zoom - Geometry.boxWidth / 2,
          y:
            (model.panel.height / 2 - model.view.y) / model.view.zoom -
            (Geometry.headerHeight +
              Geometry.portHeight * Math.max(primitive.inputs.length, primitive.outputs.length)) /
              2,
        },
  );
  // The first place down the diagonal from the start where no box lies exactly; there is one among as many places as there are boxes and one more.
  return Option.getOrElse(
    Array.findFirst(
      Array.makeBy(model.design.boxes.length + 1, (step) => ({
        x: start.x + Geometry.nextBoxOffset * step,
        y: start.y + Geometry.nextBoxOffset * step,
      })),
      (place) =>
        !model.design.boxes.some((box) => box.position.x === place.x && box.position.y === place.y),
    ),
    () => start,
  );
};

/** What drawing a wire into the design of the editor changes, when the types of the design with the wire unify and the wire closes no loop through no delay: the design gains the wire, in one step of the history, and the wire is selected, so that the inspector shows it at once, and no refusal stands. Otherwise the design stays as it is and keeps the refusal of the wire, which the canvas announces and the inspector shows. */
const withWire = (model: EditorModel, wire: Design.Wire) =>
  Result.match(Typing.solve(Design.connect(wire)(model.design)), {
    onSuccess: () =>
      ({
        ...recorded(model, null),
        design: Design.connect(wire),
        ...selecting({ _tag: 'Wire', to: wire.to }),
        refused: null,
      }) satisfies UiStruct.EvolveFields<EditorModel>,
    onFailure: (refusal) =>
      ({
        refused: refusal,
        ...withToast(model, 'error', refusalOf(model.design, refusal)),
      }) satisfies UiStruct.EvolveFields<EditorModel>,
  });

/** What deleting the box of an id from a design changes: the design loses the box and its wires, and nothing the person was doing keeps naming either, the selection neither the box nor a wire of it, and no refusal a wire into or out of it. */
const withoutBox = (id: string, design: Design.Design) =>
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

/** The Command that writes the text of the design file to the clipboard, and says whether the clipboard took it. It reaches the clipboard through the service of Effect, so that a test gives it one of its own. */
export class CopyDesign extends Command.Service<CopyDesign>()('editor/CopyDesign', {
  args: { json: Schema.String },
  success: EditorMessage,
}) {
  static readonly layer = this.toLayer(
    Effect.gen(function* () {
      const clipboard = yield* Clipboard.Clipboard;
      return ({ json }) =>
        clipboard.writeString(json).pipe(
          Effect.match({
            onSuccess: () => EditorMessage.SucceededCopyDesign({ json }),
            onFailure: () => EditorMessage.FailedCopyDesign({ json }),
          }),
        );
    }),
  );
}

/** The Command that reads a design file the person chose and says whether it holds a design the editor could have made: a text the schema of the design file decodes, whose wires unify and close no loop through no delay, as the editor draws them. A diagram of signals, `*.wiring.json`, is one such file. A file read anew interrupts the read before it, so that the last file chosen is the one opened. */
export const OpenDesign = Command.make(
  'editor/OpenDesign',
  { args: { file: Schema.instanceOf(File) }, mode: 'switch' },
  ({ file }) =>
    HtmlFiles.readAsText(file).pipe(
      Effect.flatMap(Schema.decodeEffect(Design.DesignJson)),
      Effect.match({
        onFailure: (error) =>
          EditorMessage.RefusedDesign({
            name: file.name,
            reason:
              error._tag === 'FileReadError'
                ? 'The browser could not read the file.'
                : `The file holds no design: ${error.message}`,
          }),
        onSuccess: (design) =>
          Result.match(Typing.solve(design), {
            onSuccess: () => EditorMessage.OpenedDesign({ name: file.name, design }),
            onFailure: (refusal) =>
              EditorMessage.RefusedDesign({
                name: file.name,
                reason: `The wire from ${refusal.wire.from.port} of ${refusal.wire.from.box} into ${refusal.wire.to.port} of ${refusal.wire.to.box} ${refusal._tag === 'Mismatch' ? `does not unify: the output gives ${Typing.format(refusal.from)}, and the input takes ${Typing.format(refusal.to)}.` : 'closes a loop through no delay.'}`,
              }),
          }),
      }),
    ),
);

/** The Command that gives the browser the text of a design to keep as a file of a name, which the browser saves where the person keeps downloads, and says the file keeps the design. */
export const SaveDesign = Command.make(
  'editor/SaveDesign',
  { args: { name: Schema.String, json: Schema.String, design: Design.Design } },
  ({ name, json, design }) =>
    HtmlFiles.download(new File([json], name, { type: 'application/json' })).pipe(
      Effect.as(EditorMessage.SavedDesign({ name, design })),
    ),
);

/** The Command that saves the design as it stands, to the file it was last opened from or saved to, or to `Untitled.design.json` while it has none; a design that has no text, which the editor never makes, saves nothing. */
const saveOf = (model: EditorModel) =>
  Exit.match(Design.toJson(model.design), {
    onFailure: () => Option.none(),
    onSuccess: (json) =>
      Option.some(
        SaveDesign.make({
          name: model.file?.name ?? 'Untitled.design.json',
          json,
          design: model.design,
        }),
      ),
  });

/** The Command that has a checker check a design, and run its program where it is to: it posts the design file to `/design/check`, which the checker answers with the diagnostics of the design, or to `/design/run`, which the development server answers with the diagnostics and the first elements of every stream of the program, and says what came back, or why nothing did. The design goes by a name, the name of its file without its extensions where that is a name the checker takes, a letter and then letters, digits and underscores, 64 at most, so that its diagnostics name it as its file does. It reaches the checker through the HTTP client of Effect, so that a test gives it diagnostics of its own. */
export class CheckDesign extends Command.Service<CheckDesign>()('editor/CheckDesign', {
  args: { design: Design.Design, run: Schema.Boolean, file: Schema.NullOr(Schema.String) },
  success: EditorMessage,
}) {
  /** The Command over the HTTP client of Effect, whose answer must have a status of success and be the answer of the development server or the diagnostics alone, as the checker of production answers, which give no outputs. */
  static readonly layer = this.toLayer(
    Effect.gen(function* () {
      const client = (yield* HttpClient.HttpClient).pipe(HttpClient.filterStatusOk);
      return ({ design, run, file }) =>
        Schema.encodeEffect(Design.DesignJson)(design).pipe(
          Effect.flatMap((json) =>
            client.execute(
              HttpClientRequest.post(run ? '/design/run' : '/design/check').pipe(
                HttpClientRequest.bodyText(json, 'application/json'),
                (request) =>
                  Option.match(
                    Option.filter(Option.fromNullishOr(file?.split('.')[0]), (name) =>
                      /^[A-Za-z][A-Za-z0-9_]{0,63}$/.test(name),
                    ),
                    {
                      onNone: () => request,
                      onSome: (name) => HttpClientRequest.setUrlParam(request, 'name', name),
                    },
                  ),
              ),
            ),
          ),
          Effect.flatMap(HttpClientResponse.schemaBodyJson(Diagnostics.Answered)),
          Effect.matchEffect({
            onSuccess: (answer) =>
              'diagnostics' in answer
                ? Effect.succeed(EditorMessage.SucceededCheckDesign(answer))
                : // The checker of production gives the run of a diagram it accepts, which the editor runs where the design is to run, and checks against the kernel of Lean.
                  Option.match(
                    Option.filter(Option.fromNullishOr(answer.run), () => run),
                    {
                      onNone: () =>
                        Effect.succeed(
                          EditorMessage.SucceededCheckDesign({
                            diagnostics: answer,
                            outputs: null,
                          }),
                        ),
                      onSome: (given) =>
                        Run.run(design, given).pipe(
                          Effect.match({
                            onSuccess: (outputs) =>
                              EditorMessage.SucceededCheckDesign({
                                diagnostics: answer,
                                outputs: Run.outputsOf(design, outputs),
                              }),
                            onFailure: (fault) =>
                              EditorMessage.FaultedRunDesign({
                                diagnostics: answer,
                                fault: fault.reason,
                              }),
                          }),
                        ),
                    },
                  ),
            onFailure: (error) =>
              Effect.succeed(EditorMessage.FailedCheckDesign({ reason: error.message })),
          }),
        );
    }),
  );

  /** The Command over diagnostics and outputs given in place of the translator and the program, which it answers every design with, the outputs only where the design is run, for a test. */
  static readonly layerTest = (
    diagnostics: Diagnostics.Diagnostics,
    outputs: Diagnostics.Outputs = {},
  ) =>
    this.toLayer(({ run }) =>
      Effect.succeed(
        EditorMessage.SucceededCheckDesign({ diagnostics, outputs: run ? outputs : null }),
      ),
    );

  /** The Command over diagnostics given in place of the checker, whose every run is at fault for a reason, as a run that differs from the kernel of Lean is, for a test. */
  static readonly layerFaulted = (diagnostics: Diagnostics.Diagnostics, fault: string) =>
    this.toLayer(({ run }) =>
      Effect.succeed(
        run
          ? EditorMessage.FaultedRunDesign({ diagnostics, fault })
          : EditorMessage.SucceededCheckDesign({ diagnostics, outputs: null }),
      ),
    );
}

/**
 * The editor without the Layers it provides itself, for a test that provides its own. The palette is searched and its groups opened and closed, and a primitive is pinned to its first group; a primitive chosen in the palette places a box of it on the canvas, and one dragged from the palette places it where it is released, the box following the pointer as one moved does; a box is selected by a click, by focus or from the inspector, moved by dragging its header, drawn to the grid as it follows the pointer, or on the grid by the arrow keys, and deleted by Delete or from the inspector; a wire is drawn by dragging from an output port to an input port of another box, or by choosing the one and then the other, as the keyboard does, is refused where the types of the design with it do not unify, and is selected by a click or from the inspector and removed by Delete or from the inspector. A design file is opened from the inspector, in place of the design on the canvas, when it holds a design the editor could have made. The design is checked by Lean, or checked and run, from the bar over the canvas, and what Lean refuses is marked on the canvas and said in the inspector until the design changes. The view is panned by dragging the canvas or by the arrow keys on it, and zoomed by its buttons, by keys and by a pinch. Everything it holds beyond the design is what the person is doing at the moment.
 */
export const EditorNoDeps = EditorDef.make({
  init: () => ({
    design: Design.empty,
    placed: 0,
    selected: null,
    also: [],
    connecting: null,
    dragging: null,
    guides: [],
    marquee: null,
    cursor: null,
    spaceHeld: false,
    hoveredWire: null,
    quickAdd: null,
    menu: null,
    zoomMenu: false,
    renaming: null,
    clipboard: null,
    toasts: [],
    toastCount: 0,
    problem: null,
    gliding: false,
    drawing: null,
    dragged: false,
    placing: null,
    search: '',
    collapsed: [],
    pinned: [],
    active: null,
    paletteWidth: Geometry.paletteWidths.initial,
    rail: false,
    resizing: null,
    panel: null,
    inserted: null,
    history: { past: [], future: [] },
    edit: null,
    view: { x: 0, y: 0, zoom: 1 },
    panning: null,
    file: null,
    fileMenu: false,
    dialog: null,
    expanded: [],
    outlineActive: null,
    outlineFilter: '',
    highlighted: null,
    draft: null,
    inspectorWidth: Geometry.inspectorWidths.initial,
    inspectorFolded: false,
    resizingInspector: null,
    refused: null,
    check: null,
    capabilities: null,
  }),
  update: {
    // A box of the primitive where `insertionOf` places it, in view however the canvas is panned and zoomed, in one step of the history. A name the palette does not offer places nothing. The click a pointer sends as it ends a drag places nothing of its own: the drag placed its box, or gave it up.
    ClickedPrimitive: ($, { primitive, pointer }) =>
      pointer && $.model.dragged
        ? $.evolve({ dragged: false })
        : Option.match(Palette.find(primitive), {
            onNone: () => $.model,
            onSome: (found) =>
              $.evolve({
                ...withBox($.model.placed, found, insertionOf($.model, found)),
                ...recorded($.model, null),
              }),
          }),
    // The press may become a drag that places a box.
    PressedPrimitive: ($, { primitive, x, y }) =>
      $.evolve({
        placing: { primitive, press: { x, y }, pointer: { x, y }, panel: null },
        dragged: false,
      }),
    CompletedMeasurePlacing: ($, { panel }) =>
      $.evolve({ placing: (placing) => (placing === null ? null : { ...placing, panel }) }),
    // The box follows the pointer once it goes farther than the drag threshold from where it pressed, which makes the press a drag. A pointer event says where the pointer is in the viewport alone, so the canvas panel is measured then, which tells whether the pointer is over the canvas and with the view places it there; a press that stays a click measures nothing.
    MovedPrimitive: ($, { x, y }) =>
      $.model.placing === null
        ? $.model
        : $.model.dragged ||
            Math.hypot(x - $.model.placing.press.x, y - $.model.placing.press.y) <=
              Geometry.dragThreshold
          ? $.evolve({ placing: { ...$.model.placing, pointer: { x, y } } })
          : $.evolve({ placing: { ...$.model.placing, pointer: { x, y } }, dragged: true }).run(
              HtmlCommand.measure(canvas, (rect) =>
                EditorMessage.CompletedMeasurePlacing({
                  panel: Option.match(rect, {
                    onNone: () => null,
                    onSome: (rect) => ({
                      x: rect.x,
                      y: rect.y,
                      width: rect.width,
                      height: rect.height,
                    }),
                  }),
                }),
              ),
            ),
    // A drag released over the canvas places the box where it followed the pointer to; released anywhere else, it places nothing. A press that never became a drag is a click, which the browser sends next. A name the palette does not offer places nothing.
    ReleasedPrimitive: ($, { x, y }) =>
      $.model.placing === null
        ? $.model
        : Option.match(
            Option.all([
              Palette.find($.model.placing.primitive),
              placementOf({ ...$.model, placing: { ...$.model.placing, pointer: { x, y } } }),
            ]),
            {
              onNone: () => $.evolve({ placing: null }),
              onSome: ([found, place]) =>
                $.evolve({
                  ...withBox($.model.placed, found, place),
                  ...recorded($.model, null),
                  placing: null,
                }),
            },
          ),
    CancelledPrimitive: ($) => $.evolve({ placing: null, dragged: false }),
    UpdatedSearch: ($, { search }) => $.evolve({ search }),
    PressedSearchKey: ($) =>
      $.run(HtmlCommand.Focus.make({ ref: searchField }).pipe(Command.asNoop)),
    // The first primitive the palette shows for the search, at the top of its first group, is placed as a click on it places it, so that a box is found and placed without leaving the keyboard; a search that shows none places nothing.
    SubmittedSearch: ($) =>
      Option.match(
        Array.findFirst(
          groupsOf($.model).flatMap(({ primitives }) => primitives),
          () => true,
        ),
        {
          onNone: () => $.model,
          onSome: (primitive) =>
            $.evolve({
              ...withBox($.model.placed, primitive, insertionOf($.model, primitive)),
              ...recorded($.model, null),
            }),
        },
      ),
    // Arrow down goes from the search to the first row it shows.
    PressedSearchDown: ($) =>
      Option.match(
        Array.findFirst(itemsOf($.model), ({ primitive }) => primitive !== null),
        {
          onNone: () => $.model,
          onSome: ({ key }) =>
            $.evolve({ active: key }).run(
              HtmlCommand.Focus.make({ ref: paletteItem(key) }).pipe(Command.asNoop),
            ),
        },
      ),
    // Escape in the search clears it and gives focus back to the canvas, where the work is.
    PressedSearchEscape: ($) =>
      $.evolve({ search: '' }).run(HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop)),
    // The button that clears the search is gone with the search, so focus stays in the search, to write another.
    ClickedClearSearch: ($) =>
      $.evolve({ search: '' }).run(
        HtmlCommand.Focus.make({ ref: searchField }).pipe(Command.asNoop),
      ),
    ToggledGroup: ($, { group, open }) =>
      $.evolve({
        collapsed: (collapsed) =>
          open
            ? collapsed.filter((closed) => closed !== group)
            : [...collapsed.filter((closed) => closed !== group), group],
      }),
    // A pinned primitive is unpinned, and any other pinned after the others; either way it keeps its row in its category, so that no row there moves.
    ClickedPin: ($, { primitive }) =>
      $.evolve({
        pinned: (pinned) =>
          pinned.includes(primitive)
            ? pinned.filter((name) => name !== primitive)
            : [...pinned, primitive],
      }),
    FocusedPaletteItem: ($, { key }) => $.evolve({ active: key }),
    // The keys of the list of the palette, which is one stop of the order of focus: the arrows up and down, Home and End move between its items; the arrow left goes from a row to its group and closes an open group, and the arrow right opens a closed group and goes from an open one to its first row; P pins or unpins the primitive of a row; and any other letter or digit goes to the next row whose title starts with it. A group stays open while a search shows it.
    PressedPaletteKey: ($, { key }) => {
      const items = itemsOf($.model);
      const index = Math.max(
        items.findIndex((item) => item.key === activeOf($.model)),
        0,
      );
      const current = items[index];
      // Focus goes to an item, which becomes the active one.
      const goTo = (target: (typeof items)[number] | undefined) =>
        target === undefined
          ? $.model
          : $.evolve({ active: target.key }).run(
              HtmlCommand.Focus.make({ ref: paletteItem(target.key) }).pipe(Command.asNoop),
            );
      if (current === undefined) return $.model;
      if (key === 'ArrowDown') return goTo(items[index + 1]);
      if (key === 'ArrowUp') return goTo(items[index - 1]);
      if (key === 'Home') return goTo(items[0]);
      if (key === 'End') return goTo(items.at(-1));
      if (key === 'ArrowLeft')
        return current.primitive !== null
          ? goTo(items.find((item) => item.key === groupKey(current.group)))
          : $.model.search.trim() === '' && isOpen($.model, current.group)
            ? $.evolve({ collapsed: (collapsed) => [...collapsed, current.group] })
            : $.model;
      if (key === 'ArrowRight')
        return current.primitive === null && !isOpen($.model, current.group)
          ? $.evolve({
              collapsed: (collapsed) => collapsed.filter((closed) => closed !== current.group),
            })
          : current.primitive === null
            ? goTo(items[index + 1])
            : $.model;
      if (key.toLowerCase() === 'p')
        return current.primitive === null
          ? $.model
          : $.evolve({
              pinned: (pinned) =>
                current.primitive === null
                  ? pinned
                  : pinned.includes(current.primitive.name)
                    ? pinned.filter((name) => name !== current.primitive?.name)
                    : [...pinned, current.primitive.name],
            });
      // The next row after the active one, going round to the first, whose title starts with the letter.
      return goTo(
        [...items.slice(index + 1), ...items.slice(0, index + 1)].find(
          (item) => item.primitive?.title.toLowerCase().startsWith(key.toLowerCase()) === true,
        ),
      );
    },
    // The edge of the palette follows the pointer from where it pressed, between the narrowest and the widest the palette is.
    PressedPaletteEdge: ($, { x }) =>
      $.evolve({ resizing: { pointer: x, from: $.model.paletteWidth } }),
    MovedPaletteEdge: ($, { x }) =>
      $.model.resizing === null
        ? $.model
        : $.evolve({
            paletteWidth: Math.min(
              Math.max(
                $.model.resizing.from + x - $.model.resizing.pointer,
                Geometry.paletteWidths.minimum,
              ),
              Geometry.paletteWidths.maximum,
            ),
          }),
    ReleasedPaletteEdge: ($) => $.evolve({ resizing: null }),
    PressedPaletteEdgeArrow: ($, { key }) =>
      key === 'ArrowLeft' || key === 'ArrowRight'
        ? $.evolve({
            paletteWidth: Math.min(
              Math.max(
                $.model.paletteWidth + (key === 'ArrowLeft' ? -1 : 1) * Geometry.gridStep,
                Geometry.paletteWidths.minimum,
              ),
              Geometry.paletteWidths.maximum,
            ),
          })
        : $.model,
    ToggledRail: ($) => $.evolve({ rail: (rail) => !rail }),
    ResizedCanvas: ($, panel) => $.evolve({ panel }),
    // A wheel with Command or Control, or a pinch of a trackpad, zooms the view about the point under the pointer, within the smallest and the largest zoom; a wheel alone, or two fingers on a trackpad, pans it, as a page scrolls. Either follows the hand at once.
    WheeledCanvas: ($, { x, y, dx, dy, zoom }) =>
      $.evolve({
        view: (view) =>
          zoom
            ? Geometry.zoomAbout(
                view,
                Math.min(
                  Math.max(
                    view.zoom * Math.exp(-dy * Geometry.wheelZoomRate),
                    Geometry.minimumZoom,
                  ),
                  Geometry.maximumZoom,
                ),
                { x: x - ($.model.panel?.x ?? 0), y: y - ($.model.panel?.y ?? 0) },
              )
            : { x: view.x - dx, y: view.y - dy, zoom: view.zoom },
        gliding: false,
        menu: null,
        zoomMenu: false,
      }),
    PressedSpace: ($) => $.evolve({ spaceHeld: true }),
    ReleasedSpace: ($) => $.evolve({ spaceHeld: false }),
    MovedOverCanvas: ($, point) => $.evolve({ cursor: toCanvas($.model, point) }),
    LeftCanvas: ($) => $.evolve({ cursor: null }),
    // A double click where no box lies opens the quick search there.
    DoubleClickedCanvas: ($, point) =>
      $.evolve({
        quickAdd: { at: toCanvas($.model, point), query: '', active: 0, from: null },
        menu: null,
      }).run(HtmlCommand.Focus.make({ ref: quickAddField }).pipe(Command.asNoop)),
    // Tab steps the selection to the next box in the order a page is read, by rows from the top and in a row from the left, and Shift and Tab to the one before, each focused; past the last, or before the first, focus leaves the boxes, Tab to what follows the canvas and Shift and Tab to the canvas itself. With nothing selected, Tab opens the quick search in the middle of the view, from which Tab goes on to the first box.
    PressedCanvasTab: ($, { shift }) => {
      const order = [...$.model.design.boxes]
        .sort((a, b) => a.position.y - b.position.y || a.position.x - b.position.x)
        .map((box) => box.id);
      const current = $.model.selected?._tag === 'Box' ? order.indexOf($.model.selected.id) : -1;
      if ($.model.selected === null && !shift)
        return $.evolve({
          quickAdd: {
            at: toCanvas($.model, {
              x: ($.model.panel?.x ?? 0) + ($.model.panel?.width ?? 0) / 2,
              y: ($.model.panel?.y ?? 0) + ($.model.panel?.height ?? 0) / 2,
            }),
            query: '',
            active: 0,
            from: null,
          },
        }).run(HtmlCommand.Focus.make({ ref: quickAddField }).pipe(Command.asNoop));
      const next = order[shift ? current - 1 : current + 1];
      return next === undefined
        ? shift
          ? $.evolve(selecting(null)).run(
              HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop),
            )
          : $.model
        : $.evolve(selecting({ _tag: 'Box', id: next })).run(
            HtmlCommand.Focus.make({ ref: boxElement(next) }).pipe(Command.asNoop),
          );
    },
    PressedBoxEnter: ($, { id }) =>
      $.run(HtmlCommand.Focus.make({ ref: firstPort(id) }).pipe(Command.asNoop)),
    UpdatedQuickAdd: ($, { query }) =>
      $.evolve({
        quickAdd: (quickAdd) => (quickAdd === null ? null : { ...quickAdd, query, active: 0 }),
      }),
    // The arrows move between the options, going round; Enter places the option the keyboard is on; Escape, which the document hears, closes the search; Tab closes it and steps on to the first box, where there is one, and else lets focus go on.
    PressedQuickAddKey: ($, { key, shift }) => {
      const quickAdd = $.model.quickAdd;
      if (quickAdd === null) return $.model;
      const options = quickOptionsOf($.model);
      if (key === 'ArrowDown' || key === 'ArrowUp')
        return options.length === 0
          ? $.model
          : $.evolve({
              quickAdd: {
                ...quickAdd,
                active:
                  (quickAdd.active + (key === 'ArrowDown' ? 1 : -1) + options.length) %
                  options.length,
              },
            });
      if (key === 'Enter')
        return Option.match(Array.get(options, quickAdd.active), {
          onNone: () => $.model,
          onSome: (option) =>
            $.evolve(withQuickBox($.model, quickAdd, option)).run(
              HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop),
            ),
        });
      if (key === 'Tab' && !shift)
        return Option.match(
          Array.head(
            [...$.model.design.boxes].sort(
              (a, b) => a.position.y - b.position.y || a.position.x - b.position.x,
            ),
          ),
          {
            onNone: () => $.evolve({ quickAdd: null }),
            onSome: (box) =>
              $.evolve({ quickAdd: null, ...selecting({ _tag: 'Box', id: box.id }) }).run(
                HtmlCommand.Focus.make({ ref: boxElement(box.id) }).pipe(Command.asNoop),
              ),
          },
        );
      return $.model;
    },
    ChoseQuickAdd: ($, { index }) =>
      Option.match(
        Option.all([
          Option.fromNullishOr($.model.quickAdd),
          Array.get(quickOptionsOf($.model), index),
        ]),
        {
          onNone: () => $.model,
          onSome: ([quickAdd, option]) =>
            $.evolve(withQuickBox($.model, quickAdd, option)).run(
              HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop),
            ),
        },
      ),
    // The menu opens where the pointer asked for it, on what lies there, which is selected unless it is already, and focus goes to its first item.
    OpenedMenu: ($, { x, y, target }) =>
      $.evolve({
        menu: { at: toCanvas($.model, { x, y }), target },
        quickAdd: null,
        zoomMenu: false,
        ...(target === null ||
        (target._tag === 'Box' && selectedBoxesOf($.model).includes(target.id))
          ? {}
          : selecting(target)),
      }).run(HtmlCommand.Focus.make({ ref: menuItem(0) }).pipe(Command.asNoop)),
    // The menu of what is selected opens beside it, or the menu of the canvas in the middle of the view where nothing is.
    PressedMenuKey: ($) =>
      $.evolve({
        menu: {
          at: Option.getOrElse(
            Option.map(
              Option.flatMap(Option.fromNullishOr($.model.selected), (selected) =>
                boundsOf($.model.design, selected),
              ),
              (bounds) => ({ x: bounds.x + bounds.width, y: bounds.y }),
            ),
            () =>
              toCanvas($.model, {
                x: ($.model.panel?.x ?? 0) + ($.model.panel?.width ?? 0) / 2,
                y: ($.model.panel?.y ?? 0) + ($.model.panel?.height ?? 0) / 2,
              }),
          ),
          target: $.model.selected,
        },
        quickAdd: null,
        zoomMenu: false,
      }).run(HtmlCommand.Focus.make({ ref: menuItem(0) }).pipe(Command.asNoop)),
    // Every item does to what the menu was opened on what its name says, and the menu closes, focus going back to the canvas.
    ChoseMenuItem: ($, { item }) => {
      const menu = $.model.menu;
      if (menu === null) return $.model;
      const closed = { ...$.model, menu: null };
      const target = menu.target;
      const done = (model: EditorModel) =>
        $.set(model).run(HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop));
      if (item === 'rename' && target?._tag === 'Box')
        return $.set({
          ...closed,
          renaming: {
            box: target.id,
            text: Option.getOrElse(
              Option.flatMap(
                Array.findFirst($.model.design.boxes, (box) => box.id === target.id),
                (box) => Option.fromNullishOr(box.name),
              ),
              () => '',
            ),
          },
        }).run(HtmlCommand.Focus.make({ ref: renameField }).pipe(Command.asNoop));
      if (item === 'duplicate' && target?._tag === 'Box')
        return done(withCopy(closed, copyOf($.model.design, selectedBoxesOf($.model)), null));
      if (item === 'disconnect' && target?._tag === 'Box')
        return done(
          UiStruct.evolve(closed, {
            ...recorded($.model, null),
            design: (design) => ({
              boxes: design.boxes,
              wires: design.wires.filter(
                (wire) => wire.from.box !== target.id && wire.to.box !== target.id,
              ),
            }),
          }),
        );
      if (item === 'delete' && target?._tag === 'Box') return done(withoutSelection(closed));
      if (item === 'delete' && target?._tag === 'Wire')
        return done(
          UiStruct.evolve(closed, {
            ...recorded($.model, null),
            design: Design.disconnect(target.to),
            ...selecting(null),
          }),
        );
      if (item === 'add')
        return $.set({
          ...closed,
          quickAdd: { at: menu.at, query: '', active: 0, from: null },
        }).run(HtmlCommand.Focus.make({ ref: quickAddField }).pipe(Command.asNoop));
      if (item === 'paste' && $.model.clipboard !== null)
        return done(withCopy(closed, $.model.clipboard, menu.at));
      if (item === 'fit')
        return done(closed).run(fitting($.model.design.boxes.map((box) => box.id)));
      return done(closed);
    },
    // The arrows move focus between the items of the menu open, going round, as a menu of the system does.
    PressedMenuArrow: ($, { index, file }) =>
      $.run(
        HtmlCommand.Focus.make({ ref: file ? fileItem(index) : menuItem(index) }).pipe(
          Command.asNoop,
        ),
      ),
    ChoseTheme: ($) => $.evolve({ fileMenu: false }),
    ClickedZoomLevel: ($) =>
      $.evolve({ zoomMenu: (open) => !open, menu: null, quickAdd: null }).run(
        HtmlCommand.Focus.make({ ref: menuItem(0) }).pipe(Command.asNoop),
      ),
    // The view fits every box, or the selected ones, as large as the panel shows them whole but never larger than their own size, or goes to a level about the middle of the panel; either glides there, once the panel is measured as it is laid out now.
    ChoseZoom: ($, { choice }) =>
      typeof choice === 'number'
        ? $.evolve({ zoomMenu: false }).run(
            HtmlCommand.measure(canvas, (rect) =>
              EditorMessage.CompletedMeasureZoom({
                zoom: choice,
                centre: Option.match(rect, {
                  onNone: () => null,
                  onSome: (rect) => ({ x: rect.width / 2, y: rect.height / 2 }),
                }),
              }),
            ),
          )
        : $.evolve({ zoomMenu: false }).run(
            fitting(
              choice === 'fit'
                ? $.model.design.boxes.map((box) => box.id)
                : selectedBoxesOf($.model),
            ),
          ),
    // The panel as it was measured is the panel from now on, as the browser tells of a change of its size only after it is laid out, and the view fits the boxes in it.
    CompletedMeasureFit: ($, { ids, panel }) =>
      $.evolve({
        panel: (old) => panel ?? old,
        ...Option.match(
          fitOf({ ...$.model, panel: panel ?? $.model.panel }, $.model.design, ids, 1),
          {
            onNone: () => ({}),
            onSome: gliding,
          },
        ),
      }),
    // The title of the box turns into a field holding its name, which focus goes to.
    DoubleClickedTitle: ($, { id }) =>
      $.evolve({
        renaming: {
          box: id,
          text: Option.getOrElse(
            Option.flatMap(
              Array.findFirst($.model.design.boxes, (box) => box.id === id),
              (box) => Option.fromNullishOr(box.name),
            ),
            () => '',
          ),
        },
        ...selecting({ _tag: 'Box', id }),
      }).run(HtmlCommand.Focus.make({ ref: renameField }).pipe(Command.asNoop)),
    UpdatedName: ($, { text }) =>
      $.evolve({ renaming: (renaming) => (renaming === null ? null : { ...renaming, text }) }),
    // The name written is the box's, in one step of the history where it changed; an empty name gives the box back the title of its primitive and its number.
    SubmittedName: ($) =>
      Option.match(
        Option.flatMap(Option.fromNullishOr($.model.renaming), (renaming) =>
          Option.map(
            Array.findFirst($.model.design.boxes, (box) => box.id === renaming.box),
            (box) => ({ renaming, box }),
          ),
        ),
        {
          onNone: () => $.evolve({ renaming: null }),
          onSome: ({ renaming, box }) =>
            (box.name ?? '') === renaming.text.trim()
              ? $.evolve({ renaming: null })
              : $.evolve({
                  ...recorded($.model, null),
                  design: Design.rename(renaming.box, renaming.text),
                  renaming: null,
                }),
        },
      ),
    PressedCopy: ($) =>
      selectedBoxesOf($.model).length === 0
        ? $.model
        : $.evolve({
            clipboard: copyOf($.model.design, selectedBoxesOf($.model)),
            ...withToast(
              $.model,
              'success',
              selectedBoxesOf($.model).length === 1
                ? 'Copied the box.'
                : `Copied ${selectedBoxesOf($.model).length} boxes.`,
            ),
          }),
    // The boxes copied last land at the pointer where it is over the canvas, else beside where they were copied from.
    PressedPaste: ($) =>
      $.model.clipboard === null ? $.model : withCopy($.model, $.model.clipboard, $.model.cursor),
    PressedDuplicate: ($) =>
      selectedBoxesOf($.model).length === 0
        ? $.model
        : withCopy($.model, copyOf($.model.design, selectedBoxesOf($.model)), null),
    // The run is given up: its request is interrupted, and the check it was making forgotten.
    ClickedStop: ($) =>
      $.model.check?._tag !== 'Checking'
        ? $.model
        : $.evolve({ check: null, ...withToast($.model, 'success', 'Stopped the run.') }).run(
            Command.interrupt(CheckDesign),
          ),
    ClickedProblems: ($) => withProblem($.model),
    DismissedToast: ($, { id }) =>
      $.evolve({ toasts: (toasts) => toasts.filter((toast) => toast.id !== id) }),
    ExpiredToast: ($, { id }) =>
      $.evolve({
        toasts: (toasts) => toasts.filter((toast) => toast.id !== id || toast.paused),
      }),
    HoveredToast: ($, { id, paused }) =>
      $.evolve({
        toasts: (toasts) => toasts.map((toast) => (toast.id === id ? { ...toast, paused } : toast)),
      }),
    ShowedToast: ($, { id, at }) =>
      $.evolve({
        toasts: (toasts) =>
          toasts.map((toast) => (toast.id === id ? { ...toast, shownAt: at } : toast)),
      }),
    // A notification held keeps what is left of its stay, the time since it was shown or let go taken off, so that it stays only that long once the pointer leaves it.
    HeldToast: ($, { id, at }) =>
      $.evolve({
        toasts: (toasts) =>
          toasts.map((toast) =>
            toast.id === id && toast.shownAt !== null
              ? {
                  ...toast,
                  remaining: Math.max(toast.remaining - (at - toast.shownAt), 0),
                  shownAt: null,
                }
              : toast,
          ),
      }),
    // The action of a notification of the problems of a check steps to the first of them, and the notification goes.
    ClickedToastAction: ($, { id }) =>
      withProblem({
        ...$.model,
        problem: null,
        toasts: $.model.toasts.filter((toast) => toast.id !== id),
      }),
    EnteredWire: ($, { to }) => $.evolve({ hoveredWire: to }),
    LeftWire: ($) => $.evolve({ hoveredWire: null }),
    // Undo puts back the design before the last change, and redo the one undone last; what the person was doing on the design changed is done with.
    PressedUndo: ($) =>
      Option.match(Array.last($.model.history.past), {
        onNone: () => $.model,
        onSome: (design) =>
          $.evolve({
            design,
            history: {
              past: $.model.history.past.slice(0, -1),
              future: [$.model.design, ...$.model.history.future],
            },
            edit: null,
            ...selecting(null),
            connecting: null,
            renaming: null,
            refused: null,
            inserted: null,
          }),
      }),
    PressedRedo: ($) =>
      Option.match(Array.head($.model.history.future), {
        onNone: () => $.model,
        onSome: (design) =>
          $.evolve({
            design,
            history: {
              past: [...$.model.history.past, $.model.design],
              future: $.model.history.future.slice(1),
            },
            edit: null,
            ...selecting(null),
            connecting: null,
            renaming: null,
            refused: null,
            inserted: null,
          }),
      }),
    // The session the browser keeps is taken up as the editor starts: its design and its view, unless a box was placed before the browser answered, which the person is working on; and its closed groups and its pins, those the palette still offers, first, before every pin made meanwhile, and the width and the fold of the palette. A box placed next is numbered after the highest number the design gives a box, so that no id is given twice.
    RestoredSession: (
      $,
      {
        design,
        view,
        collapsed,
        pinned,
        paletteWidth,
        rail,
        inspectorWidth,
        inspectorFolded,
        file,
      },
    ) =>
      $.evolve({
        ...($.model.design.boxes.length > 0
          ? {}
          : {
              design,
              view,
              file,
              placed: Math.max(
                0,
                ...design.boxes.map((box) =>
                  /^box-[1-9][0-9]*$/.test(box.id) ? Number(box.id.slice('box-'.length)) : 0,
                ),
              ),
            }),
        collapsed: (current) => [...new Set([...collapsed, ...current])],
        pinned: (current) => [
          ...pinned.filter((name) => Option.isSome(Palette.find(name))),
          ...current.filter((name) => !pinned.includes(name)),
        ],
        paletteWidth: Math.min(
          Math.max(paletteWidth, Geometry.paletteWidths.minimum),
          Geometry.paletteWidths.maximum,
        ),
        rail,
        inspectorWidth: Math.min(
          Math.max(inspectorWidth, Geometry.inspectorWidths.minimum),
          Geometry.inspectorWidths.maximum,
        ),
        inspectorFolded,
      }),
    // A click selects the box alone; with Shift, it adds the box to those selected, or takes it out of them where it is one, the box clicked becoming the one the inspector shows. The click a pointer sends as it ends a drag of boxes keeps those dragged selected.
    ClickedBox: ($, { id, shift }) => {
      if ($.model.dragged) return $.evolve({ dragged: false });
      if (!shift) return $.evolve(selecting({ _tag: 'Box', id }));
      const selected = selectedBoxesOf($.model);
      const kept = selected.includes(id)
        ? selected.filter((other) => other !== id)
        : [id, ...selected];
      return $.evolve({
        selected: Option.getOrNull(
          Option.map(Array.head(kept), (first): Entity => ({ _tag: 'Box', id: first })),
        ),
        also: kept.slice(1),
      });
    },
    // Focus on a box selected with others keeps them selected; on any other, it selects the box alone.
    FocusedBox: ($, { id }) =>
      selectedBoxesOf($.model).includes(id) ? $.model : $.evolve(selecting({ _tag: 'Box', id })),
    // The selected boxes move by a step of the grid in the direction of the key, by four with Shift, and land on the grid, as far as the keys take them, as the canvas has no edge; the moves key after key are one step of the history. A box that is not selected moves alone.
    PressedBoxArrow: ($, { id, key, shift }) => {
      const step = shift ? Geometry.largeStep : Geometry.gridStep;
      const ids = selectedBoxesOf($.model).includes(id) ? selectedBoxesOf($.model) : [id];
      return $.evolve({
        ...recorded($.model, `move:${ids.join(',')}`),
        design: (design) =>
          ids.reduce(
            (moved, each) =>
              Option.match(
                Array.findFirst(moved.boxes, (box) => box.id === each),
                {
                  onNone: () => moved,
                  onSome: (box) =>
                    Design.move(
                      each,
                      Geometry.snap({
                        x:
                          box.position.x +
                          (key === 'ArrowLeft' ? -step : key === 'ArrowRight' ? step : 0),
                        y:
                          box.position.y +
                          (key === 'ArrowUp' ? -step : key === 'ArrowDown' ? step : 0),
                      }),
                    )(moved),
                },
              ),
            design,
          ),
      });
    },
    // The box held focus, or something in it did, and is gone with it, with every box selected with it: focus goes to the canvas rather than be lost to the document.
    PressedBoxDelete: ($, { id }) =>
      $.set(
        selectedBoxesOf($.model).includes(id)
          ? withoutSelection($.model)
          : UiStruct.evolve($.model, {
              ...withoutBox(id, $.model.design),
              ...recorded($.model, null),
            }),
      ).run(HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop)),
    // The press starts dragging the box, and with it every box selected with it; a box not selected is selected alone first. With Shift, the selection stays as it is, the box dragged with it, as the click that ends the press adds the box to it or takes it out.
    PressedHeader: ($, { id, x, y, shift }) => {
      if (!$.model.design.boxes.some((box) => box.id === id)) return $.model;
      const selected = selectedBoxesOf($.model);
      const kept = selected.includes(id) ? selected : shift ? [id, ...selected] : [id];
      return $.evolve({
        ...(selected.includes(id) || shift ? {} : selecting({ _tag: 'Box', id })),
        dragged: false,
        dragging: {
          box: id,
          pointer: { x, y },
          origins: Object.fromEntries(
            $.model.design.boxes
              .filter((box) => kept.includes(box.id))
              .map((box) => [box.id, box.position]),
          ),
        },
        menu: null,
        quickAdd: null,
      });
    },
    // The boxes go as far from where they lay as the pointer went from where it pressed, over the zoom, as the pointer moves in the viewport and the boxes on the canvas. The box pressed is drawn to the edges and the middles of the boxes beside it, else to the grid, and the others keep their places to it; with Alt, nothing draws it.
    MovedPointer: ($, { x, y, alt }) => {
      const dragging = $.model.dragging;
      if (dragging === null) return $.model;
      const origin = dragging.origins[dragging.box];
      const pressed = $.model.design.boxes.find((box) => box.id === dragging.box);
      if (origin === undefined || pressed === undefined) return $.model;
      const free = {
        x: origin.x + (x - dragging.pointer.x) / $.model.view.zoom,
        y: origin.y + (y - dragging.pointer.y) / $.model.view.zoom,
      };
      const aligned = alt
        ? { position: { x: Math.round(free.x) + 0, y: Math.round(free.y) + 0 }, guides: [] }
        : Geometry.align(
            { ...boundsOfBox(pressed), x: free.x, y: free.y },
            $.model.design.boxes
              .filter((box) => dragging.origins[box.id] === undefined)
              .map(boundsOfBox),
            $.model.view.zoom,
          );
      return $.evolve({
        design: (design) =>
          Object.entries(dragging.origins).reduce(
            (moved, [id, from]) =>
              Design.move(id, {
                x: from.x + aligned.position.x - origin.x,
                y: from.y + aligned.position.y - origin.y,
              })(moved),
            design,
          ),
        guides: aligned.guides,
        dragged: (dragged) =>
          dragged ||
          Math.hypot(x - dragging.pointer.x, y - dragging.pointer.y) > Geometry.dragThreshold,
      });
    },
    // A drag that moved the boxes is one step of the history, from where they lay as the header was pressed.
    ReleasedPointer: ($) => {
      const dragging = $.model.dragging;
      if (dragging === null) return $.model;
      const before = Object.entries(dragging.origins).reduce(
        (design, [id, origin]) => Design.move(id, origin)(design),
        $.model.design,
      );
      return $.evolve({
        ...(Schema.toEquivalence(Design.Design)(before, $.model.design)
          ? {}
          : recorded({ ...$.model, design: before }, null)),
        dragging: null,
        guides: [],
      });
    },
    // The browser took the press over, so the drag never ended where the person meant: the boxes go back to where they lay.
    CancelledPointer: ($) =>
      $.model.dragging === null
        ? $.model
        : $.evolve({
            design: (design) =>
              Object.entries($.model.dragging?.origins ?? {}).reduce(
                (moved, [id, origin]) => Design.move(id, origin)(moved),
                design,
              ),
            dragging: null,
            guides: [],
          }),
    // A wire starts at the port, or the wire that started there is given up when the port is clicked again; either way the refusal of the last wire is done with.
    // The click a pointer sends as it ends a drag starts no wire of its own: the drag drew its wire, gave it up, or was refused.
    ClickedOutput: ($, { box, port, pointer }) =>
      pointer && $.model.dragged
        ? $.evolve({ dragged: false })
        : $.evolve({
            ...selecting({ _tag: 'Box', id: box }),
            connecting: (connecting) =>
              connecting?.box === box && connecting.port === port ? null : { box, port },
            refused: null,
          }),
    // The press may become a drag that draws a wire, or stay the click it starts as; the refusal of the last wire is done with.
    PressedOutput: ($, { box, port, x, y }) =>
      $.evolve({
        ...selecting({ _tag: 'Box', id: box }),
        menu: null,
        quickAdd: null,
        dragged: false,
        drawing: { from: { box, port }, press: { x, y }, pointer: { x, y }, origin: null },
        refused: null,
      }),
    CompletedMeasureCanvas: ($, { origin }) =>
      $.evolve({ drawing: (drawing) => (drawing === null ? null : { ...drawing, origin }) }),
    // The wire follows the pointer. As the pointer first goes farther than the drag threshold from where it pressed, the press becomes a drag, which takes the place of a wire started by a click. A pointer event says where the pointer is in the viewport alone, so the canvas panel is measured then, which with the view places the pointer on the canvas; a press that stays a click measures nothing.
    MovedWire: ($, { x, y }) =>
      $.model.drawing === null
        ? $.model
        : $.model.dragged ||
            Math.hypot(x - $.model.drawing.press.x, y - $.model.drawing.press.y) <=
              Geometry.dragThreshold
          ? $.evolve({ drawing: { ...$.model.drawing, pointer: { x, y } } })
          : $.evolve({
              drawing: { ...$.model.drawing, pointer: { x, y } },
              dragged: true,
              connecting: null,
            }).run(
              HtmlCommand.measure(canvas, (rect) =>
                EditorMessage.CompletedMeasureCanvas({
                  origin: Option.match(rect, {
                    onNone: () => null,
                    onSome: (rect) => ({ x: rect.x, y: rect.y }),
                  }),
                }),
              ),
            ),
    // A drag released near an input port that takes the wire draws the wire into it. Released over an input port that does not take it, it draws nothing and says why. Released where no box lies, it opens the quick search there, showing the primitives that take the wire, which a box placed from it enters. Released over a box elsewhere, it draws nothing. A press that never became a drag is a click, which the browser sends next.
    ReleasedWire: ($, { x, y }) => {
      const drawing = $.model.drawing;
      if (drawing === null) return $.model;
      const released = { ...$.model, drawing: { ...drawing, pointer: { x, y } } };
      return Option.match(aimedOf(released), {
        onSome: (to) =>
          $.evolve({ ...withWire($.model, { from: drawing.from, to }), drawing: null }),
        onNone: () =>
          Option.match(rejectedOf(released), {
            onSome: (to) =>
              to.box === drawing.from.box
                ? $.evolve({
                    drawing: null,
                    ...withToast(
                      $.model,
                      'error',
                      'A wire never joins a box to itself, as no composition of the theory does.',
                    ),
                  })
                : $.evolve({ ...withWire($.model, { from: drawing.from, to }), drawing: null }),
            onNone: () =>
              Option.match(pointerOf(released), {
                onNone: () => $.evolve({ drawing: null }),
                onSome: (at) =>
                  Option.isSome(boxAt($.model.design, at))
                    ? $.evolve({ drawing: null })
                    : $.evolve({
                        drawing: null,
                        quickAdd: { at, query: '', active: 0, from: drawing.from },
                      }).run(HtmlCommand.Focus.make({ ref: quickAddField }).pipe(Command.asNoop)),
              }),
          }),
      });
    },
    CancelledWire: ($) => $.evolve({ drawing: null }),
    // The wire being drawn enters the port where its types unify, and is selected, or is refused where they do not; either way it is no longer being drawn. Without a wire being drawn, or from the same box, which no composition of the theory wires to itself, the click changes nothing.
    ClickedInput: ($, { box, port }) =>
      $.model.connecting === null || $.model.connecting.box === box
        ? $.model
        : $.evolve({
            ...withWire($.model, { from: $.model.connecting, to: { box, port } }),
            connecting: null,
          }),
    // A click on the canvas deselects, gives up the wire started by a click and closes what is open over the canvas; the click a pointer sends as it ends a pan or a marquee only ends it.
    ClickedCanvas: ($) =>
      $.model.dragged
        ? $.evolve({ dragged: false })
        : $.evolve({
            ...selecting(null),
            connecting: null,
            menu: null,
            zoomMenu: false,
            fileMenu: false,
            quickAdd: null,
          }),
    // A touch, the middle button, or any button with Space held starts panning the view from where it is; the main button of a mouse or a pen starts a marquee. A second pointer, as a second finger, joins a pan to zoom: both are taken anew from where they are, with the view as it is, and the panel is measured, which places their midpoint in it; the press is a drag from then on. A third pointer is ignored.
    PressedCanvas: ($, { pointer, x, y, button, touch, shift }) =>
      $.model.panning === null && $.model.marquee === null
        ? touch || button === 1 || $.model.spaceHeld
          ? $.evolve({
              dragged: false,
              gliding: false,
              menu: null,
              zoomMenu: false,
              panning: {
                pointers: [{ id: pointer, x, y }],
                anchor: [{ id: pointer, x, y }],
                from: $.model.view,
                origin: null,
              },
            })
          : button === 0
            ? $.evolve({
                dragged: false,
                menu: null,
                zoomMenu: false,
                marquee: { pointer, press: { x, y }, at: { x, y }, additive: shift },
              })
            : $.model
        : $.model.panning === null ||
            $.model.panning.pointers.length !== 1 ||
            $.model.panning.pointers.some((pressing) => pressing.id === pointer)
          ? $.model
          : $.evolve({
              dragged: true,
              panning: {
                pointers: [...$.model.panning.pointers, { id: pointer, x, y }],
                anchor: [...$.model.panning.pointers, { id: pointer, x, y }],
                from: $.model.view,
                origin: $.model.panning.origin,
              },
            }).run(
              HtmlCommand.measure(canvas, (rect) =>
                EditorMessage.CompletedMeasurePinch({
                  origin: Option.match(rect, {
                    onNone: () => null,
                    onSome: (rect) => ({ x: rect.x, y: rect.y }),
                  }),
                }),
              ),
            ),
    CompletedMeasurePinch: ($, { origin }) =>
      $.evolve({ panning: (panning) => (panning === null ? null : { ...panning, origin }) }),
    // The marquee follows its pointer, and the view the pointers that pan it. As a pointer first goes farther than the drag threshold from where it pressed, the press becomes a drag, so that the click that ends it deselects nothing.
    MovedCanvas: ($, { pointer, x, y }) =>
      $.model.marquee !== null && $.model.marquee.pointer === pointer
        ? $.evolve({
            marquee: { ...$.model.marquee, at: { x, y } },
            dragged: (dragged) =>
              dragged ||
              Math.hypot(x - ($.model.marquee?.press.x ?? x), y - ($.model.marquee?.press.y ?? y)) >
                Geometry.dragThreshold,
          })
        : Option.match(
            Option.fromNullishOr($.model.panning).pipe(
              Option.filter((panning) =>
                panning.pointers.some((pressing) => pressing.id === pointer),
              ),
            ),
            {
              onNone: () => $.model,
              onSome: (panning) =>
                $.evolve({
                  panning: {
                    ...panning,
                    pointers: panning.pointers.map((pressing) =>
                      pressing.id === pointer ? { id: pointer, x, y } : pressing,
                    ),
                  },
                  view: pannedView(
                    panning,
                    panning.pointers.map((pressing) =>
                      pressing.id === pointer ? { id: pointer, x, y } : pressing,
                    ),
                  ),
                  dragged: (dragged) =>
                    dragged ||
                    panning.anchor.some(
                      (anchor) =>
                        anchor.id === pointer &&
                        Math.hypot(x - anchor.x, y - anchor.y) > Geometry.dragThreshold,
                    ),
                }),
            },
          ),
    // A marquee dragged selects every box it touches, with those selected before where Shift was held; one never dragged is the click the browser sends next. A lifted pointer of a pan leaves the others where they are, taken anew with the view as it is, so that a pinch that loses a finger goes on as a pan; the last ends the pan where the view is.
    ReleasedCanvas: ($, { pointer }) => {
      const marquee = $.model.marquee;
      if (marquee !== null && marquee.pointer === pointer) {
        if (!$.model.dragged) return $.evolve({ marquee: null });
        const touched = marqueedOf($.model);
        const kept = marquee.additive
          ? [...touched, ...selectedBoxesOf($.model).filter((id) => !touched.includes(id))]
          : touched;
        return $.evolve({
          marquee: null,
          selected: Option.getOrNull(
            Option.map(Array.head(kept), (id): Entity => ({ _tag: 'Box', id })),
          ),
          also: kept.slice(1),
        });
      }
      return $.evolve({
        panning: (panning) =>
          panning === null || !panning.pointers.some((pressing) => pressing.id === pointer)
            ? panning
            : panning.pointers.length === 1
              ? null
              : {
                  pointers: panning.pointers.filter((pressing) => pressing.id !== pointer),
                  anchor: panning.pointers.filter((pressing) => pressing.id !== pointer),
                  from: $.model.view,
                  origin: panning.origin,
                },
      });
    },
    // The browser took a press over, as when a touch becomes a gesture of its own: the view stays where the pan brought it, as nothing was made or lost by it, and the pan ends; a marquee selects nothing.
    CancelledCanvas: ($, { pointer }) =>
      $.evolve({
        panning: (panning) =>
          panning === null || !panning.pointers.some((pressing) => pressing.id === pointer)
            ? panning
            : null,
        marquee: (marquee) => (marquee?.pointer === pointer ? null : marquee),
      }),
    // Zooming by a button or a key keeps the centre of the panel where it is, which the panel is measured for.
    ClickedZoom: ($, { direction }) => $.run(zoomAboutCentre($.model.view, direction)),
    PressedZoom: ($, { direction }) => $.run(zoomAboutCentre($.model.view, direction)),
    // The point of the canvas at the centre of the panel stays there as the canvas is drawn at the new zoom, which it glides to; a panel that is not drawn zooms about its corner.
    CompletedMeasureZoom: ($, { zoom, centre }) =>
      $.evolve({
        gliding: true,
        view: (view) => ({
          x: (centre?.x ?? 0) - ((centre?.x ?? 0) - view.x) * (zoom / view.zoom),
          y: (centre?.y ?? 0) - ((centre?.y ?? 0) - view.y) * (zoom / view.zoom),
          zoom,
        }),
      }),
    // The view pans by a step in the direction of the key, as a page scrolls: the canvas moves the other way.
    PressedCanvasArrow: ($, { key }) =>
      $.evolve({
        view: (view) => ({
          x:
            view.x +
            (key === 'ArrowLeft' ? Geometry.panStep : key === 'ArrowRight' ? -Geometry.panStep : 0),
          y:
            view.y +
            (key === 'ArrowUp' ? Geometry.panStep : key === 'ArrowDown' ? -Geometry.panStep : 0),
          zoom: view.zoom,
        }),
      }),
    ClickedWire: ($, { to }) => $.evolve(selecting({ _tag: 'Wire', to })),
    // The box or the wire chosen in the inspector is selected, and highlighted on the canvas; the panel is measured, so that it is brought into view if it lies outside.
    ClickedEntity: ($, { entity }) =>
      $.evolve(selecting(entity)).run(
        HtmlCommand.measure(canvas, (rect) =>
          EditorMessage.CompletedMeasureReveal({
            size: Option.match(rect, {
              onNone: () => null,
              onSome: (rect) => ({ width: rect.width, height: rect.height }),
            }),
          }),
        ),
      ),
    // A selection that lies whole within the panel stays where it is, so that the view does not jump; one that does not is brought to the middle of the panel, at the zoom the view has.
    CompletedMeasureReveal: ($, { size }) =>
      Option.match(
        Option.all([
          Option.fromNullishOr(size),
          Option.flatMap(Option.fromNullishOr($.model.selected), (entity) =>
            boundsOf($.model.design, entity),
          ),
        ]),
        {
          onNone: () => $.model,
          onSome: ([size, bounds]) =>
            bounds.x * $.model.view.zoom + $.model.view.x >= 0 &&
            bounds.y * $.model.view.zoom + $.model.view.y >= 0 &&
            (bounds.x + bounds.width) * $.model.view.zoom + $.model.view.x <= size.width &&
            (bounds.y + bounds.height) * $.model.view.zoom + $.model.view.y <= size.height
              ? $.model
              : $.evolve({
                  view: {
                    x: size.width / 2 - (bounds.x + bounds.width / 2) * $.model.view.zoom,
                    y: size.height / 2 - (bounds.y + bounds.height / 2) * $.model.view.zoom,
                    zoom: $.model.view.zoom,
                  },
                }),
        },
      ),
    // Escape closes what is open over the canvas first, the quick search, a menu or the name being written, focus going back to the canvas; then gives up a box dragged from the palette, a marquee, or the wire being drawn, by either way; and deselects only when none of them is.
    PressedEscape: ($) =>
      $.model.fileMenu
        ? $.evolve({ fileMenu: false })
        : $.model.quickAdd !== null ||
            $.model.menu !== null ||
            $.model.zoomMenu ||
            $.model.renaming !== null
          ? $.evolve({ quickAdd: null, menu: null, zoomMenu: false, renaming: null }).run(
              HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop),
            )
          : $.model.placing !== null
            ? $.evolve({ placing: null, dragged: false })
            : $.model.marquee !== null
              ? $.evolve({ marquee: null })
              : $.model.connecting === null && $.model.drawing === null
                ? $.evolve(selecting(null))
                : $.evolve({ connecting: null, drawing: null }),
    // The selected boxes or the selected wire are deleted, in one step of the history. Focus may have been on what is gone, a box or the item of the inspector that named it, so it goes to the canvas rather than be lost to the document.
    PressedDelete: ($) =>
      $.model.selected === null
        ? $.model
        : $.model.selected._tag === 'Box'
          ? $.set(withoutSelection($.model)).run(
              HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop),
            )
          : $.evolve({
              ...recorded($.model, null),
              design: Design.disconnect($.model.selected.to),
              ...selecting(null),
            }).run(HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop)),
    // A field is written into its draft, which the design takes as the field is submitted.
    UpdatedDraft: ($, { key, value }) => $.evolve({ draft: { key, value } }),
    // The draft is the design's, in one step of the history where it changes the design: the name of a box, the text of a parameter, a part of the value of a parameter, which takes the rest of the value it had, or of the value its type starts from, or a coordinate of a box, which only a number takes; a draft that is no value the design takes stays, said why beside its field, the design keeping the last value it took.
    SubmittedDraft: ($) => {
      const draft = $.model.draft;
      if (draft === null) return $.model;
      if (Option.isSome(invalidOf(draft.key, draft.value))) return $.model;
      const [kind, id = '', name = '', path = ''] = draft.key.split(':');
      const box = $.model.design.boxes.find((each) => each.id === id);
      if (box === undefined) return $.evolve({ draft: null });
      const design =
        kind === 'name' || kind === 'outline'
          ? // A name written as the one the box goes by without a name of its own takes the name away, so that the box keeps its number.
            Design.rename(
              id,
              draft.value.trim() === boxName(Struct.omit(box, ['name'])) ? '' : draft.value,
            )($.model.design)
          : kind === 'parameter'
            ? Design.setParameter(id, name, draft.value)($.model.design)
            : kind === 'value'
              ? Option.match(
                  Option.flatMap(
                    Option.orElse(Option.fromNullishOr(box.values?.[name]), () =>
                      Option.flatMap(parameterTypeOf($.model.design, id, name), Value.initialOf),
                    ),
                    (value) => Value.write(value, path.split('.'), draft.value),
                  ),
                  {
                    onNone: () => $.model.design,
                    onSome: (value) => Design.setValue(id, name, value)($.model.design),
                  },
                )
              : Design.move(id, {
                  x: kind === 'x' ? Number(draft.value) : box.position.x,
                  y: kind === 'y' ? Number(draft.value) : box.position.y,
                })($.model.design);
      return $.evolve({
        ...(Schema.toEquivalence(Design.Design)(design, $.model.design)
          ? {}
          : { ...recorded($.model, null), design }),
        draft: null,
      });
    },
    RevertedDraft: ($) => $.evolve({ draft: null }),
    // An arrow key steps a coordinate of a box by the distance, from the value its field holds, and the design takes it at once, the steps of one coordinate key after key one step of the history.
    SteppedDraft: ($, { key, delta }) => {
      const [kind, id = ''] = key.split(':');
      const box = $.model.design.boxes.find((each) => each.id === id);
      if (box === undefined) return $.model;
      const from =
        $.model.draft?.key === key && Option.isNone(invalidOf(key, $.model.draft.value))
          ? Number($.model.draft.value)
          : kind === 'x'
            ? box.position.x
            : box.position.y;
      return $.evolve({
        ...recorded($.model, `move:${id}`),
        design: Design.move(id, {
          x: kind === 'x' ? from + delta : box.position.x,
          y: kind === 'y' ? from + delta : box.position.y,
        }),
        draft: null,
      });
    },
    ClickedBack: ($) => $.evolve(selecting(null)),
    ClickedDuplicate: ($) =>
      selectedBoxesOf($.model).length === 0
        ? $.model
        : withCopy($.model, copyOf($.model.design, selectedBoxesOf($.model)), null),
    // The selected boxes are gone with the button, so focus goes to the canvas rather than be lost to the document.
    ClickedDelete: ($) =>
      $.model.selected?._tag !== 'Box'
        ? $.model
        : $.set(withoutSelection($.model)).run(
            HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop),
          ),
    // The menu opens with focus on its first item, as a menu of the system does, and closes again by the same button.
    ClickedFileMenu: ($) =>
      $.model.fileMenu
        ? $.evolve({ fileMenu: false })
        : $.evolve({ fileMenu: true, menu: null, zoomMenu: false }).run(
            HtmlCommand.Focus.make({ ref: fileItem(0) }).pipe(Command.asNoop),
          ),
    // Every item does what its name says, and the menu closes.
    ChoseFileItem: ($, { item }) => {
      const closed = { ...$.model, fileMenu: false };
      return item === 'open'
        ? $.set(closed).run(
            HtmlFiles.pick(({ files }) => EditorMessage.PickedDesignFile({ files }), {
              accept: ['.json', 'application/json'],
            }),
          )
        : item === 'save'
          ? Option.match(saveOf($.model), {
              onNone: () => $.set(closed),
              onSome: (save) => $.set(closed).run(save),
            })
          : item === 'copy'
            ? Exit.match(Design.toJson($.model.design), {
                onFailure: () => $.set(closed),
                onSuccess: (json) => $.set(closed).run(CopyDesign.make({ json })),
              })
            : $.set({ ...closed, dialog: item });
    },
    PressedSave: ($) =>
      Option.match(saveOf($.model), { onNone: () => $.model, onSome: (save) => $.run(save) }),
    // The file keeps the design as it was given to the browser, which has no changes to keep until it changes again.
    SavedDesign: ($, { name, design }) =>
      $.evolve({ file: { name, design }, ...withToast($.model, 'success', `Saved ${name}.`) }),
    // A file dropped on the window is opened as one chosen in the picker.
    DroppedFiles: ($, { files }) =>
      Option.match(Array.head(files), {
        onNone: () => $.model,
        onSome: (file) => $.run(OpenDesign.make({ file })),
      }),
    ClosedDialog: ($) => $.evolve({ dialog: null }),
    PressedShortcutsKey: ($) =>
      $.evolve({ dialog: (dialog) => (dialog === 'shortcuts' ? null : 'shortcuts') }),
    HoveredOutline: ($, { entity }) => $.evolve({ highlighted: entity }),
    // A row selects what it shows, and brings it into view where it lies outside the panel.
    ClickedOutlineRow: ($, { key }) =>
      Option.match(
        Array.findFirst(outlineRowsOf($.model), (row) => row.key === key),
        {
          onNone: () => $.model,
          onSome: ({ entity }) =>
            $.evolve({ ...selecting(entity), outlineActive: key, highlighted: null }).run(
              HtmlCommand.measure(canvas, (rect) =>
                EditorMessage.CompletedMeasureReveal({
                  size: Option.match(rect, {
                    onNone: () => null,
                    onSome: (rect) => ({ width: rect.width, height: rect.height }),
                  }),
                }),
              ),
            ),
        },
      ),
    ToggledOutlineBox: ($, { id }) =>
      $.evolve({
        expanded: (expanded) =>
          expanded.includes(id) ? expanded.filter((each) => each !== id) : [...expanded, id],
      }),
    FocusedOutlineRow: ($, { key }) => $.evolve({ outlineActive: key }),
    // The keys of the outline, which is one stop of the order of focus: the arrows up and down, Home and End move between its rows; the arrow right unfolds a box and goes from an unfolded one to its first wire, and the arrow left folds a box and goes from a wire to its box; Enter selects what a row shows, F2 writes the name of a box in place, and Delete removes what a row shows.
    PressedOutlineKey: ($, { key }) => {
      const rows = outlineRowsOf($.model);
      const index = Math.max(
        rows.findIndex((row) => row.key === outlineActiveOf($.model)),
        0,
      );
      const current = rows[index];
      if (current === undefined) return $.model;
      const goTo = (target: (typeof rows)[number] | undefined) =>
        target === undefined
          ? $.model
          : $.evolve({ outlineActive: target.key }).run(
              HtmlCommand.Focus.make({ ref: outlineRow(target.key) }).pipe(Command.asNoop),
            );
      const isBox = current.entity._tag === 'Box';
      const isOpen = $.model.expanded.includes(current.box.id);
      if (key === 'ArrowDown') return goTo(rows[index + 1]);
      if (key === 'ArrowUp') return goTo(rows[index - 1]);
      if (key === 'Home') return goTo(rows[0]);
      if (key === 'End') return goTo(rows.at(-1));
      if (key === 'ArrowRight')
        return isBox && !isOpen
          ? $.evolve({ expanded: (expanded) => [...expanded, current.box.id] })
          : isBox
            ? goTo(rows[index + 1]?.entity._tag === 'Wire' ? rows[index + 1] : undefined)
            : $.model;
      if (key === 'ArrowLeft')
        return isBox
          ? isOpen
            ? $.evolve({
                expanded: (expanded) => expanded.filter((each) => each !== current.box.id),
              })
            : $.model
          : goTo(rows.find((row) => row.key === `box:${current.box.id}`));
      if (key === 'Enter')
        return $.evolve(selecting(current.entity)).run(
          HtmlCommand.measure(canvas, (rect) =>
            EditorMessage.CompletedMeasureReveal({
              size: Option.match(rect, {
                onNone: () => null,
                onSome: (rect) => ({ width: rect.width, height: rect.height }),
              }),
            }),
          ),
        );
      if (key === 'F2' && isBox)
        return $.evolve({
          draft: { key: `outline:${current.box.id}`, value: boxName(current.box) },
        }).run(HtmlCommand.Focus.make({ ref: outlineName }).pipe(Command.asNoop));
      if (key === 'Delete' || key === 'Backspace')
        return current.entity._tag === 'Box'
          ? $.evolve({
              ...withoutBox(current.entity.id, $.model.design),
              ...recorded($.model, null),
            })
          : $.evolve({ ...recorded($.model, null), design: Design.disconnect(current.entity.to) });
      return $.model;
    },
    UpdatedOutlineFilter: ($, { filter }) => $.evolve({ outlineFilter: filter }),
    DoubleClickedOutlineRow: ($, { id }) =>
      Option.match(
        Array.findFirst($.model.design.boxes, (box) => box.id === id),
        {
          onNone: () => $.model,
          onSome: (box) =>
            $.evolve({ draft: { key: `outline:${id}`, value: boxName(box) } }).run(
              HtmlCommand.Focus.make({ ref: outlineName }).pipe(Command.asNoop),
            ),
        },
      ),
    // The edge of the inspector follows the pointer from where it pressed, the inspector widening as the edge goes left, between the narrowest and the widest the inspector is.
    PressedInspectorEdge: ($, { x }) =>
      $.evolve({ resizingInspector: { pointer: x, from: $.model.inspectorWidth } }),
    MovedInspectorEdge: ($, { x }) =>
      $.model.resizingInspector === null
        ? $.model
        : $.evolve({
            inspectorWidth: Math.min(
              Math.max(
                $.model.resizingInspector.from - (x - $.model.resizingInspector.pointer),
                Geometry.inspectorWidths.minimum,
              ),
              Geometry.inspectorWidths.maximum,
            ),
          }),
    ReleasedInspectorEdge: ($) => $.evolve({ resizingInspector: null }),
    PressedInspectorEdgeArrow: ($, { key }) =>
      key === 'ArrowLeft' || key === 'ArrowRight'
        ? $.evolve({
            inspectorWidth: Math.min(
              Math.max(
                $.model.inspectorWidth + (key === 'ArrowLeft' ? 1 : -1) * Geometry.gridStep,
                Geometry.inspectorWidths.minimum,
              ),
              Geometry.inspectorWidths.maximum,
            ),
          })
        : $.model,
    ToggledInspector: ($) => $.evolve({ inspectorFolded: (folded) => !folded }),
    // The wire is gone, in one step of the history, and with it the selection of it and the button, so focus goes to the canvas rather than be lost to the document.
    ClickedRemoveWire: ($, { box, port }) =>
      $.evolve({
        ...recorded($.model, null),
        design: Design.disconnect({ box, port }),
        selected: (selected) =>
          selected?._tag === 'Wire' && selected.to.box === box && selected.to.port === port
            ? null
            : selected,
      }).run(HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop)),
    // The text of the design file as it stands goes to the clipboard. A design that has no text, which the editor never makes, copies nothing.
    ClickedCopy: ($) =>
      Exit.match(Design.toJson($.model.design), {
        onFailure: () => $.model,
        onSuccess: (json) => $.run(CopyDesign.make({ json })),
      }),
    SucceededCopyDesign: ($) =>
      $.evolve(withToast($.model, 'success', 'Copied the design file as JSON.')),
    FailedCopyDesign: ($) =>
      $.evolve(
        withToast(
          $.model,
          'error',
          'Could not copy the design file. Select its text in View JSON instead.',
        ),
      ),
    // The browser's picker offers JSON files.
    ClickedOpen: ($) =>
      $.evolve({ fileMenu: false }).run(
        HtmlFiles.pick(({ files }) => EditorMessage.PickedDesignFile({ files }), {
          accept: ['.json', 'application/json'],
        }),
      ),
    // The file chosen is read; a picker dismissed reads nothing.
    PickedDesignFile: ($, { files }) =>
      Option.match(Array.head(files), {
        onNone: () => $.model,
        onSome: (file) => $.run(OpenDesign.make({ file })),
      }),
    // The design of the file takes the place of the one on the canvas, the view fitted to its boxes but never larger than their own size, or from the origin at its own size while the browser has not given the size of the panel; nothing the person was doing to the design before stays, nor anything said of it. A box placed next is numbered after the highest number the file gives a box, so that no id is given twice.
    OpenedDesign: ($, { name, design }) =>
      $.evolve({
        ...recorded($.model, null),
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
            $.model,
            design,
            design.boxes.map((box) => box.id),
            1,
          ),
          () => ({ x: 0, y: 0, zoom: 1 }),
        ),
        gliding: false,
        panning: null,
        file: { name, design },
        draft: null,
        expanded: [],
        refused: null,
        check: null,
        problem: null,
        ...withToast($.model, 'success', `Opened ${name}.`),
      }),
    RefusedDesign: ($, { name, reason }) =>
      $.evolve(withToast($.model, 'error', `Could not open ${name}. ${reason}`)),
    // The design as it stands goes to the translator; a check still running is left to finish, as the button waits for it.
    ClickedCheck: ($) =>
      $.model.check?._tag === 'Checking'
        ? $.model
        : $.evolve({ check: { _tag: 'Checking', design: $.model.design, run: false } }).run(
            CheckDesign.make({
              design: $.model.design,
              run: false,
              file: $.model.file?.name ?? null,
            }),
          ),
    // The design as it stands goes to the translator and its program runs where Lean accepts it; a check still running is left to finish, as the button waits for it, and a design with no box has nothing to run.
    ClickedRun: ($) =>
      $.model.check?._tag === 'Checking' || $.model.design.boxes.length === 0
        ? $.model
        : $.evolve({ check: { _tag: 'Checking', design: $.model.design, run: true } }).run(
            CheckDesign.make({
              design: $.model.design,
              run: true,
              file: $.model.file?.name ?? null,
            }),
          ),
    // The outcome belongs to the design being checked, the one check that runs at a time; no problem is stepped to yet. A run says how it went in a notification: that the program ran, or that Lean refuses the design, with the action that steps to its problems.
    SucceededCheckDesign: ($, { diagnostics, outputs }) =>
      $.model.check?._tag !== 'Checking'
        ? $.model
        : $.evolve({
            check: { _tag: 'Checked', design: $.model.check.design, diagnostics, outputs },
            problem: null,
            ...(!$.model.check.run
              ? {}
              : diagnostics.accepted
                ? withToast(
                    $.model,
                    'success',
                    'Ran the design. The inspector shows what every stream gave.',
                  )
                : withToast(
                    $.model,
                    'error',
                    `Lean refuses the design: ${diagnostics.refusals.length} ${diagnostics.refusals.length === 1 ? 'problem' : 'problems'}.`,
                    'problems',
                  )),
          }),
    // A run that differs from the kernel of Lean is a fault of the program: the diagnostics stand, as Lean accepts the design, and no output is shown, only the fault in a notification that stays.
    FaultedRunDesign: ($, { diagnostics, fault }) =>
      $.model.check?._tag !== 'Checking'
        ? $.model
        : $.evolve({
            check: { _tag: 'Checked', design: $.model.check.design, diagnostics, outputs: null },
            problem: null,
            ...withToast($.model, 'error', `The program of the design is at fault: ${fault}`),
          }),
    FailedCheckDesign: ($, { reason }) =>
      $.model.check?._tag !== 'Checking'
        ? $.model
        : $.evolve({
            check: { _tag: 'Failed', design: $.model.check.design, reason },
            ...withToast(
              $.model,
              'error',
              `The ${$.model.check.run ? 'run' : 'check'} failed: ${reason}`,
            ),
          }),
    // The editor offers what the checker offers where the checker holds the image the palette was written from; a checker of another image checks against another theory, so the editor offers nothing of it and says why in a notification that stays.
    AnsweredCapabilities: ($, { offer }) =>
      offer === null
        ? $.evolve({ capabilities: null })
        : offer.image === Palette.image
          ? $.evolve({ capabilities: offer })
          : $.evolve({
              capabilities: null,
              ...withToast(
                $.model,
                'error',
                `The checker holds another image of the theory, ${offer.image}, than the palette was written from, ${Palette.image}, so the design cannot be checked until the two are deployed together.`,
              ),
            }),
    // A value joins the opening of the stream, the value its elements start from, in one step of the history; a stream not yet given a value starts as its type gives it.
    ClickedAddValue: ($, { box, parameter }) =>
      Option.match(
        Option.flatMap(parameterTypeOf($.model.design, box, parameter), (type) =>
          type._tag !== 'Stream'
            ? Option.none()
            : Option.flatMap(Value.initialOf(type.element), (element) =>
                Option.map(
                  Option.orElse(
                    Option.fromNullishOr(
                      $.model.design.boxes.find((each) => each.id === box)?.values?.[parameter],
                    ),
                    () => Value.initialOf(type),
                  ),
                  (stream) =>
                    'opening' in stream
                      ? { opening: [...stream.opening, element], rest: stream.rest }
                      : stream,
                ),
              ),
        ),
        {
          onNone: () => $.model,
          onSome: (stream) =>
            $.evolve({
              ...recorded($.model, null),
              design: Design.setValue(box, parameter, stream),
            }),
        },
      ),
    // The value at the index leaves the opening of the stream, in one step of the history.
    ClickedRemoveValue: ($, { box, parameter, index }) =>
      Option.match(
        Option.fromNullishOr(
          $.model.design.boxes.find((each) => each.id === box)?.values?.[parameter],
        ),
        {
          onNone: () => $.model,
          onSome: (stream) =>
            'opening' in stream
              ? $.evolve({
                  ...recorded($.model, null),
                  design: Design.setValue(box, parameter, {
                    opening: Array.remove(stream.opening, index),
                    rest: stream.rest,
                  }),
                })
              : $.model,
        },
      ),
  },
  // The keys of the editor are heard on the whole document, wherever focus is: Escape, in a field too, while something is open, being drawn or dragged, or selected; Delete and Backspace, anywhere but in a field, while something is selected; `/` anywhere but in a field and Command-K or Control-K anywhere, which go to the search of the palette; Command-Enter or Control-Enter anywhere, which runs the design, and with Shift checks it, each while the checker offers it; the keys of copy, paste and duplicate anywhere but in a field, while there is something to copy or paste, so that a text selected in the inspector copies as the browser copies it; Space while the pointer is over the canvas, which pans by a press; and the keys that zoom the view anywhere but in a field, with Command or Control too, which the editor takes from the browser's zoom of the page, as the canvas is what they zoom, and Shift with 1 or 2, which fit the view to every box or to the selected ones, on a layout whose digits need Shift too. A key an element has handled, as a box handles Delete, is left alone.
  subscriptions: ({ model }) => [
    HtmlSubscription.shortcuts([
      ...(model.connecting !== null ||
      model.drawing !== null ||
      model.selected !== null ||
      model.placing !== null ||
      model.marquee !== null ||
      model.quickAdd !== null ||
      model.menu !== null ||
      model.zoomMenu ||
      model.fileMenu ||
      model.renaming !== null
        ? [{ key: 'Escape', message: EditorMessage.PressedEscape(), whileTyping: true }]
        : []),
      { key: 'o', mod: true, message: EditorMessage.ClickedOpen(), whileTyping: true },
      { key: 's', mod: true, message: EditorMessage.PressedSave(), whileTyping: true },
      { key: '?', message: EditorMessage.PressedShortcutsKey() },
      ...['b', 'B'].map((key) => ({
        key,
        mod: true,
        shift: true,
        message: EditorMessage.ToggledInspector(),
      })),
      ...(model.selected === null
        ? []
        : [
            { key: 'Delete', message: EditorMessage.PressedDelete() },
            { key: 'Backspace', message: EditorMessage.PressedDelete() },
          ]),
      ...(selectedBoxesOf(model).length === 0
        ? []
        : [
            { key: 'c', mod: true, message: EditorMessage.PressedCopy() },
            { key: 'd', mod: true, message: EditorMessage.PressedDuplicate() },
          ]),
      ...(model.clipboard === null
        ? []
        : [{ key: 'v', mod: true, message: EditorMessage.PressedPaste() }]),
      ...(model.cursor === null || model.spaceHeld
        ? []
        : [{ key: ' ', message: EditorMessage.PressedSpace() }]),
      { key: '/', message: EditorMessage.PressedSearchKey() },
      { key: 'k', mod: true, message: EditorMessage.PressedSearchKey(), whileTyping: true },
      { key: 'b', mod: true, shift: false, message: EditorMessage.ToggledRail() },
      { key: 'z', mod: true, shift: true, message: EditorMessage.PressedRedo() },
      { key: 'z', mod: true, shift: false, message: EditorMessage.PressedUndo() },
      { key: 'y', ctrl: true, message: EditorMessage.PressedRedo() },
      ...(model.capabilities?.check === true
        ? [
            {
              key: 'Enter',
              mod: true,
              shift: true,
              message: EditorMessage.ClickedCheck(),
              whileTyping: true,
            },
          ]
        : []),
      ...(isRunOffered(model)
        ? [
            {
              key: 'Enter',
              mod: true,
              shift: false,
              message: EditorMessage.ClickedRun(),
              whileTyping: true,
            },
          ]
        : []),
      ...([false, true] as const).flatMap((mod) => [
        { key: '+', mod, message: EditorMessage.PressedZoom({ direction: 'in' }) },
        { key: '=', mod, message: EditorMessage.PressedZoom({ direction: 'in' }) },
        { key: '-', mod, message: EditorMessage.PressedZoom({ direction: 'out' }) },
        { key: '0', mod, message: EditorMessage.PressedZoom({ direction: 'reset' }) },
      ]),
      ...['!', '1'].map((key) => ({
        key,
        shift: true,
        message: EditorMessage.ChoseZoom({ choice: 'fit' }),
      })),
      ...['@', '2'].map((key) => ({
        key,
        shift: true,
        message: EditorMessage.ChoseZoom({ choice: 'selection' }),
      })),
    ]),
    // Space let go ends the pan by a press it allows.
    ...(model.spaceHeld
      ? [
          HtmlSubscription.onDocument('keyup', ({ key }) =>
            key === ' ' ? EditorMessage.ReleasedSpace() : undefined,
          ),
        ]
      : []),
    // The rectangle of the canvas panel, as the browser lays it out and as it changes, which places a box chosen in the palette in the middle of the view; and the wheel over it, which the editor takes from the browser, so that the page neither scrolls nor zooms (`EFFECT-UI.md` entry 46). The panel is found in the document as the Subscription starts, after it is drawn.
    Subscription.direct<null, EditorMessage>('canvas', undefined, null, (_, controls) => {
      const panel = globalThis.document.querySelector('section[aria-label="Canvas"]');
      if (panel === null) return () => undefined;
      const observer = new ResizeObserver(() => {
        const rect = panel.getBoundingClientRect();
        controls.emit(
          EditorMessage.ResizedCanvas({
            x: rect.x,
            y: rect.y,
            width: rect.width,
            height: rect.height,
          }),
        );
      });
      // A wheel scrolls by lines or by pages in some browsers, which are written in CSS pixels here, a line as a step of the grid and a page as the panel.
      const wheel = (event: Event) => {
        if (!(event instanceof WheelEvent)) return;
        event.preventDefault();
        const unit =
          event.deltaMode === 1
            ? Geometry.gridStep
            : event.deltaMode === 2
              ? panel.getBoundingClientRect().height
              : 1;
        controls.emit(
          EditorMessage.WheeledCanvas({
            x: event.clientX,
            y: event.clientY,
            dx: event.deltaX * unit,
            dy: event.deltaY * unit,
            zoom: event.ctrlKey || event.metaKey,
          }),
        );
      };
      observer.observe(panel);
      panel.addEventListener('wheel', wheel, { passive: false });
      return () => {
        observer.disconnect();
        panel.removeEventListener('wheel', wheel);
      };
    }),
    // Every notification of a success goes by itself once it has stayed its time, which the pointer resting on it holds and leaving it lets go on from where it was held: the clock tells when it is shown or let go, and when it is held, which takes the time between off what is left.
    ...model.toasts
      .filter((toast) => toast.kind === 'success')
      .map((toast) =>
        toast.paused
          ? Subscription.make(`held:${toast.id}`, [toast.id], ([id]) =>
              Stream.fromEffect(
                Clock.currentTimeMillis.pipe(
                  Effect.map((at) => EditorMessage.HeldToast({ id, at })),
                ),
              ),
            )
          : Subscription.make(`toast:${toast.id}`, [toast.id, toast.remaining], ([id, remaining]) =>
              Stream.fromEffect(
                Clock.currentTimeMillis.pipe(
                  Effect.map((at) => EditorMessage.ShowedToast({ id, at })),
                ),
              ).pipe(
                Stream.concat(
                  Stream.fromEffect(
                    Effect.sleep(Duration.millis(remaining)).pipe(
                      Effect.as(EditorMessage.ExpiredToast({ id })),
                    ),
                  ),
                ),
              ),
            ),
      ),
    // What the checker beside the editor offers, asked once as the editor starts, so that Check and Run are offered only where a checker of the image of the palette answers. A Story or a Scene runs no Subscription, so a test gives the answer itself.
    Subscription.make(
      'capabilities',
      Stream.fromEffect(
        Capabilities.use((capabilities) => capabilities.read).pipe(
          Effect.map((offer) =>
            EditorMessage.AnsweredCapabilities({ offer: Option.getOrNull(offer) }),
          ),
        ),
      ),
    ),
    // The session as the browser keeps it, keyed on its text, so that every change of the design, the view, the groups, the pins or the palette starts the keeping anew, and the browser keeps the session once it rests.
    ...Exit.match(
      Schema.encodeExit(KeptJson)({
        design: model.design,
        view: model.view,
        collapsed: model.collapsed,
        pinned: model.pinned,
        paletteWidth: model.paletteWidth,
        rail: model.rail,
        inspectorWidth: model.inspectorWidth,
        inspectorFolded: model.inspectorFolded,
        file: model.file,
      }),
      {
        onFailure: () => [],
        onSuccess: (json) => [
          Subscription.make('keep', [json], ([kept]) =>
            Stream.fromEffect(keep(kept)).pipe(Stream.drain),
          ),
        ],
      },
    ),
  ],
  view,
  // The title of the window names the design file, marked while the design has changes the file does not keep, and the application.
  head: ({ model }) => [
    Head.title(
      `${isDirty(model) ? '● ' : ''}${model.file?.name ?? 'Untitled design'} — Falkara Workspace`,
    ),
  ],
});

/** The editor with what it provides itself: the Command that copies the design file, over the clipboard of the browser, the Command that checks the design and what the checker offers, over the fetch of the browser, and the local storage of the browser, which keeps the session. */
export const Editor = EditorNoDeps.pipe(
  Component.provide(
    Layer.mergeAll(
      CopyDesign.layer.pipe(Layer.provide(Clipboard.layer)),
      Layer.mergeAll(CheckDesign.layer, Capabilities.layer).pipe(
        Layer.provide(FetchHttpClient.layer),
      ),
      localStorage,
    ),
  ),
);

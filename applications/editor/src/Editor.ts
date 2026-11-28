import { Clipboard } from '@effect/platform-browser';
import { Command, Component, Head, Subscription, type UiStruct } from '@effect/ui';
import { HtmlCommand, HtmlFiles, HtmlSubscription } from '@effect/ui/html';
import { Array, Effect, Exit, Layer, Option, Result, Schema, Stream } from 'effect';
import { FetchHttpClient, HttpClient, HttpClientRequest, HttpClientResponse } from 'effect/http';

import * as Design from '#src/Design';
import * as Diagnostics from '#src/Diagnostics';
import {
  EditorDef,
  EditorMessage,
  type EditorModel,
  type Pointer,
  type View,
  type ZoomDirection,
  aimedOf,
  boundsOf,
  activeOf,
  groupKey,
  groupsOf,
  isOpen,
  itemsOf,
  placementOf,
} from '#src/EditorDefinition';
import { canvas, paletteItem, searchField, view } from '#src/EditorView';
import * as Geometry from '#src/Geometry';
import * as Palette from '#src/Palette';
import { KeptJson, keep } from '#src/Session';
import { localStorage } from '#src/Storage';
import * as Typing from '#src/Typing';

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

/** What placing a box of a primitive at a place of the canvas changes, after a count of boxes placed before it: the design gains the box, numbered after every box placed before it so that no id is given twice, at the place, with every parameter of the primitive empty; the box is selected, so that the inspector shows it at once and the arrow keys move it; and the canvas highlights it as it appears, so that the eye finds it. */
const withBox = (placed: number, primitive: Palette.Primitive, place: Design.Position) =>
  ({
    design: Design.add({
      id: `box-${placed + 1}`,
      primitive: primitive.name,
      position: place,
      parameters: Object.fromEntries(primitive.parameters.map(({ name }) => [name, ''])),
    }),
    placed: placed + 1,
    selected: { _tag: 'Box', id: `box-${placed + 1}` },
    inserted: `box-${placed + 1}`,
  }) satisfies UiStruct.EvolveFields<EditorModel>;

/** Where a box of a primitive chosen in the palette is placed: in the middle of the view where the browser has given the size of the canvas panel, else a little down and to the right of the last from the top left corner of the view; on the grid, and moved down and to the right by two steps until no box of the design lies exactly there, so that it never hides one. */
const insertionOf = (model: EditorModel, primitive: Palette.Primitive): Design.Position => {
  const start = Geometry.snap(
    model.panelSize === null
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
          x: (model.panelSize.width / 2 - model.view.x) / model.view.zoom - Geometry.boxWidth / 2,
          y:
            (model.panelSize.height / 2 - model.view.y) / model.view.zoom -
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

/** What drawing a wire into the design of the editor changes, when the types of the design with the wire unify: the design gains the wire, in one step of the history, and the wire is selected, so that the inspector shows it at once, and no refusal stands. Otherwise the design stays as it is and keeps the refusal of the wire, which the canvas announces and the inspector shows. */
const withWire = (model: EditorModel, wire: Design.Wire) =>
  Result.match(Typing.solve(Design.connect(wire)(model.design), Palette.primitives), {
    onSuccess: () =>
      ({
        ...recorded(model, null),
        design: Design.connect(wire),
        selected: { _tag: 'Wire', to: wire.to },
        refused: null,
      }) satisfies UiStruct.EvolveFields<EditorModel>,
    onFailure: (mismatch) => ({ refused: mismatch }) satisfies UiStruct.EvolveFields<EditorModel>,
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
    connecting: (connecting) => (connecting?.box === id ? null : connecting),
    dragging: (dragging) => (dragging?.box === id ? null : dragging),
    drawing: (drawing) => (drawing?.from.box === id ? null : drawing),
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

/** The Command that reads a design file the person chose and says whether it holds a design the editor could have made: a text the schema of the design file decodes, whose wires unify as the editor draws them. A file read anew interrupts the read before it, so that the last file chosen is the one opened. */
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
          Result.match(Typing.solve(design, Palette.primitives), {
            onSuccess: () => EditorMessage.OpenedDesign({ name: file.name, design }),
            onFailure: (mismatch) =>
              EditorMessage.RefusedDesign({
                name: file.name,
                reason: `The wire from ${mismatch.wire.from.port} of ${mismatch.wire.from.box} into ${mismatch.wire.to.port} of ${mismatch.wire.to.box} does not unify: the output gives ${Typing.format(mismatch.from)}, and the input takes ${Typing.format(mismatch.to)}.`,
              }),
          }),
      }),
    ),
);

/** The Command that has the translator check a design, and run its program where it is to: it posts the design file to `/design/check`, which the development server answers with the diagnostics the translator wrote, or to `/design/run`, which it answers with the diagnostics and the first elements of every stream of the program, and says what came back, or why nothing did. It reaches the server through the HTTP client of Effect, so that a test gives it diagnostics of its own. */
export class CheckDesign extends Command.Service<CheckDesign>()('editor/CheckDesign', {
  args: { design: Design.Design, run: Schema.Boolean },
  success: EditorMessage,
}) {
  /** The Command over the HTTP client of Effect, whose answer must have a status of success and be an answer of the development server. */
  static readonly layer = this.toLayer(
    Effect.gen(function* () {
      const client = (yield* HttpClient.HttpClient).pipe(HttpClient.filterStatusOk);
      return ({ design, run }) =>
        Schema.encodeEffect(Design.DesignJson)(design).pipe(
          Effect.flatMap((json) =>
            client.execute(
              HttpClientRequest.post(run ? '/design/run' : '/design/check').pipe(
                HttpClientRequest.bodyText(json, 'application/json'),
              ),
            ),
          ),
          Effect.flatMap(HttpClientResponse.schemaBodyJson(Diagnostics.Answer)),
          Effect.match({
            onSuccess: ({ diagnostics, outputs }) =>
              EditorMessage.SucceededCheckDesign({ diagnostics, outputs }),
            onFailure: (error) => EditorMessage.FailedCheckDesign({ reason: error.message }),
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
}

/**
 * The editor without the Layers it provides itself, for a test that provides its own. The palette is searched and its groups opened and closed, and a primitive is pinned to its first group; a primitive chosen in the palette places a box of it on the canvas, and one dragged from the palette places it where it is released, the box following the pointer as one moved does; a box is selected by a click, by focus or from the inspector, moved by dragging its header, drawn to the grid as it follows the pointer, or on the grid by the arrow keys, and deleted by Delete or from the inspector; a wire is drawn by dragging from an output port to an input port of another box, or by choosing the one and then the other, as the keyboard does, is refused where the types of the design with it do not unify, and is selected by a click or from the inspector and removed by Delete or from the inspector. A design file is opened from the inspector, in place of the design on the canvas, when it holds a design the editor could have made. The design is checked by Lean, or checked and run, from the bar over the canvas, and what Lean refuses is marked on the canvas and said in the inspector until the design changes. The view is panned by dragging the canvas or by the arrow keys on it, and zoomed by its buttons, by keys and by a pinch. Everything it holds beyond the design is what the person is doing at the moment.
 */
export const EditorNoDeps = EditorDef.make({
  init: () => ({
    design: Design.empty,
    placed: 0,
    selected: null,
    connecting: null,
    dragging: null,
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
    panelSize: null,
    inserted: null,
    history: { past: [], future: [] },
    edit: null,
    view: { x: 0, y: 0, zoom: 1 },
    panning: null,
    copied: null,
    opened: null,
    refused: null,
    check: null,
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
    ResizedCanvas: ($, { width, height }) => $.evolve({ panelSize: { width, height } }),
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
            selected: null,
            connecting: null,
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
            selected: null,
            connecting: null,
            refused: null,
            inserted: null,
          }),
      }),
    // The session the browser keeps is taken up as the editor starts: its design and its view, unless a box was placed before the browser answered, which the person is working on; and its closed groups and its pins, those the palette still offers, first, before every pin made meanwhile, and the width and the fold of the palette. A box placed next is numbered after the highest number the design gives a box, so that no id is given twice.
    RestoredSession: ($, { design, view, collapsed, pinned, paletteWidth, rail }) =>
      $.evolve({
        ...($.model.design.boxes.length > 0
          ? {}
          : {
              design,
              view,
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
      }),
    ClickedBox: ($, { id }) => $.evolve({ selected: { _tag: 'Box', id } }),
    FocusedBox: ($, { id }) => $.evolve({ selected: { _tag: 'Box', id } }),
    // The box moves by a step of the grid in the direction of the key and lands on the grid, as far as the keys take it, as the canvas has no edge; the moves of one box key after key are one step of the history.
    PressedBoxArrow: ($, { id, key }) =>
      Option.match(
        Array.findFirst($.model.design.boxes, (box) => box.id === id),
        {
          onNone: () => $.model,
          onSome: (box) =>
            $.evolve({
              ...recorded($.model, `move:${id}`),
              design: Design.move(
                id,
                Geometry.snap({
                  x:
                    box.position.x +
                    (key === 'ArrowLeft'
                      ? -Geometry.gridStep
                      : key === 'ArrowRight'
                        ? Geometry.gridStep
                        : 0),
                  y:
                    box.position.y +
                    (key === 'ArrowUp'
                      ? -Geometry.gridStep
                      : key === 'ArrowDown'
                        ? Geometry.gridStep
                        : 0),
                }),
              ),
            }),
        },
      ),
    // The box held focus, or something in it did, and is gone with it: focus goes to the canvas rather than be lost to the document.
    PressedBoxDelete: ($, { id }) =>
      $.evolve({ ...withoutBox(id, $.model.design), ...recorded($.model, null) }).run(
        HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop),
      ),
    // The press selects the box and starts dragging it, from where the box lies and where the pointer is.
    PressedHeader: ($, { id, x, y }) =>
      Option.match(
        Array.findFirst($.model.design.boxes, (box) => box.id === id),
        {
          onNone: () => $.model,
          onSome: (box) =>
            $.evolve({
              selected: { _tag: 'Box', id },
              dragging: { box: id, pointer: { x, y }, origin: box.position },
            }),
        },
      ),
    // The box goes as far from where it lay as the pointer went from where it pressed, over the zoom, as the pointer moves in the viewport and the box on the canvas, drawn to the grid, as a box dragged from the palette is.
    MovedPointer: ($, { x, y }) =>
      $.model.dragging === null
        ? $.model
        : $.evolve({
            design: Design.move(
              $.model.dragging.box,
              Geometry.attract({
                x: $.model.dragging.origin.x + (x - $.model.dragging.pointer.x) / $.model.view.zoom,
                y: $.model.dragging.origin.y + (y - $.model.dragging.pointer.y) / $.model.view.zoom,
              }),
            ),
          }),
    // A drag that moved the box is one step of the history, from where the box lay as it was pressed.
    ReleasedPointer: ($) =>
      $.model.dragging === null
        ? $.model
        : $.evolve({
            ...(Array.some(
              $.model.design.boxes,
              (box) =>
                box.id === $.model.dragging?.box &&
                (box.position.x !== $.model.dragging.origin.x ||
                  box.position.y !== $.model.dragging.origin.y),
            )
              ? recorded(
                  {
                    ...$.model,
                    design: Design.move(
                      $.model.dragging.box,
                      $.model.dragging.origin,
                    )($.model.design),
                  },
                  null,
                )
              : {}),
            dragging: null,
          }),
    // The browser took the press over, so the drag never ended where the person meant: the box goes back to where it lay.
    CancelledPointer: ($) =>
      $.model.dragging === null
        ? $.model
        : $.evolve({
            design: Design.move($.model.dragging.box, $.model.dragging.origin),
            dragging: null,
          }),
    // A wire starts at the port, or the wire that started there is given up when the port is clicked again; either way the refusal of the last wire is done with.
    // The click a pointer sends as it ends a drag starts no wire of its own: the drag drew its wire, gave it up, or was refused.
    ClickedOutput: ($, { box, port, pointer }) =>
      pointer && $.model.dragged
        ? $.evolve({ dragged: false })
        : $.evolve({
            selected: { _tag: 'Box', id: box },
            connecting: (connecting) =>
              connecting?.box === box && connecting.port === port ? null : { box, port },
            refused: null,
          }),
    // The press may become a drag that draws a wire, or stay the click it starts as; the refusal of the last wire is done with.
    PressedOutput: ($, { box, port, x, y }) =>
      $.evolve({
        selected: { _tag: 'Box', id: box },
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
    // A drag released over an input port the wire can enter draws the wire where its types unify, or keeps its refusal where they do not; released anywhere else, it draws nothing. A press that never became a drag is a click, which the browser sends next.
    ReleasedWire: ($, { x, y }) =>
      Option.match(Option.fromNullishOr($.model.drawing), {
        onNone: () => $.model,
        onSome: (drawing) =>
          Option.match(aimedOf({ ...$.model, drawing: { ...drawing, pointer: { x, y } } }), {
            onNone: () => $.evolve({ drawing: null }),
            onSome: (to) =>
              $.evolve({ ...withWire($.model, { from: drawing.from, to }), drawing: null }),
          }),
      }),
    CancelledWire: ($) => $.evolve({ drawing: null }),
    // The wire being drawn enters the port where its types unify, and is selected, or is refused where they do not; either way it is no longer being drawn. Without a wire being drawn, or from the same box, which no composition of the theory wires to itself, the click changes nothing.
    ClickedInput: ($, { box, port }) =>
      $.model.connecting === null || $.model.connecting.box === box
        ? $.model
        : $.evolve({
            ...withWire($.model, { from: $.model.connecting, to: { box, port } }),
            connecting: null,
          }),
    // A click on the canvas deselects and gives up the wire started by a click; the click a pointer sends as it ends a pan only ends the pan.
    ClickedCanvas: ($) =>
      $.model.dragged
        ? $.evolve({ dragged: false })
        : $.evolve({ selected: null, connecting: null }),
    // The first press starts panning the view from where it is. A second pointer, as a second finger, joins it to zoom: both are taken anew from where they are, with the view as it is, and the panel is measured, which places their midpoint in it; the press is a drag from then on. A third pointer is ignored.
    PressedCanvas: ($, { pointer, x, y }) =>
      $.model.panning === null
        ? $.evolve({
            dragged: false,
            panning: {
              pointers: [{ id: pointer, x, y }],
              anchor: [{ id: pointer, x, y }],
              from: $.model.view,
              origin: null,
            },
          })
        : $.model.panning.pointers.length !== 1 ||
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
    // The view follows the pointers. As a pointer first goes farther than the drag threshold from where it pressed, the press becomes a drag, so that the click that ends it deselects nothing.
    MovedCanvas: ($, { pointer, x, y }) =>
      Option.match(
        Option.fromNullishOr($.model.panning).pipe(
          Option.filter((panning) => panning.pointers.some((pressing) => pressing.id === pointer)),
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
    // A lifted pointer leaves the others where they are, taken anew with the view as it is, so that a pinch that loses a finger goes on as a pan; the last ends the pan where the view is.
    ReleasedCanvas: ($, { pointer }) =>
      $.evolve({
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
      }),
    // The browser took a press over, as when a touch becomes a gesture of its own: the view stays where the pan brought it, as nothing was made or lost by it, and the pan ends.
    CancelledCanvas: ($, { pointer }) =>
      $.evolve({
        panning: (panning) =>
          panning === null || !panning.pointers.some((pressing) => pressing.id === pointer)
            ? panning
            : null,
      }),
    // Zooming by a button or a key keeps the centre of the panel where it is, which the panel is measured for.
    ClickedZoom: ($, { direction }) => $.run(zoomAboutCentre($.model.view, direction)),
    PressedZoom: ($, { direction }) => $.run(zoomAboutCentre($.model.view, direction)),
    // The point of the canvas at the centre of the panel stays there as the canvas is drawn at the new zoom; a panel that is not drawn zooms about its corner.
    CompletedMeasureZoom: ($, { zoom, centre }) =>
      $.evolve({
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
    ClickedWire: ($, { to }) => $.evolve({ selected: { _tag: 'Wire', to } }),
    // The box or the wire chosen in the inspector is selected, and highlighted on the canvas; the panel is measured, so that it is brought into view if it lies outside.
    ClickedEntity: ($, { entity }) =>
      $.evolve({ selected: entity }).run(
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
    // Escape gives up the wire being drawn first, by either way, and deselects only when none is.
    PressedEscape: ($) =>
      $.model.placing !== null
        ? $.evolve({ placing: null, dragged: false })
        : $.model.connecting === null && $.model.drawing === null
          ? $.evolve({ selected: null })
          : $.evolve({ connecting: null, drawing: null }),
    // The selected box or wire is deleted, in one step of the history. Focus may have been on what is gone, a box or the item of the inspector that named it, so it goes to the canvas rather than be lost to the document.
    PressedDelete: ($) =>
      $.model.selected === null
        ? $.model
        : $.model.selected._tag === 'Box'
          ? $.evolve({
              ...withoutBox($.model.selected.id, $.model.design),
              ...recorded($.model, null),
            }).run(HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop))
          : $.evolve({
              ...recorded($.model, null),
              design: Design.disconnect($.model.selected.to),
              selected: null,
            }).run(HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop)),
    // A parameter written letter by letter is one step of the history.
    UpdatedParameter: ($, { name, value }) =>
      $.model.selected?._tag !== 'Box'
        ? $.model
        : $.evolve({
            ...recorded($.model, `parameter:${$.model.selected.id}:${name}`),
            design: Design.setParameter($.model.selected.id, name, value),
          }),
    // The button is gone with the box, so focus goes to the canvas rather than be lost to the document.
    ClickedDelete: ($) =>
      $.model.selected?._tag !== 'Box'
        ? $.model
        : $.evolve({
            ...withoutBox($.model.selected.id, $.model.design),
            ...recorded($.model, null),
          }).run(HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop)),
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
        onSuccess: (json) => $.evolve({ copied: null }).run(CopyDesign.make({ json })),
      }),
    SucceededCopyDesign: ($, { json }) => $.evolve({ copied: { json, succeeded: true } }),
    FailedCopyDesign: ($, { json }) => $.evolve({ copied: { json, succeeded: false } }),
    // The browser's picker offers JSON files, and neither the outcome of the file chosen before nor that of the last copy is said any longer, as the status says the last of them.
    ClickedOpen: ($) =>
      $.evolve({ opened: null, copied: null }).run(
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
    // The design of the file takes the place of the one on the canvas, shown from the origin at its own size, as the file places its boxes; nothing the person was doing to the design before stays, nor anything said of it. A box placed next is numbered after the highest number the file gives a box, so that no id is given twice.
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
        selected: null,
        connecting: null,
        dragging: null,
        drawing: null,
        dragged: false,
        view: { x: 0, y: 0, zoom: 1 },
        panning: null,
        copied: null,
        opened: { _tag: 'Opened', name, design },
        refused: null,
        check: null,
      }),
    RefusedDesign: ($, { name, reason }) => $.evolve({ opened: { _tag: 'Refused', name, reason } }),
    // The design as it stands goes to the translator; a check still running is left to finish, as the button waits for it.
    ClickedCheck: ($) =>
      $.model.check?._tag === 'Checking'
        ? $.model
        : $.evolve({ check: { _tag: 'Checking', design: $.model.design, run: false } }).run(
            CheckDesign.make({ design: $.model.design, run: false }),
          ),
    // The design as it stands goes to the translator and its program runs where Lean accepts it; a check still running is left to finish, as the button waits for it.
    ClickedRun: ($) =>
      $.model.check?._tag === 'Checking'
        ? $.model
        : $.evolve({ check: { _tag: 'Checking', design: $.model.design, run: true } }).run(
            CheckDesign.make({ design: $.model.design, run: true }),
          ),
    // The outcome belongs to the design being checked, the one check that runs at a time.
    SucceededCheckDesign: ($, { diagnostics, outputs }) =>
      $.model.check?._tag === 'Checking'
        ? $.evolve({
            check: { _tag: 'Checked', design: $.model.check.design, diagnostics, outputs },
          })
        : $.model,
    FailedCheckDesign: ($, { reason }) =>
      $.model.check?._tag === 'Checking'
        ? $.evolve({ check: { _tag: 'Failed', design: $.model.check.design, reason } })
        : $.model,
  },
  // The keys of the editor are heard on the whole document, wherever focus is: Escape, in a field too, while there is a wire to give up or something to deselect; Delete and Backspace, anywhere but in a field, while something is selected; `/` anywhere but in a field and Command-K or Control-K anywhere, which go to the search of the palette; and the keys that zoom the view anywhere but in a field, as the browser's own zoom with Control or Command is left to the browser. A key an element has handled, as a box handles Delete, is left alone.
  subscriptions: ({ model }) => [
    HtmlSubscription.shortcuts([
      ...(model.connecting !== null ||
      model.drawing !== null ||
      model.selected !== null ||
      model.placing !== null
        ? [{ key: 'Escape', message: EditorMessage.PressedEscape(), whileTyping: true }]
        : []),
      ...(model.selected === null
        ? []
        : [
            { key: 'Delete', message: EditorMessage.PressedDelete() },
            { key: 'Backspace', message: EditorMessage.PressedDelete() },
          ]),
      { key: '/', message: EditorMessage.PressedSearchKey() },
      { key: 'k', mod: true, message: EditorMessage.PressedSearchKey(), whileTyping: true },
      { key: 'b', mod: true, message: EditorMessage.ToggledRail() },
      { key: 'z', mod: true, shift: true, message: EditorMessage.PressedRedo() },
      { key: 'z', mod: true, shift: false, message: EditorMessage.PressedUndo() },
      { key: 'y', ctrl: true, message: EditorMessage.PressedRedo() },
      { key: '+', message: EditorMessage.PressedZoom({ direction: 'in' }) },
      { key: '=', message: EditorMessage.PressedZoom({ direction: 'in' }) },
      { key: '-', message: EditorMessage.PressedZoom({ direction: 'out' }) },
      { key: '0', message: EditorMessage.PressedZoom({ direction: 'reset' }) },
    ]),
    // The size of the canvas panel, as the browser lays it out and as it changes, which places a box chosen in the palette in the middle of the view. The panel is found in the document as the Subscription starts, after it is drawn.
    Subscription.direct<null, EditorMessage>('canvasSize', undefined, null, (_, controls) => {
      const panel = globalThis.document.querySelector('section[aria-label="Canvas"]');
      if (panel === null) return () => undefined;
      const observer = new ResizeObserver((entries) =>
        entries.forEach((entry) =>
          controls.emit(
            EditorMessage.ResizedCanvas({
              width: entry.contentRect.width,
              height: entry.contentRect.height,
            }),
          ),
        ),
      );
      observer.observe(panel);
      return () => observer.disconnect();
    }),
    // The session as the browser keeps it, keyed on its text, so that every change of the design, the view, the groups, the pins or the palette starts the keeping anew, and the browser keeps the session once it rests.
    ...Exit.match(
      Schema.encodeExit(KeptJson)({
        design: model.design,
        view: model.view,
        collapsed: model.collapsed,
        pinned: model.pinned,
        paletteWidth: model.paletteWidth,
        rail: model.rail,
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
  head: () => [Head.title('Falkara Workspace')],
});

/** The editor with what it provides itself: the Command that copies the design file, over the clipboard of the browser, the Command that checks the design, over the fetch of the browser, and the local storage of the browser, which keeps the session. */
export const Editor = EditorNoDeps.pipe(
  Component.provide(
    Layer.mergeAll(
      CopyDesign.layer.pipe(Layer.provide(Clipboard.layer)),
      CheckDesign.layer.pipe(Layer.provide(FetchHttpClient.layer)),
      localStorage,
    ),
  ),
);

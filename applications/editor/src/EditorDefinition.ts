import { UiSchema } from '@effect/ui';
import { Html } from '@effect/ui/html';
import { Array, Option, Schema } from 'effect';

import { Design, Port, Position, isSameElaboration } from '#src/Design';
import * as Diagnostics from '#src/Diagnostics';
import * as Geometry from '#src/Geometry';
import * as Palette from '#src/Palette';
import * as Typing from '#src/Typing';

/** A schema of how the canvas is shown in its panel: where the origin of the canvas lies in the panel, in CSS pixels of the panel, and the factor the canvas is drawn larger or smaller by. A point of the canvas lies in the panel at the point times the zoom, plus the origin. The canvas has no edge, so the view pans without limit. */
export const View = Schema.Struct({
  /** How far the origin of the canvas lies right of the left edge of the panel, negative to its left. */
  x: Schema.Finite,
  /** How far the origin of the canvas lies below the top edge of the panel, negative above it. */
  y: Schema.Finite,
  /** The factor the canvas is drawn by, one at its own size. */
  zoom: Schema.Finite,
});

/** How the canvas is shown in its panel. */
export type View = typeof View.Type;

/** A schema of a pointer pressing the canvas: the id the browser tells it by from other pointers, as two fingers of a touch, and where it is in the viewport. */
export const Pointer = Schema.Struct({
  /** The id of the pointer. */
  id: Schema.Finite,
  /** Where the pointer is in the viewport, from the left. */
  x: Schema.Finite,
  /** Where the pointer is in the viewport, from the top. */
  y: Schema.Finite,
});

/** A pointer pressing the canvas. */
export type Pointer = typeof Pointer.Type;

/** A schema of a rectangle in the viewport: where its top left corner lies, and its size, in CSS pixels. */
export const Rectangle = Schema.Struct({
  /** How far the left edge lies from the left of the viewport. */
  x: Schema.Finite,
  /** How far the top edge lies from the top of the viewport. */
  y: Schema.Finite,
  /** The width. */
  width: Schema.Finite,
  /** The height. */
  height: Schema.Finite,
});

/** A rectangle in the viewport. */
export type Rectangle = typeof Rectangle.Type;

/** A schema of the groups of the palette: the primitives the person pinned, first, and every category of primitives. */
export const Group = Schema.Union([Schema.Literal('pinned'), Palette.Category]);

/** A group of the palette. */
export type Group = typeof Group.Type;

/** A schema of what can be selected in the design: a box, by its id, or a wire, by the input port it enters, which names it, as no input port takes two wires. */
export const Entity = Schema.Union([
  Schema.TaggedStruct('Box', {
    /** The id of the box. */
    id: Schema.String,
  }),
  Schema.TaggedStruct('Wire', {
    /** The input port the wire enters. */
    to: Port,
  }),
]);

/** What can be selected in the design: a box or a wire. */
export type Entity = typeof Entity.Type;

/** A schema of the last check of the design by Lean, which a run of the design makes too: running, done with the diagnostics the translator wrote and the outputs of a run, or failed before the translator answered; each with the design it checks, which tells whether the design changed since. */
export const Check = Schema.Union([
  Schema.TaggedStruct('Checking', {
    /** The design being checked. */
    design: Design,
    /** Whether the program of the design is to run once Lean accepts it. */
    run: Schema.Boolean,
  }),
  Schema.TaggedStruct('Checked', {
    /** The design that was checked. */
    design: Design,
    /** What the translator wrote of the design. */
    diagnostics: Diagnostics.Diagnostics,
    /** The first elements of every stream the program gave, if the design was run. */
    outputs: Schema.NullOr(Diagnostics.Outputs),
  }),
  Schema.TaggedStruct('Failed', {
    /** The design that was to be checked. */
    design: Design,
    /** Why no diagnostics came back, as the request or the reading of the answer failed. */
    reason: Schema.String,
  }),
]);

/** The last check of the design by Lean. */
export type Check = typeof Check.Type;

/** A schema of the last design file chosen to be opened, by its name: opened, with the design it held, which tells whether the design changed since; or refused, for the reason the file is no design the editor could have made. */
export const Opened = Schema.Union([
  Schema.TaggedStruct('Opened', {
    /** The name of the file. */
    name: Schema.String,
    /** The design the file held, which the canvas took. */
    design: Design,
  }),
  Schema.TaggedStruct('Refused', {
    /** The name of the file. */
    name: Schema.String,
    /** Why the design on the canvas stayed: the file could not be read, held no design, or held a wire whose types do not unify. */
    reason: Schema.String,
  }),
]);

/** The last design file chosen to be opened. */
export type Opened = typeof Opened.Type;

/** A schema of what the editor holds: the design, and what the person is doing to it, which no design file keeps. */
export const EditorModel = Schema.Struct({
  /** The design on the canvas. */
  design: Design,
  /** How many boxes were ever placed, which numbers the next one so that no id is given twice, even after a box is deleted. */
  placed: Schema.Int,
  /** The box or the wire the inspector shows and the canvas highlights, if one is selected. */
  selected: Schema.NullOr(Entity),
  /** The output port a wire is being drawn from, until an input port is chosen or the drawing is given up. */
  connecting: Schema.NullOr(Port),
  /** The box being dragged by its header: where the pointer pressed it and where the box lay then, so that every move places the box by how far the pointer went, and a cancelled drag puts it back. */
  dragging: Schema.NullOr(
    Schema.Struct({
      /** The id of the box. */
      box: Schema.String,
      /** Where the pointer pressed the header, in the viewport. */
      pointer: Position,
      /** Where the box lay when it was pressed, on the canvas. */
      origin: Position,
    }),
  ),
  /** The press on an output port that may become a wire drawn by dragging: the port, where the pointer pressed it and where it is now, both in the viewport, and where the corner of the canvas panel lies in the viewport, once it is measured, which with the view places the pointer on the canvas. */
  drawing: Schema.NullOr(
    Schema.Struct({
      /** The output port that was pressed. */
      from: Port,
      /** Where the pointer pressed the port, in the viewport. */
      press: Position,
      /** Where the pointer is, in the viewport. */
      pointer: Position,
      /** Where the top left corner of the canvas panel lies in the viewport, until it is measured. */
      origin: Schema.NullOr(Position),
    }),
  ),
  /** Whether the pointer went farther than the drag threshold since it last pressed an output port, the canvas or a primitive of the palette, which makes the press a drag: a wire follows the pointer, the view pans, or a box of the primitive follows it onto the canvas, and the click the browser sends as the press ends does nothing of its own. */
  dragged: Schema.Boolean,
  /** The press on a primitive of the palette that may become a drag that places a box of it: the primitive, where the pointer pressed and where it is now, both in the viewport, and the rectangle of the canvas panel in the viewport once it is measured, which tells whether the pointer is over the canvas and with the view places it there. */
  placing: Schema.NullOr(
    Schema.Struct({
      /** The name of the primitive pressed. */
      primitive: Schema.String,
      /** Where the pointer pressed, in the viewport. */
      press: Position,
      /** Where the pointer is, in the viewport. */
      pointer: Position,
      /** The rectangle of the canvas panel in the viewport, until it is measured. */
      panel: Schema.NullOr(Rectangle),
    }),
  ),
  /** The text the palette is searched by, which shows only the primitives whose title or category holds it, every group open; the whole palette while it is empty. */
  search: Schema.String,
  /** The groups of the palette the person closed, which stay closed until they are opened again, unless a search shows them. */
  collapsed: Schema.Array(Group),
  /** The primitives the person pinned, by name, in the order they were pinned, which the first group of the palette shows. */
  pinned: Schema.Array(Schema.String),
  /** The item of the palette, a group or a row of one, by its key, that takes the keyboard's focus when the list is tabbed into, as the list is one stop of the order of focus; the first item where none is, or where it is no longer shown. */
  active: Schema.NullOr(Schema.String),
  /** The width of the palette in CSS pixels, which the person sets by dragging its edge, between `Geometry.paletteWidths`. */
  paletteWidth: Schema.Finite,
  /** Whether the palette is folded to a rail of the glyphs of the primitives. */
  rail: Schema.Boolean,
  /** The drag of the edge of the palette: where the pointer pressed it, in the viewport, and the width of the palette then. */
  resizing: Schema.NullOr(Schema.Struct({ pointer: Schema.Finite, from: Schema.Finite })),
  /** The size of the canvas panel as the browser last gave it, which places a box chosen in the palette in the middle of the view; unknown until the browser gives it. */
  panelSize: Schema.NullOr(Schema.Struct({ width: Schema.Finite, height: Schema.Finite })),
  /** The box placed last from the palette, which the canvas highlights as it appears, so that the eye finds it. */
  inserted: Schema.NullOr(Schema.String),
  /** The designs before the one on the canvas, the last the latest, which undo goes back to, and those after it, the first the next, which redo goes forward to. */
  history: Schema.Struct({ past: Schema.Array(Design), future: Schema.Array(Design) }),
  /** The kind of the last change of the design, such as the writing of a parameter of a box, which a change of the same kind right after it joins, so that a parameter written letter by letter or a box moved key by key is undone in one step. */
  edit: Schema.NullOr(Schema.String),
  /** How the canvas is shown in its panel, which panning and zooming change and no design file keeps. */
  view: View,
  /** The pointers pressing the canvas where no box lies, which pan the view, and with two, as two fingers, zoom it: where each is now, where they were and how the view was as the last of them pressed, and where the top left corner of the canvas panel lies in the viewport once it is measured, which places the pointers in the panel. */
  panning: Schema.NullOr(
    Schema.Struct({
      /** The pointers pressing the canvas, at most two, where they are now. */
      pointers: Schema.Array(Pointer),
      /** The pointers as the last of them pressed, or as one of them was lifted, where each was then. */
      anchor: Schema.Array(Pointer),
      /** How the canvas was shown as the last of the pointers pressed, or as one of them was lifted. */
      from: View,
      /** Where the top left corner of the canvas panel lies in the viewport, until it is measured. */
      origin: Schema.NullOr(Position),
    }),
  ),
  /** The last copy of the design file to the clipboard: the text that was copied and whether the clipboard took it, which the inspector says for as long as the design file is that text. */
  copied: Schema.NullOr(
    Schema.Struct({
      /** The text of the design file that was copied. */
      json: Schema.String,
      /** Whether the clipboard took the text. */
      succeeded: Schema.Boolean,
    }),
  ),
  /** The last design file chosen to be opened, which the inspector says: opened, for as long as the design stays what the file held; refused, until another file is chosen. */
  opened: Schema.NullOr(Opened),
  /** The last wire refused as its types do not unify with those of the design, which the canvas announces and the inspector shows until a wire is drawn or started anew. */
  refused: Schema.NullOr(Typing.Mismatch),
  /** The last check of the design by Lean, if the design was ever checked. */
  check: Schema.NullOr(Check),
});

/** What the editor holds. */
export type EditorModel = typeof EditorModel.Type;

/** Whether the design changed since its last check in a way Lean reads: a box or a wire added or removed, or a parameter written anew; moving a box changes nothing Lean reads. */
export const isStale = (model: EditorModel): boolean =>
  model.check !== null && !isSameElaboration(model.check.design, model.design);

/** The diagnostics of the design as it stands: those of the last check, if it is done and the design has not changed since in a way Lean reads. */
export const diagnosticsOf = (model: EditorModel): Option.Option<Diagnostics.Diagnostics> =>
  model.check?._tag === 'Checked' && !isStale(model)
    ? Option.some(model.check.diagnostics)
    : Option.none();

/** The groups of the palette, in the order it shows them, each with its title and the primitives of it that the search shows: first the primitives the person pinned, in the order they were pinned, then every category with its primitives in the order of the theory. */
export const groupsOf = (
  model: EditorModel,
): ReadonlyArray<{
  readonly group: Group;
  readonly title: string;
  readonly primitives: ReadonlyArray<Palette.Primitive>;
}> =>
  [
    {
      group: 'pinned' as const,
      title: 'Pinned',
      primitives: model.pinned.flatMap((name) => Option.toArray(Palette.find(name))),
    },
    ...Palette.categories.map(({ category, title }) => ({
      group: category,
      title,
      primitives: Palette.primitives.filter(
        (primitive) => Palette.categoryOf(primitive) === category,
      ),
    })),
  ]
    .map(({ group, title, primitives }) => ({
      group,
      title,
      primitives: primitives.filter((primitive) => Palette.matches(primitive, model.search)),
    }))
    .filter(({ primitives }) => primitives.length > 0);

/** Whether a group of the palette shows its rows: while a search shows it, else unless the person closed it. */
export const isOpen = (model: EditorModel, group: Group): boolean =>
  model.search.trim() !== '' || !model.collapsed.includes(group);

/** The key of a group of the palette, which names it among the items of the palette. */
export const groupKey = (group: Group): string => `group:${group}`;

/** The key of a row of the palette, which names it among the items of the palette by its group too, as a pinned primitive has a row in two groups. */
export const rowKey = (group: Group, primitive: Palette.Primitive): string =>
  `row:${group}:${primitive.name}`;

/** The items of the palette the keyboard moves between, in the order they are shown: every group shown, and after each the rows it shows. */
export const itemsOf = (
  model: EditorModel,
): ReadonlyArray<{
  readonly key: string;
  readonly group: Group;
  readonly primitive: Palette.Primitive | null;
}> =>
  groupsOf(model).flatMap(({ group, primitives }) => [
    { key: groupKey(group), group, primitive: null },
    ...(isOpen(model, group)
      ? primitives.map((primitive) => ({ key: rowKey(group, primitive), group, primitive }))
      : []),
  ]);

/** The item of the palette that takes the keyboard's focus: the active one where it is shown, else the first. */
export const activeOf = (model: EditorModel): string | null => {
  const items = itemsOf(model);
  return items.some(({ key }) => key === model.active) ? model.active : (items[0]?.key ?? null);
};

/** Where a box of the primitive dragged from the palette would lie on the canvas, if the press is a drag, the canvas panel is measured, and the pointer is over it: the point of the canvas under the pointer, through the view, in the middle of the header of the box, where a box is held, drawn to the grid as a box dragged on the canvas is, so that a box placed from the palette and a box moved follow the pointer alike. */
export const placementOf = (model: EditorModel): Option.Option<Position> =>
  model.placing === null ||
  model.placing.panel === null ||
  !model.dragged ||
  model.placing.pointer.x < model.placing.panel.x ||
  model.placing.pointer.y < model.placing.panel.y ||
  model.placing.pointer.x > model.placing.panel.x + model.placing.panel.width ||
  model.placing.pointer.y > model.placing.panel.y + model.placing.panel.height
    ? Option.none()
    : Option.some(
        Geometry.attract({
          x:
            (model.placing.pointer.x - model.placing.panel.x - model.view.x) / model.view.zoom -
            Geometry.boxWidth / 2,
          y:
            (model.placing.pointer.y - model.placing.panel.y - model.view.y) / model.view.zoom -
            Geometry.headerHeight / 2,
        }),
      );

/** The output port a wire is being drawn from by either way, if one is: the port chosen by a click or by the keyboard, or the port a drag started on. */
export const sourceOf = (model: EditorModel): Port | null =>
  model.connecting ?? (model.drawing !== null && model.dragged ? model.drawing.from : null);

/** Where the pointer that drags a wire is on the canvas, once the canvas panel is measured and the press is a drag: its place in the panel, less the origin of the canvas, over the zoom, so that it holds at every zoom and pan. */
export const pointerOf = (model: EditorModel): Option.Option<Position> =>
  model.drawing === null || model.drawing.origin === null || !model.dragged
    ? Option.none()
    : Option.some({
        x: (model.drawing.pointer.x - model.drawing.origin.x - model.view.x) / model.view.zoom,
        y: (model.drawing.pointer.y - model.drawing.origin.y - model.view.y) / model.view.zoom,
      });

/** The input port the pointer that drags a wire is over, if it is over one the wire can enter: an input port of another box than the one the wire leaves. Of boxes that overlap, the one placed last, which is drawn over the others, is taken. */
export const aimedOf = (model: EditorModel): Option.Option<Port> =>
  Option.flatMap(pointerOf(model), (pointer) =>
    Array.findLast(
      model.design.boxes.flatMap((box) =>
        box.id === model.drawing?.from.box
          ? []
          : Option.match(Palette.find(box.primitive), {
              onNone: () => [],
              onSome: (primitive) =>
                primitive.inputs.map((port, index) => ({ box, port: port.name, index })),
            }),
      ),
      ({ box, index }) => Geometry.isOverInput(pointer, box.position, index),
    ).pipe(Option.map(({ box, port }) => ({ box: box.id, port }))),
  );

/** The rectangle of the canvas a box or a wire of a design takes, if the design has it: a box from its corner, as wide as a box and as high as its header and the rows of the side with more ports; a wire between the ports it joins. A box whose primitive the palette does not offer has its header alone, and a wire into or out of it ends at the first row, as the view draws them. */
export const boundsOf = (
  design: Design,
  entity: Entity,
): Option.Option<{ x: number; y: number; width: number; height: number }> =>
  entity._tag === 'Box'
    ? Option.map(
        Array.findFirst(design.boxes, (box) => box.id === entity.id),
        (box) => ({
          x: box.position.x,
          y: box.position.y,
          width: Geometry.boxWidth,
          height:
            Geometry.headerHeight +
            Geometry.portHeight *
              Option.match(Palette.find(box.primitive), {
                onNone: () => 0,
                onSome: (primitive) => Math.max(primitive.inputs.length, primitive.outputs.length),
              }),
        }),
      )
    : Option.flatMap(
        Array.findFirst(
          design.wires,
          (wire) => wire.to.box === entity.to.box && wire.to.port === entity.to.port,
        ),
        (wire) =>
          Option.map(
            Option.all([
              Array.findFirst(design.boxes, (box) => box.id === wire.from.box),
              Array.findFirst(design.boxes, (box) => box.id === wire.to.box),
            ]),
            ([from, to]) => {
              const start = Geometry.outputAnchor(
                from.position,
                Option.match(Palette.find(from.primitive), {
                  onNone: () => 0,
                  onSome: (primitive) =>
                    Math.max(
                      primitive.outputs.findIndex((port) => port.name === wire.from.port),
                      0,
                    ),
                }),
              );
              const end = Geometry.inputAnchor(
                to.position,
                Option.match(Palette.find(to.primitive), {
                  onNone: () => 0,
                  onSome: (primitive) =>
                    Math.max(
                      primitive.inputs.findIndex((port) => port.name === wire.to.port),
                      0,
                    ),
                }),
              );
              return {
                x: Math.min(start.x, end.x),
                y: Math.min(start.y, end.y),
                width: Math.abs(end.x - start.x),
                height: Math.abs(end.y - start.y),
              };
            },
          ),
      );

/** A schema of the arrow keys, by the names the browser gives them, which move a box on the canvas or pan the view. */
export const Arrow = Schema.Literals(['ArrowUp', 'ArrowDown', 'ArrowLeft', 'ArrowRight']);

/** A schema of the ways the view is zoomed by a button or a key: in to the next larger level, out to the next smaller, or back to the size of the canvas itself. */
export const ZoomDirection = Schema.Literals(['in', 'out', 'reset']);

/** A schema of what happens in the editor, each a fact named for its cause. */
export const EditorMessage = UiSchema.TaggedEnum({
  /** A primitive of the palette was clicked, by its name, by a pointer or, as by Enter, by none. */
  ClickedPrimitive: { primitive: Schema.String, pointer: Schema.Boolean },
  /** A primitive of the palette was pressed by a pointer, by its name, at a place in the viewport. */
  PressedPrimitive: { primitive: Schema.String, x: Schema.Finite, y: Schema.Finite },
  /** The canvas panel was measured after a primitive was pressed: its rectangle in the viewport, or nothing when it is not drawn. */
  CompletedMeasurePlacing: { panel: Schema.NullOr(Rectangle) },
  /** The pointer that pressed a primitive moved, to a place in the viewport. */
  MovedPrimitive: { x: Schema.Finite, y: Schema.Finite },
  /** The pointer that pressed a primitive was lifted, at a place in the viewport. */
  ReleasedPrimitive: { x: Schema.Finite, y: Schema.Finite },
  /** The press on a primitive was taken over by the browser, as by a scroll of the palette. */
  CancelledPrimitive: {},
  /** The search of the palette was written. */
  UpdatedSearch: { search: Schema.String },
  /** A key that goes to the search was pressed: `/` anywhere in the document but in a field, or Command-K or Control-K anywhere. */
  PressedSearchKey: {},
  /** Enter was pressed in the search. */
  SubmittedSearch: {},
  /** Arrow down was pressed in the search. */
  PressedSearchDown: {},
  /** Escape was pressed in the search. */
  PressedSearchEscape: {},
  /** The button that clears the search was clicked. */
  ClickedClearSearch: {},
  /** A group of the palette was opened or closed. */
  ToggledGroup: { group: Group, open: Schema.Boolean },
  /** The pin of a primitive of the palette was clicked, by the name of the primitive. */
  ClickedPin: { primitive: Schema.String },
  /** Focus came to an item of the palette, by its key. */
  FocusedPaletteItem: { key: Schema.String },
  /** A key was pressed on an item of the palette, by its name, which moves between the items, opens and closes the groups, jumps to a title by its first letter, or pins the primitive of a row. */
  PressedPaletteKey: { key: Schema.String },
  /** The edge of the palette was pressed by a pointer, at a place in the viewport. */
  PressedPaletteEdge: { x: Schema.Finite },
  /** The pointer that pressed the edge of the palette moved, to a place in the viewport. */
  MovedPaletteEdge: { x: Schema.Finite },
  /** The pointer that pressed the edge of the palette was lifted, or the browser took it over. */
  ReleasedPaletteEdge: {},
  /** An arrow key was pressed on the edge of the palette, by its name, which widens or narrows the palette by a step of the grid. */
  PressedPaletteEdgeArrow: { key: Arrow },
  /** The palette was folded to its rail or unfolded, by its button or its key. */
  ToggledRail: {},
  /** The browser gave the size of the canvas panel, as it was first drawn or as it changed. */
  ResizedCanvas: { width: Schema.Finite, height: Schema.Finite },
  /** The key of undo was pressed. */
  PressedUndo: {},
  /** The key of redo was pressed. */
  PressedRedo: {},
  /** The browser gave the session it keeps, as the editor starts: the design, how the canvas is shown, the closed groups of the palette, the pinned primitives, and the width and the fold of the palette. */
  RestoredSession: {
    design: Design,
    view: View,
    collapsed: Schema.Array(Group),
    pinned: Schema.Array(Schema.String),
    paletteWidth: Schema.Finite,
    rail: Schema.Boolean,
  },
  /** A box was clicked anywhere but on a port. */
  ClickedBox: { id: Schema.String },
  /** Focus came to a box or to something in it, as by the Tab key. */
  FocusedBox: { id: Schema.String },
  /** An arrow key was pressed on a box, by the name of the key. */
  PressedBoxArrow: { id: Schema.String, key: Arrow },
  /** Delete or Backspace was pressed on a box. */
  PressedBoxDelete: { id: Schema.String },
  /** The header of a box was pressed by a pointer, at a place in the viewport. */
  PressedHeader: { id: Schema.String, x: Schema.Finite, y: Schema.Finite },
  /** The pointer that pressed a header moved, to a place in the viewport. */
  MovedPointer: { x: Schema.Finite, y: Schema.Finite },
  /** The pointer that pressed a header was lifted. */
  ReleasedPointer: {},
  /** The press on a header was taken over by the browser, as by a scroll. */
  CancelledPointer: {},
  /** An output port was clicked, by a pointer or, as by Enter, by none. */
  ClickedOutput: { box: Schema.String, port: Schema.String, pointer: Schema.Boolean },
  /** An output port was pressed by a pointer, at a place in the viewport. */
  PressedOutput: { box: Schema.String, port: Schema.String, x: Schema.Finite, y: Schema.Finite },
  /** The canvas was measured after an output port was pressed: where its top left corner lies in the viewport, or nothing when it is not drawn. */
  CompletedMeasureCanvas: { origin: Schema.NullOr(Position) },
  /** The pointer that pressed an output port moved, to a place in the viewport. */
  MovedWire: { x: Schema.Finite, y: Schema.Finite },
  /** The pointer that pressed an output port was lifted, at a place in the viewport. */
  ReleasedWire: { x: Schema.Finite, y: Schema.Finite },
  /** The press on an output port was taken over by the browser, as by a scroll. */
  CancelledWire: {},
  /** An input port was clicked. */
  ClickedInput: { box: Schema.String, port: Schema.String },
  /** The canvas was clicked where no box lies. */
  ClickedCanvas: {},
  /** The canvas was pressed where no box lies, by a pointer of an id, at a place in the viewport. */
  PressedCanvas: { pointer: Schema.Finite, x: Schema.Finite, y: Schema.Finite },
  /** A pointer pressing the canvas moved, to a place in the viewport. */
  MovedCanvas: { pointer: Schema.Finite, x: Schema.Finite, y: Schema.Finite },
  /** A pointer pressing the canvas was lifted. */
  ReleasedCanvas: { pointer: Schema.Finite },
  /** A press on the canvas was taken over by the browser. */
  CancelledCanvas: { pointer: Schema.Finite },
  /** An arrow key was pressed on the canvas, by the name of the key. */
  PressedCanvasArrow: { key: Arrow },
  /** The canvas panel was measured as a second pointer pressed it: where its top left corner lies in the viewport, or nothing when it is not drawn. */
  CompletedMeasurePinch: { origin: Schema.NullOr(Position) },
  /** A zoom button was clicked, by the way it zooms. */
  ClickedZoom: { direction: ZoomDirection },
  /** A zoom key was pressed anywhere in the document but in a field, by the way it zooms. */
  PressedZoom: { direction: ZoomDirection },
  /** The canvas panel was measured to zoom the view about its centre: the zoom to go to, and the centre of the panel in the panel, or nothing when it is not drawn. */
  CompletedMeasureZoom: { zoom: Schema.Finite, centre: Schema.NullOr(Position) },
  /** A wire was clicked on the canvas, the wire named by the input port it enters. */
  ClickedWire: { to: Port },
  /** A box or a wire was clicked in the lists of the inspector. */
  ClickedEntity: { entity: Entity },
  /** The canvas panel was measured to bring the selected box or wire into view: its size, or nothing when it is not drawn. */
  CompletedMeasureReveal: {
    size: Schema.NullOr(Schema.Struct({ width: Schema.Finite, height: Schema.Finite })),
  },
  /** Escape was pressed anywhere in the document. */
  PressedEscape: {},
  /** Delete or Backspace was pressed anywhere in the document but in a field or on a box, which handles it itself. */
  PressedDelete: {},
  /** A parameter of the selected box was written in the inspector. */
  UpdatedParameter: { name: Schema.String, value: Schema.String },
  /** The delete button of the selected box was clicked in the inspector. */
  ClickedDelete: {},
  /** The remove button of the selected wire was clicked in the inspector, the wire named by the input port it enters. */
  ClickedRemoveWire: { box: Schema.String, port: Schema.String },
  /** The copy button of the design file was clicked. */
  ClickedCopy: {},
  /** The clipboard took the text of the design file. */
  SucceededCopyDesign: { json: Schema.String },
  /** The clipboard refused the text of the design file, as a browser does outside a secure page or without permission. */
  FailedCopyDesign: { json: Schema.String },
  /** The open button of the design file was clicked. */
  ClickedOpen: {},
  /** The file picker settled, with the files chosen, none when it was dismissed or the browser did not open it. */
  PickedDesignFile: { files: Schema.Array(Schema.instanceOf(File)) },
  /** A design file was read and held a design the editor could have made, by the name of the file. */
  OpenedDesign: { name: Schema.String, design: Design },
  /** A design file was refused, by its name, for a reason. */
  RefusedDesign: { name: Schema.String, reason: Schema.String },
  /** The check button was clicked. */
  ClickedCheck: {},
  /** The run button was clicked. */
  ClickedRun: {},
  /** The translator checked the design being checked and wrote its diagnostics, with the first elements of every stream of its program where the design was run. */
  SucceededCheckDesign: {
    diagnostics: Diagnostics.Diagnostics,
    outputs: Schema.NullOr(Diagnostics.Outputs),
  },
  /** The check of the design being checked brought back no diagnostics, as the request failed or its answer was no diagnostics, for a reason. */
  FailedCheckDesign: { reason: Schema.String },
});

/** What happens in the editor. */
export type EditorMessage = typeof EditorMessage.Type;

/**
 * The editor of Falkara Workspace: a palette of the primitives of the theory, a canvas where boxes of them are placed and wired, and an inspector of every box and every wire and of the one selected. Its update and its view are written against this definition, in files of their own.
 */
export const EditorDef = Html.component({
  name: 'Editor',
  model: EditorModel,
  message: EditorMessage,
});

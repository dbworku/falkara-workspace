import { Array, HashMap, Option, Result, Schema } from 'effect';
import { UiSchema } from 'effect/ui';
import { Html } from 'effect/ui/html';

import * as Capabilities from '#src/Capabilities';
import {
  Box,
  Design,
  Package,
  Port,
  Position,
  Wire,
  add,
  connect,
  isSameElaboration,
  ownerOf,
} from '#src/Design';
import * as Diagnostics from '#src/Diagnostics';
import * as Geometry from '#src/Geometry';
import * as Palette from '#src/Palette';
import { Provider, Repository } from '#src/Repositories';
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

/** A schema of the last check of the design by Lean, which a run of the design makes too: running, done with the diagnostics the checker wrote and the outputs of a run, or failed before the checker answered; each with the design it checks, which tells whether the design changed since. */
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
    /** What the checker wrote of the design. */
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

/** A schema of where a design file was opened from: the provider and the full name of the repository, as `falkara/workspace`. */
export const Origin = Schema.Struct({
  provider: Provider,
  repository: Schema.String,
});

/** Where a design file was opened from. */
export type Origin = typeof Origin.Type;

/** A schema of the design file the design was last opened from or saved to: its name, the design it holds, which tells whether the design changed since and has changes the file does not keep, and the repository it was opened from, where it was. */
export const DesignFile = Schema.Struct({
  /** The name of the file, as `Twice.design.json`. */
  name: Schema.String,
  /** The design the file holds. */
  design: Design,
  /** The repository the file was opened from, where it was; none for a file opened from the disk, an example or one saved. */
  origin: Schema.optionalKey(Origin),
});

/** A schema of the repositories of a provider as the picker loads them: being loaded, loaded, or failed with what failed. */
export const RepositoriesLoad = Schema.Union([
  Schema.TaggedStruct('Loading', {}),
  Schema.TaggedStruct('Loaded', { repositories: Schema.Array(Repository) }),
  Schema.TaggedStruct('Failed', { reason: Schema.String }),
]);

/** A schema of the design files of a branch of a repository as the picker loads them: being loaded, loaded, or failed with what failed. */
export const FilesLoad = Schema.Union([
  Schema.TaggedStruct('Loading', {}),
  Schema.TaggedStruct('Loaded', { paths: Schema.Array(Schema.String) }),
  Schema.TaggedStruct('Failed', { reason: Schema.String }),
]);

/** A schema of the picker of a design from a repository of a provider: the search that filters its rows, the row the keyboard is on, and what it shows, the repositories, or the design files of a branch of one, with the branches it has and the repositories to go back to. */
export const Picker = Schema.Struct({
  provider: Provider,
  query: Schema.String,
  active: Schema.Finite,
  view: Schema.Union([
    Schema.TaggedStruct('Repositories', { load: RepositoriesLoad }),
    Schema.TaggedStruct('Files', {
      repository: Repository,
      repositories: Schema.Array(Repository),
      branch: Schema.String,
      branches: Schema.Array(Schema.String),
      load: FilesLoad,
    }),
  ]),
});

/** The picker of a design from a repository. */
export type Picker = typeof Picker.Type;

/** A schema of a connection to a provider: the provider and the name of the account. */
export const Connection = Schema.Struct({ provider: Provider, account: Schema.String });

/** A connection to a provider. */
export type Connection = typeof Connection.Type;

/** The design file the design was last opened from or saved to. */
export type DesignFile = typeof DesignFile.Type;

/** A schema of the items of the menu of the design file: a new design, open a file, save the design to its file, copy its text, view its text, and the sheet of every key of the editor. */
export const FileItem = Schema.Literals([
  'new',
  'open',
  'save',
  'package',
  'copy',
  'json',
  'shortcuts',
]);

/** An item of the menu of the design file. */
export type FileItem = typeof FileItem.Type;

/** A schema of a notification over the canvas: its number, which names it among the others, whether it tells of a success, which goes by itself, or of an error, which stays until the person dismisses it, what it says, what its one action does, if it has one, whether the pointer rests on it, which holds it, and how long it has left to stay, which a hold keeps. */
export const Toast = Schema.Struct({
  /** The number of the notification, one more than that of the one before. */
  id: Schema.Int,
  /** Whether it tells of a success or of an error. */
  kind: Schema.Literals(['success', 'error']),
  /** What it says. */
  text: Schema.String,
  /** What its action does, if it has one: step to the first problem Lean found, or undo the change it tells of. */
  action: Schema.NullOr(Schema.Literals(['problems', 'undo'])),
  /** Whether the pointer rests on it, which holds it where it would go by itself. */
  paused: Schema.Boolean,
  /** How many milliseconds it has left to stay, counted from when it was last shown or let go. */
  remaining: Schema.Finite,
  /** The time of the clock, in milliseconds, at which it was last shown or let go, once the clock has told it, which a hold counts its stay from. */
  shownAt: Schema.NullOr(Schema.Finite),
});

/** A notification over the canvas. */
export type Toast = typeof Toast.Type;

/** A schema of a line a dragged box is drawn to, as `Geometry.Guide` describes it. */
export const Guide = Schema.Struct({
  axis: Schema.Literals(['x', 'y']),
  at: Schema.Finite,
  from: Schema.Finite,
  to: Schema.Finite,
});

/** A schema of a choice of the zoom menu: the view fitted to every box, or to the selected ones, or a level. */
export const ZoomChoice = Schema.Union([Schema.Literals(['fit', 'selection']), Schema.Finite]);

/** A choice of the zoom menu. */
export type ZoomChoice = typeof ZoomChoice.Type;

/** A schema of the items of the context menu: of a box, its renaming, the expansion of a derived box into the boxes of its diagram, its duplicate, the removal of its wires and its deletion; of a wire, its deletion; and of the canvas, a primitive added where the menu was opened, the boxes copied last pasted there, and the view fitted to every box. */
export const MenuItem = Schema.Literals([
  'rename',
  'expand',
  'duplicate',
  'disconnect',
  'delete',
  'add',
  'paste',
  'fit',
]);

/** An item of the context menu. */
export type MenuItem = typeof MenuItem.Type;

/** A schema of what the editor holds: the design, and what the person is doing to it, which no design file keeps. */
export const EditorModel = Schema.Struct({
  /** The design on the canvas. */
  design: Design,
  /** How many boxes were ever placed, which numbers the next one so that no id is given twice, even after a box is deleted. */
  placed: Schema.Int,
  /** The box or the wire the inspector shows and the canvas highlights, if one is selected. */
  selected: Schema.NullOr(Entity),
  /** The boxes selected with the selected box, by their ids, as by Shift and a click or by a marquee, which move, are copied and are deleted with it; none while one box or a wire or nothing is selected. */
  also: Schema.Array(Schema.String),
  /** The output port a wire is being drawn from, until an input port is chosen or the drawing is given up. */
  connecting: Schema.NullOr(Port),
  /** The boxes being dragged by the header of one of them: the box pressed, where the pointer pressed it and where every selected box lay then, so that every move places the boxes by how far the pointer went, and a cancelled drag puts them back. */
  dragging: Schema.NullOr(
    Schema.Struct({
      /** The id of the box whose header was pressed. */
      box: Schema.String,
      /** Where the pointer pressed the header, in the viewport. */
      pointer: Position,
      /** Where every box dragged lay when the header was pressed, on the canvas, by its id. */
      origins: Schema.Record(Schema.String, Position),
    }),
  ),
  /** The lines the box being dragged is drawn to, along the edges and the middles of the boxes beside it. */
  guides: Schema.Array(Guide),
  /** The marquee a pointer drags over the canvas where no box lies, which selects every box it touches: where the pointer pressed and where it is, in the viewport, and whether Shift was held, which adds the boxes to those selected. */
  marquee: Schema.NullOr(
    Schema.Struct({
      /** The id of the pointer. */
      pointer: Schema.Finite,
      /** Where the pointer pressed, in the viewport. */
      press: Position,
      /** Where the pointer is, in the viewport. */
      at: Position,
      /** Whether the boxes it touches are added to those selected. */
      additive: Schema.Boolean,
    }),
  ),
  /** Where the pointer is over the canvas, on the canvas, which a paste places boxes at; nothing while it is elsewhere. */
  cursor: Schema.NullOr(Position),
  /** Whether Space is held while the pointer is over the canvas, which makes a press anywhere on it pan the view. */
  spaceHeld: Schema.Boolean,
  /** The wire the pointer is over, named by the input port it enters, whose ends the canvas highlights. */
  hoveredWire: Schema.NullOr(Port),
  /** The quick search of the primitives opened on the canvas: where on the canvas a box of the primitive chosen is placed, the text it is searched by, the option the keyboard is on, and the output port a wire released there leaves, if one was, which shows only the primitives that take it and wires the box placed. */
  quickAdd: Schema.NullOr(
    Schema.Struct({
      /** Where on the canvas the box is placed. */
      at: Position,
      /** The text the primitives are searched by. */
      query: Schema.String,
      /** The index of the option the keyboard is on. */
      active: Schema.Int,
      /** The output port a wire released on the canvas leaves, if one was. */
      from: Schema.NullOr(Port),
    }),
  ),
  /** The context menu opened on the canvas: where on the canvas it was opened, and the box or the wire it was opened on, or nothing for the canvas itself. */
  menu: Schema.NullOr(Schema.Struct({ at: Position, target: Schema.NullOr(Entity) })),
  /** Whether the menu of the zoom levels is open. */
  zoomMenu: Schema.Boolean,
  /** The box whose name is being written on the canvas, and the name as it is written. */
  renaming: Schema.NullOr(Schema.Struct({ box: Schema.String, text: Schema.String })),
  /** The boxes copied last, with the wires between them, which a paste places again. */
  clipboard: Schema.NullOr(Schema.Struct({ boxes: Schema.Array(Box), wires: Schema.Array(Wire) })),
  /** The notifications over the canvas, the newest last. */
  toasts: Schema.Array(Toast),
  /** How many notifications were ever shown, which numbers the next one. */
  toastCount: Schema.Int,
  /** The index of the problem of the last check the person stepped to last, if they stepped to one. */
  problem: Schema.NullOr(Schema.Int),
  /** Whether the view last changed by a step the person asked for, as a fit or a step to a problem, which the canvas glides to rather than jumps; a pan or a zoom by the pointer follows it at once. */
  gliding: Schema.Boolean,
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
  /** The mode of the editor, the domain a diagram is built in, whose boxes alone the palette offers, `Palette.isOfMode`. */
  mode: Palette.Mode,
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
  /** The rectangle of the canvas panel in the viewport as the browser last gave it, which places a box chosen in the palette in the middle of the view, fits the view to the boxes, and places a pointer on the canvas; unknown until the browser gives it. */
  panel: Schema.NullOr(Rectangle),
  /** The size of the window as the browser last gave it, which the start screen is laid out in; unknown until the browser gives it. */
  viewport: Schema.NullOr(Schema.Struct({ width: Schema.Finite, height: Schema.Finite })),
  /** Whether the session the browser keeps has been read, or found to be none, so that the root of the document says from then on whether the start screen shows. */
  restored: Schema.Boolean,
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
  /** The design file the design was last opened from or saved to, which the header of the inspector names; none for a design never opened or saved, which is untitled. */
  file: Schema.NullOr(DesignFile),
  /** Whether the menu of the design file is open. */
  fileMenu: Schema.Boolean,
  /** Whether the checker is giving the program of the design, which Export program waits for. */
  exporting: Schema.Boolean,
  /** The dialog open over the editor, if one is: the text of the design file, the sheet of every key of the editor, or the package of the design. */
  dialog: Schema.NullOr(Schema.Literals(['json', 'shortcuts', 'package'])),
  /** The package of the design as the person writes it in its dialog, which the design takes as the dialog is saved; none while the dialog is closed. */
  packageDraft: Schema.NullOr(Package),
  /** The boxes of the outline whose wires the person unfolded, by their ids. */
  expanded: Schema.Array(Schema.String),
  /** The row of the outline, by its key, that takes the keyboard's focus as the outline is tabbed into, as the outline is one stop of the order of focus; the first row where none is, or where it is no longer shown. */
  outlineActive: Schema.NullOr(Schema.String),
  /** The text the outline is filtered by, which shows only the boxes whose name holds it; the whole outline while it is empty. */
  outlineFilter: Schema.String,
  /** The box or the wire the pointer rests on in the outline, which the canvas highlights as it highlights what the pointer rests on there. */
  highlighted: Schema.NullOr(Entity),
  /** The field of the inspector being written, by its key, and the text as it stands, which the design takes as Enter is pressed or focus leaves the field, and which Escape gives up. */
  draft: Schema.NullOr(Schema.Struct({ key: Schema.String, value: Schema.String })),
  /** The width of the inspector in CSS pixels, which the person sets by dragging its edge, between `Geometry.inspectorWidths`. */
  inspectorWidth: Schema.Finite,
  /** Whether the inspector is folded to its rail. */
  inspectorFolded: Schema.Boolean,
  /** The height of the inspector as the browser lays it out, as tall as its content up to the bottom of the window, which the row of the clusters reaches under where it ends above them; unknown until it is measured. */
  inspectorHeight: Schema.NullOr(Schema.Finite),
  /** The panels a window too narrow for the free canvas folded, rather than the person, which unfold again as the window gives room, until the person folds or unfolds them. */
  windowFolded: Schema.Struct({ palette: Schema.Boolean, inspector: Schema.Boolean }),
  /** Whether the person has left the start screen, by Start your own, Escape, a design opened or any change of the design, so that an empty design is a blank canvas to draw on; New design brings the start screen back. */
  started: Schema.Boolean,
  /** The providers of repositories the editor offers, as `Repositories` says as the editor starts, none until then. */
  sources: Schema.Array(Provider),
  /** The providers the person is connected to, with the name of each account, which outlast a reload. */
  connections: Schema.Array(Connection),
  /** The provider whose sign-in is open, while it is. */
  signingIn: Schema.NullOr(Provider),
  /** The provider whose menu is open, by the chevron of its source, while it is. */
  sourceMenu: Schema.NullOr(Provider),
  /** The picker of a design from a repository, while it is open. */
  picker: Schema.NullOr(Picker),
  /** The repositories designs were opened from, by provider and full name, the latest first, which the picker lists first and which outlast a reload. */
  recent: Schema.Array(Origin),
  /** The drag of the edge of the inspector: where the pointer pressed it, in the viewport, and the width of the inspector then. */
  resizingInspector: Schema.NullOr(Schema.Struct({ pointer: Schema.Finite, from: Schema.Finite })),
  /** The last wire refused as its types do not unify with those of the design, or as it closes a loop through no delay, which the canvas announces and the inspector shows until a wire is drawn or started anew. */
  refused: Schema.NullOr(Typing.Refusal),
  /** The last check of the design by Lean, if the design was ever checked. */
  check: Schema.NullOr(Check),
  /** What the checker beside the editor offers, as it answered `/design/capabilities` once the editor started, where it holds the image the palette was written from; none while it has not answered, where no checker answers, as on a site deployed without one, and where it holds another image, which a notification says. */
  capabilities: Schema.NullOr(Capabilities.Offer),
  /** The count of the stars of the repository of Falkara Workspace on GitHub that the link beside the wordmark shows, as `Stars` last gave it, none while none is known, as the link then shows the word Star; the count it showed before, while the change rolls; and how the count came in: at once, fading in as the first count of a visit, or rolling in from the one before. */
  stars: Schema.Struct({
    count: Schema.NullOr(Schema.Int),
    before: Schema.NullOr(Schema.Int),
    motion: Schema.Literals(['none', 'fade', 'roll']),
  }),
});

/** What the editor holds. */
export type EditorModel = typeof EditorModel.Type;

/** Whether the design has changes no file keeps: it differs from the design of its file, or, never opened or saved, it holds a box. */
export const isDirty = (model: EditorModel): boolean =>
  model.file === null
    ? model.design.boxes.length > 0
    : !Schema.toEquivalence(Design)(model.file.design, model.design);

/** The name a box goes by where a person reads it, on the canvas and in the inspector alike: the name the person gave it, else the title of its primitive and the number the editor gave it, as `Series 1`. A box of a design file whose id is no number of the editor's goes by its id after the title, and a box whose primitive the palette does not offer by the name of the primitive. */
export const boxName = (box: Box): string =>
  box.name ??
  `${Option.match(Palette.find(box.primitive), {
    onNone: () => box.primitive,
    onSome: (primitive) => primitive.title,
  })} ${box.id.startsWith('box-') ? box.id.slice('box-'.length) : box.id}`;

/** The rows of the outline, in the order they are shown and the keyboard moves between them: every box whose name holds the filter, in the order of the design, and under each box the person unfolded its wires, those it sends first and those it takes after; each with the key that names it among the rows and what it selects. */
export const outlineRowsOf = (
  model: EditorModel,
): ReadonlyArray<{ readonly key: string; readonly entity: Entity; readonly box: Box }> =>
  model.design.boxes
    .filter((box) => boxName(box).toLowerCase().includes(model.outlineFilter.trim().toLowerCase()))
    .flatMap((box) => [
      { key: `box:${box.id}`, entity: { _tag: 'Box', id: box.id } as const, box },
      ...(model.expanded.includes(box.id)
        ? [
            ...model.design.wires.filter((wire) => wire.from.box === box.id),
            ...model.design.wires.filter((wire) => wire.to.box === box.id),
          ].map((wire) => ({
            key: `wire:${box.id}:${wire.to.box}:${wire.to.port}`,
            entity: { _tag: 'Wire', to: wire.to } as const,
            box,
          }))
        : []),
    ]);

/** The row of the outline that takes the keyboard's focus: the active one where it is shown, else the first. */
export const outlineActiveOf = (model: EditorModel): string | null => {
  const rows = outlineRowsOf(model);
  return rows.some(({ key }) => key === model.outlineActive)
    ? model.outlineActive
    : (rows[0]?.key ?? null);
};

/** Why the text of a field of the inspector is no value the design can take, if it is none: a coordinate of a box is a number of CSS pixels, the numerator of a rational number an integer, and its denominator a positive integer. */
export const invalidOf = (key: string, value: string): Option.Option<string> =>
  (key.startsWith('x:') || key.startsWith('y:')) && !/^\s*-?\d+(\.\d+)?\s*$/.test(value)
    ? Option.some('Write a number of pixels, such as 32.')
    : key.startsWith('value:') && key.endsWith('numerator') && !/^\s*-?\d+\s*$/.test(value)
      ? Option.some('Write an integer, such as -3.')
      : key.startsWith('value:') && key.endsWith('denominator') && !/^\s*0*[1-9]\d*\s*$/.test(value)
        ? Option.some('Write a positive integer, such as 2.')
        : Option.none();

/** Whether the checker beside the editor elaborates the texts of Lean, as the program `design` does in development, so that the palette offers every primitive and a parameter may be written in Lean. */
export const isExpert = (model: EditorModel): boolean => model.capabilities?.expert === true;

/** Whether the editor offers Run: where the checker says it runs designs, the development server by the program of the design that the program `design` writes, and the checker of production by the run it gives of a diagram of signals, whose term the editor runs by Falkara Simulation and checks against the first values that the kernel of Lean computed. */
export const isRunOffered = (model: EditorModel): boolean => model.capabilities?.run === true;

/** Whether the editor offers Export program: where the checker says it gives the program of a design and the test of the program, the development server by the program `design`, and the checker of production by the kernel of Lean, for a diagram of signals. */
export const isProgramOffered = (model: EditorModel): boolean =>
  model.capabilities?.program === true;

/** Whether the canvas shows the start screen: the person has not left it, the design holds no box, and none is being placed from the palette. */
export const isStarting = (model: EditorModel): boolean =>
  !model.started && model.design.boxes.length === 0 && model.placing === null;

/** Whether the canvas is blank: an empty design the person chose to draw on, with no box being placed from the palette. */
export const isBlank = (model: EditorModel): boolean =>
  model.started && model.design.boxes.length === 0 && model.placing === null;

/** The type a parameter of a box of a design takes, as the wires of the design solve it by whether the checker elaborates the texts of Lean, in the type parameters of the box, if the design has the box and the palette its primitive and the parameter; as its primitive states it where the types of the design do not unify. */
export const parameterTypeOf = (
  design: Design,
  expert: boolean,
  id: string,
  parameter: string,
): Option.Option<Palette.Type> =>
  Option.flatMap(
    Array.findFirst(design.boxes, (box) => box.id === id),
    (box) =>
      Option.flatMap(Palette.ofBox(expert, design.boxes, box.primitive), (primitive) =>
        Option.map(
          Array.findFirst(primitive.parameters, (candidate) => candidate.name === parameter),
          (found) =>
            Typing.apply(
              Result.getOrElse(Typing.solve(design, expert), () =>
                HashMap.empty<string, Palette.Type>(),
              ),
              Typing.rename(box.id, primitive, found.type),
            ),
        ),
      ),
  );

/** Whether the design changed since its last check in a way Lean reads: a box or a wire added or removed, or a parameter written anew; moving a box changes nothing Lean reads. */
export const isStale = (model: EditorModel): boolean =>
  model.check !== null && !isSameElaboration(model.check.design, model.design);

/** Whether the signals of the design flow along its wires, which the canvas shows by dashes that move from every output to the input it enters: while the design runs, and while what its run gave stands, until the design changes in a way Lean reads. */
export const isFlowing = (model: EditorModel): boolean =>
  model.check?._tag === 'Checking'
    ? model.check.run
    : model.check?._tag === 'Checked' && model.check.outputs !== null && !isStale(model);

/** The diagnostics of the design as it stands: those of the last check, if it is done and the design has not changed since in a way Lean reads, every refusal of a box of the diagram of a derived box said of the derived box, without the port, which the derived box need not have, as the checker refuses the design unfolded. */
export const diagnosticsOf = (model: EditorModel): Option.Option<Diagnostics.Diagnostics> =>
  model.check?._tag === 'Checked' && !isStale(model)
    ? Option.some({
        ...model.check.diagnostics,
        refusals: model.check.diagnostics.refusals.map((refusal) => {
          const owner = refusal.box === undefined ? undefined : ownerOf(model.design, refusal.box);
          if (owner === undefined || owner === refusal.box) return refusal;
          const { port: _port, ...rest } = refusal;
          return { ...rest, box: owner };
        }),
      })
    : Option.none();

/** The primitives the palette offers in the mode of the editor, of those it offers by what the checker does, `Palette.offered`. */
export const offeredOf = (model: EditorModel): ReadonlyArray<Palette.Primitive> =>
  Palette.offered(isExpert(model)).filter((primitive) => Palette.isOfMode(model.mode, primitive));

/** The groups of the palette, in the order it shows them, each with its title and the primitives of it that the search shows, of those the palette offers in the mode of the editor, `offeredOf`: first the primitives the person pinned, in the order they were pinned, then every category with its primitives in the order of the theory. */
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
      primitives: model.pinned
        .flatMap((name) => Option.toArray(Palette.find(name)))
        .filter((primitive) => offeredOf(model).includes(primitive)),
    },
    ...Palette.categories.map(({ category, title }) => ({
      group: category,
      title,
      primitives: offeredOf(model).filter(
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

/** Whether a wire from an output port can enter an input port of the design: the input lies on another box than the output, as no composition of the theory wires a box to itself, and the types of the design with the wire unify, by whether the checker elaborates the texts of Lean. */
export const takes = (design: Design, expert: boolean, from: Port, to: Port): boolean =>
  from.box !== to.box && Result.isSuccess(Typing.solve(connect({ from, to })(design), expert));

/** Every input port of the design with where a wire enters it on the canvas, of the boxes whose primitive the palette offers, as the design places them by whether the checker elaborates the texts of Lean. */
const inputsOf = (design: Design, expert: boolean) =>
  design.boxes.flatMap((box) =>
    Option.match(Palette.ofBox(expert, design.boxes, box.primitive), {
      onNone: () => [],
      onSome: (primitive) =>
        primitive.inputs.map((port, index) => ({
          to: { box: box.id, port: port.name },
          box,
          index,
          anchor: Geometry.inputAnchor(box.position, index),
        })),
    }),
  );

/** The input port the pointer that drags a wire is over, if it is over one. Of boxes that overlap, the one placed last, which is drawn over the others, is taken. */
const overOf = (model: EditorModel): Option.Option<Port> =>
  Option.flatMap(pointerOf(model), (pointer) =>
    Option.map(
      Array.findLast(inputsOf(model.design, isExpert(model)), ({ box, index }) =>
        Geometry.isOverInput(pointer, box.position, index),
      ),
      ({ to }) => to,
    ),
  );

/** The input port a dragged wire is drawn to, if one takes it at the pointer: the one the pointer is over, where it takes the wire; or, where the pointer is over none, of the input ports that take the wire, the nearest whose end lies within the snap radius of the pointer, over the zoom, so that a wire never needs precise aiming, while a port the person points at is never passed over for another. */
export const aimedOf = (model: EditorModel): Option.Option<Port> =>
  Option.flatMap(
    Option.all([pointerOf(model), Option.fromNullishOr(model.drawing)]),
    ([pointer, drawing]) =>
      Option.match(overOf(model), {
        onSome: (to) =>
          takes(model.design, isExpert(model), drawing.from, to) ? Option.some(to) : Option.none(),
        onNone: () =>
          Option.map(
            Array.head(
              inputsOf(model.design, isExpert(model))
                .filter(({ to }) => takes(model.design, isExpert(model), drawing.from, to))
                .map((input) => ({
                  ...input,
                  distance: Math.hypot(pointer.x - input.anchor.x, pointer.y - input.anchor.y),
                }))
                .filter(({ distance }) => distance <= Geometry.snapRadius / model.view.zoom)
                .sort((a, b) => a.distance - b.distance),
            ),
            ({ to }) => to,
          ),
      }),
  );

/** The input port the pointer that drags a wire is over where it does not take the wire: one of the box the wire leaves, or one whose types do not unify with the wire, which a release there is refused by. */
export const rejectedOf = (model: EditorModel): Option.Option<Port> =>
  Option.isSome(aimedOf(model)) ? Option.none() : overOf(model);

/** The rectangle of the canvas a box takes: as wide as a box and as high as its header and the rows of the side with more ports, or its header alone where the palette does not offer its primitive. */
export const boundsOfBox = (box: Box): Geometry.Bounds => ({
  x: box.position.x,
  y: box.position.y,
  width: Geometry.boxWidth,
  height: Geometry.boxHeight(
    Option.match(Palette.find(box.primitive), {
      onNone: () => 0,
      onSome: (primitive) => Math.max(primitive.inputs.length, primitive.outputs.length),
    }),
  ),
});

/** The box of the design at a point of the canvas, if one lies there: of boxes that overlap, the one placed last, which is drawn over the others. */
export const boxAt = (design: Design, point: Position): Option.Option<Box> =>
  Array.findLast(design.boxes, (box) => {
    const bounds = boundsOfBox(box);
    return (
      point.x >= bounds.x &&
      point.x <= bounds.x + bounds.width &&
      point.y >= bounds.y &&
      point.y <= bounds.y + bounds.height
    );
  });

/** The ids of every selected box, the one the inspector shows first, of the boxes the design has. */
export const selectedBoxesOf = (model: EditorModel): ReadonlyArray<string> =>
  [...(model.selected?._tag === 'Box' ? [model.selected.id] : []), ...model.also].filter((id) =>
    model.design.boxes.some((box) => box.id === id),
  );

/** Where a point of the viewport lies on the canvas, through the place of the canvas panel in the viewport, its corner taken for the corner of the viewport until the browser gives it, and the view. */
export const toCanvas = (model: EditorModel, point: Position): Position => ({
  x: (point.x - (model.panel?.x ?? 0) - model.view.x) / model.view.zoom,
  y: (point.y - (model.panel?.y ?? 0) - model.view.y) / model.view.zoom,
});

/** The rectangle of the canvas the marquee covers, if one is being dragged. */
export const marqueeOf = (model: EditorModel): Option.Option<Geometry.Bounds> =>
  Option.map(Option.fromNullishOr(model.marquee), (marquee) => {
    const press = toCanvas(model, marquee.press);
    const at = toCanvas(model, marquee.at);
    return {
      x: Math.min(press.x, at.x),
      y: Math.min(press.y, at.y),
      width: Math.abs(at.x - press.x),
      height: Math.abs(at.y - press.y),
    };
  });

/** The ids of the boxes the marquee touches, if one is being dragged. */
export const marqueedOf = (model: EditorModel): ReadonlyArray<string> =>
  Option.match(marqueeOf(model), {
    onNone: () => [],
    onSome: (area) =>
      model.design.boxes
        .filter((box) => {
          const bounds = boundsOfBox(box);
          return (
            bounds.x < area.x + area.width &&
            bounds.x + bounds.width > area.x &&
            bounds.y < area.y + area.height &&
            bounds.y + bounds.height > area.y
          );
        })
        .map((box) => box.id),
  });

/** What Lean refuses of the design as it stands, the problems of its last check; none while it was never checked or changed since. */
export const problemsOf = (model: EditorModel): ReadonlyArray<Diagnostics.Refusal> =>
  Option.match(diagnosticsOf(model), {
    onNone: () => [],
    onSome: (diagnostics) => diagnostics.refusals,
  });

/** The frame of the editor over its canvas as the model lays it out, `Geometry.frameOf`: the palette and the inspector at their widths or as rails, the inspector as high as the browser last laid it out. */
export const frameOf = (model: EditorModel): Geometry.Frame =>
  Geometry.frameOf(
    model.rail ? Geometry.railWidth : model.paletteWidth,
    {
      width: model.inspectorFolded ? Geometry.railWidth : model.inspectorWidth,
      height: model.inspectorHeight,
    },
    model.panel?.height ?? null,
  );

/** The room of the free canvas a fitted view shows boxes in, `Geometry.roomOf`, in a canvas panel of a size. */
export const roomOf = (
  model: EditorModel,
  panel: { readonly width: number; readonly height: number },
): Geometry.Bounds => Geometry.roomOf(frameOf(model), panel);

/** The middle of the free canvas, in CSS pixels of the canvas panel, where a box chosen in the palette is placed and the quick search opens, and which a step of the zoom keeps where it is. */
export const middleOf = (
  model: EditorModel,
  panel: { readonly width: number; readonly height: number },
): Position => {
  const room = roomOf(model, panel);
  return { x: room.x + room.width / 2, y: room.y + room.height / 2 };
};

/** The middle of the free canvas in the viewport, where the quick search opens with nothing to open it beside, or the corner of the viewport while the browser has not given the size of the panel. */
export const viewportMiddleOf = (model: EditorModel): Position =>
  model.panel === null
    ? { x: 0, y: 0 }
    : {
        x: model.panel.x + middleOf(model, model.panel).x,
        y: model.panel.y + middleOf(model, model.panel).y,
      };

/** The view that shows boxes of the design whole, as large as the free canvas allows but no larger than a largest zoom, if the browser gave the size of the panel and there are boxes to show. */
export const fitOf = (
  model: EditorModel,
  design: Design,
  ids: ReadonlyArray<string>,
  largest: number,
): Option.Option<View> =>
  Option.flatMap(Option.fromNullishOr(model.panel), (panel) =>
    Option.map(
      Option.fromNullishOr(
        Geometry.union(design.boxes.filter((box) => ids.includes(box.id)).map(boundsOfBox)),
      ),
      (bounds) => Geometry.fit(bounds, roomOf(model, panel), largest),
    ),
  );

/** The primitives the quick search offers, each with the input port of it a wire released on the canvas would enter: those of the mode of the editor whose title or category holds the search, as the palette shows them; and where a wire was released, only those with an input port that takes it, as a box of the primitive placed where the search was opened. */
export const quickOptionsOf = (
  model: EditorModel,
): ReadonlyArray<{ readonly primitive: Palette.Primitive; readonly port: string | null }> =>
  model.quickAdd === null
    ? []
    : offeredOf(model)
        .filter((primitive) => Palette.matches(primitive, model.quickAdd?.query ?? ''))
        .flatMap(
          (primitive): ReadonlyArray<{ primitive: Palette.Primitive; port: string | null }> => {
            const from = model.quickAdd?.from ?? null;
            if (from === null) return [{ primitive, port: null }];
            const id = `box-${model.placed + 1}`;
            const design = add({
              id,
              primitive: primitive.name,
              position: model.quickAdd?.at ?? { x: 0, y: 0 },
              parameters: Object.fromEntries(primitive.parameters.map(({ name }) => [name, ''])),
            })(model.design);
            return Option.match(Palette.ofBox(isExpert(model), design.boxes, primitive.name), {
              onNone: () => [],
              onSome: (placed) =>
                placed.inputs
                  .filter((port) =>
                    takes(design, isExpert(model), from, { box: id, port: port.name }),
                  )
                  .slice(0, 1)
                  .map((port) => ({ primitive, port: port.name })),
            });
          },
        );

/** The rectangle of the canvas a box or a wire of a design takes, if the design has it: a box from its corner, as wide as a box and as high as its header and the rows of the side with more ports; a wire between the ports it joins, as the design places them by whether the checker elaborates the texts of Lean. A box whose primitive the palette does not offer has its header alone, and a wire into or out of it ends at the first row, as the view draws them. */
export const boundsOf = (
  design: Design,
  expert: boolean,
  entity: Entity,
): Option.Option<{ x: number; y: number; width: number; height: number }> =>
  entity._tag === 'Box'
    ? Option.map(
        Array.findFirst(design.boxes, (box) => box.id === entity.id),
        boundsOfBox,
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
                Option.match(Palette.ofBox(expert, design.boxes, from.primitive), {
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
                Option.match(Palette.ofBox(expert, design.boxes, to.primitive), {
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
  /** A mode was chosen in the switch of the palette. */
  ChoseMode: { mode: Palette.Mode },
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
  /** The browser gave the rectangle of the canvas panel in the viewport, as it was first drawn or as it changed. */
  /** The window was laid out at a size, as the editor starts and as it is resized. */
  ResizedWindow: { width: Schema.Finite, height: Schema.Finite },
  /** The browser keeps no session the editor reads. */
  FoundNoSession: {},
  ResizedCanvas: {
    x: Schema.Finite,
    y: Schema.Finite,
    width: Schema.Finite,
    height: Schema.Finite,
  },
  /** The browser laid the inspector out at a height, as its content grows or shrinks or the window changes. */
  ResizedInspector: { height: Schema.Finite },
  /** A wheel or a trackpad scrolled over the canvas, at a place in the viewport, by a distance in CSS pixels on each axis, with Command or Control held or as a pinch of a trackpad, which zooms, or without, which pans. */
  WheeledCanvas: {
    x: Schema.Finite,
    y: Schema.Finite,
    dx: Schema.Finite,
    dy: Schema.Finite,
    zoom: Schema.Boolean,
  },
  /** Space was pressed while the pointer is over the canvas and focus in no field. */
  PressedSpace: {},
  /** Space was let go. */
  ReleasedSpace: {},
  /** The pointer moved over the canvas with no press on it lasting, to a place in the viewport. */
  MovedOverCanvas: { x: Schema.Finite, y: Schema.Finite },
  /** The pointer left the canvas. */
  LeftCanvas: {},
  /** The canvas was double-clicked where no box lies, at a place in the viewport. */
  DoubleClickedCanvas: { x: Schema.Finite, y: Schema.Finite },
  /** Tab, or Shift and Tab, was pressed on the canvas or on a box, which steps through the boxes. */
  PressedCanvasTab: { shift: Schema.Boolean },
  /** Enter was pressed on a box, which goes into its ports. */
  PressedBoxEnter: { id: Schema.String },
  /** The search of the quick search was written. */
  UpdatedQuickAdd: { query: Schema.String },
  /** A key was pressed in the quick search, by its name. */
  PressedQuickAddKey: { key: Schema.String, shift: Schema.Boolean },
  /** An option of the quick search was clicked, by its index. */
  ChoseQuickAdd: { index: Schema.Int },
  /** The context menu was asked for, by a right-click or a long press at a place in the viewport, on a box, a wire or the canvas itself. */
  OpenedMenu: { x: Schema.Finite, y: Schema.Finite, target: Schema.NullOr(Entity) },
  /** The key of the context menu, or Shift and F10, was pressed on the canvas or on a box, which opens the menu of what is selected. */
  PressedMenuKey: {},
  /** An item of the context menu was chosen. */
  ChoseMenuItem: { item: MenuItem },
  /** An arrow key, Home or End was pressed on an item of the menu of the file, or of the context menu or the zoom menu, which moves focus to the item of an index, going round. */
  PressedMenuArrow: { index: Schema.Int, file: Schema.Boolean },
  /** The button of the menu of the design file was clicked. */
  ClickedFileMenu: {},
  /** An item of the menu of the design file was chosen. */
  ChoseFileItem: { item: FileItem },
  /** The key that saves was pressed, anywhere. */
  PressedSave: {},
  /** The design was given to the browser to keep as a file, by its name. */
  SavedDesign: { name: Schema.String, design: Design },
  /** Files were dropped on the window. */
  DroppedFiles: { files: Schema.Array(Schema.instanceOf(globalThis.File)) },
  /** The open dialog was closed, by its button or by Escape. */
  ClosedDialog: {},
  /** The name of the package was written in its dialog. */
  UpdatedPackageName: { name: Schema.String },
  /** How the package ships was picked in its dialog. */
  PickedPackageKind: { kind: Package.fields.kind },
  /** The dialog of the package was saved, which gives the design the package written in it. */
  SubmittedPackage: {},
  /** The package of the design was removed in its dialog. */
  RemovedPackage: {},
  /** The key of the sheet of every key was pressed, anywhere but in a field. */
  PressedShortcutsKey: {},
  /** The pointer came to rest on a row of the outline, or left it, which names what the row shows. */
  HoveredOutline: { entity: Schema.NullOr(Entity) },
  /** A row of the outline was clicked, by its key, which selects what it shows. */
  ClickedOutlineRow: { key: Schema.String },
  /** A box of the outline was unfolded or folded, by its id. */
  ToggledOutlineBox: { id: Schema.String },
  /** Focus came to a row of the outline, by its key. */
  FocusedOutlineRow: { key: Schema.String },
  /** A key was pressed on a row of the outline, by its name. */
  PressedOutlineKey: { key: Schema.String },
  /** The filter of the outline was written. */
  UpdatedOutlineFilter: { filter: Schema.String },
  /** A row of a box of the outline was double-clicked, which writes the name of the box in place. */
  DoubleClickedOutlineRow: { id: Schema.String },
  /** A field of the inspector was written, by its key. */
  UpdatedDraft: { key: Schema.String, value: Schema.String },
  /** Enter was pressed in the field being written, or focus left it, which the design takes. */
  SubmittedDraft: {},
  /** Escape was pressed in the field being written, which gives it up. */
  RevertedDraft: {},
  /** An arrow key was pressed in a field of a number, by its key, which steps the number by a distance. */
  SteppedDraft: { key: Schema.String, delta: Schema.Finite },
  /** The back control of the inspector was clicked, which goes back to the outline. */
  ClickedBack: {},
  /** A button of the inspector that duplicates the selected boxes was clicked. */
  ClickedDuplicate: {},
  /** The edge of the inspector was pressed by a pointer, at a place in the viewport. */
  PressedInspectorEdge: { x: Schema.Finite },
  /** The pointer that pressed the edge of the inspector moved, to a place in the viewport. */
  MovedInspectorEdge: { x: Schema.Finite },
  /** The pointer that pressed the edge of the inspector was lifted, or the browser took it over. */
  ReleasedInspectorEdge: {},
  /** An arrow key was pressed on the edge of the inspector, by its name. */
  PressedInspectorEdgeArrow: { key: Arrow },
  /** The inspector was folded to its rail or unfolded, by its button or its key. */
  ToggledInspector: {},
  /** A theme was chosen in the menu of the file, which closes it. */
  ChoseTheme: {},
  /** The zoom level was clicked, which opens and closes the menu of the zoom levels. */
  ClickedZoomLevel: {},
  /** A choice of the zoom menu was made, or its key pressed. */
  ChoseZoom: { choice: ZoomChoice },
  /** The title of a box was double-clicked, which writes its name. */
  DoubleClickedTitle: { id: Schema.String },
  /** The name of the box being renamed was written. */
  UpdatedName: { text: Schema.String },
  /** The name being written was taken, by Enter or by focus leaving it. */
  SubmittedName: {},
  /** The key that copies was pressed anywhere but in a field. */
  PressedCopy: {},
  /** The key that pastes was pressed anywhere but in a field. */
  PressedPaste: {},
  /** The key that duplicates was pressed anywhere but in a field. */
  PressedDuplicate: {},
  /** The key that selects every box was pressed anywhere but in a field. */
  PressedSelectAll: {},
  /** The stop button was clicked while the design runs. */
  ClickedStop: {},
  /** The chip of the problems of the last check was clicked, which steps to the next problem. */
  ClickedProblems: {},
  /** A notification was dismissed by its button, by its number. */
  DismissedToast: { id: Schema.Int },
  /** The time a notification of a success stays ran out, by its number. */
  ExpiredToast: { id: Schema.Int },
  /** The pointer came to rest on a notification or left it, by its number. */
  HoveredToast: { id: Schema.Int, paused: Schema.Boolean },
  /** The clock told the time a notification of a success was shown or let go at, in milliseconds. */
  ShowedToast: { id: Schema.Int, at: Schema.Finite },
  /** The clock told the time the pointer came to rest on a notification of a success at, in milliseconds. */
  HeldToast: { id: Schema.Int, at: Schema.Finite },
  /** The action of a notification was clicked, by its number. */
  ClickedToastAction: { id: Schema.Int },
  /** The pointer came over a wire, named by the input port it enters. */
  EnteredWire: { to: Port },
  /** The pointer left a wire. */
  LeftWire: {},
  /** The key of undo was pressed. */
  PressedUndo: {},
  /** The key of redo was pressed. */
  PressedRedo: {},
  /** Clear canvas was chosen, in the navigation, the menu of the design file or the context menu of the canvas. */
  ClickedClear: {},
  /** Start your own was pressed on the start screen. */
  ClickedStartOwn: {},
  /** `Repositories` said which providers it offers, as the editor starts. */
  AnsweredSources: { providers: Schema.Array(Provider) },
  /** `Stars` gave the count of the stars of the repository on GitHub, or none where none is known; whether it is the count the browser kept from a visit before, which the first paint showed already, and whether the person asks for less motion. */
  AnsweredStars: { count: Schema.NullOr(Schema.Int), kept: Schema.Boolean, still: Schema.Boolean },
  /** The count of the stars rolled in, so that the count before it leaves the document. */
  RolledStars: {},
  /** A source of a provider was pressed, on the start screen or in the menu of the design file: it connects where the person is not connected, and opens the picker where they are. */
  ClickedSource: { provider: Provider },
  /** The sign-in of a provider connected the person, to the account of a name. */
  SucceededConnectSource: { provider: Provider, account: Schema.String },
  /** The sign-in of a provider was closed or refused. */
  RefusedConnectSource: { provider: Provider },
  /** The chevron of a connected source was pressed, which opens its menu, or closes it. */
  ToggledSourceMenu: { provider: Provider },
  /** An item of the menu of a connected source was chosen: the picker, or the end of the connection. */
  ChoseSourceItem: { provider: Provider, item: Schema.Literals(['choose', 'disconnect']) },
  /** The repositories of a provider came. */
  SucceededListRepositories: { provider: Provider, repositories: Schema.Array(Repository) },
  /** The repositories of a provider could not be listed. */
  FailedListRepositories: { provider: Provider, reason: Schema.String },
  /** A repository was chosen in the picker, by its full name. */
  ChoseRepository: { repository: Schema.String },
  /** A branch was chosen in the picker. */
  ChoseBranch: { branch: Schema.String },
  /** The design files of a branch of a repository came, with the branches of the repository. */
  SucceededListFiles: {
    repository: Schema.String,
    branch: Schema.String,
    branches: Schema.Array(Schema.String),
    paths: Schema.Array(Schema.String),
  },
  /** The design files of a branch of a repository could not be listed. */
  FailedListFiles: { repository: Schema.String, branch: Schema.String, reason: Schema.String },
  /** A design file was chosen in the picker, by its path. */
  ChoseSourceFile: { path: Schema.String },
  /** The text of a design file of a repository came. */
  SucceededReadSource: {
    provider: Provider,
    repository: Schema.String,
    path: Schema.String,
    text: Schema.String,
  },
  /** The text of a design file of a repository could not be read. */
  FailedReadSource: { path: Schema.String, reason: Schema.String },
  /** The search of the picker was written. */
  UpdatedPickerQuery: { query: Schema.String },
  /** A key that moves through the rows of the picker, or chooses one, was pressed. */
  PressedPickerKey: { key: Schema.Literals(['ArrowUp', 'ArrowDown', 'Home', 'End', 'Enter']) },
  /** The back control of the picker was pressed, or Escape over its files. */
  PressedPickerBack: {},
  /** Retry was pressed after the picker failed. */
  RetriedPicker: {},
  /** Escape was pressed in the picker: it goes back from the files, and closes over the repositories. */
  PressedPickerEscape: {},
  /** The picker was closed by its button. */
  ClosedPicker: {},
  /** The browser gave the session it keeps, as the editor starts: the design, how the canvas is shown, the closed groups of the palette, the pinned primitives, and the width and the fold of the palette. */
  RestoredSession: {
    design: Design,
    view: View,
    mode: Palette.Mode,
    collapsed: Schema.Array(Group),
    pinned: Schema.Array(Schema.String),
    paletteWidth: Schema.Finite,
    rail: Schema.Boolean,
    inspectorWidth: Schema.Finite,
    inspectorFolded: Schema.Boolean,
    file: Schema.NullOr(DesignFile),
    started: Schema.Boolean,
    connections: Schema.Array(Connection),
    recent: Schema.Array(Origin),
  },
  /** A box was clicked anywhere but on a port, with Shift held or not. */
  ClickedBox: { id: Schema.String, shift: Schema.Boolean },
  /** Focus came to a box or to something in it, as by the Tab key. */
  FocusedBox: { id: Schema.String },
  /** An arrow key was pressed on a box, by the name of the key, with Shift held or not. */
  PressedBoxArrow: { id: Schema.String, key: Arrow, shift: Schema.Boolean },
  /** Delete or Backspace was pressed on a box. */
  PressedBoxDelete: { id: Schema.String },
  /** The header of a box was pressed by a pointer, at a place in the viewport, with Shift held or not. */
  PressedHeader: { id: Schema.String, x: Schema.Finite, y: Schema.Finite, shift: Schema.Boolean },
  /** The pointer that pressed a header moved, to a place in the viewport, with Alt held or not, which keeps the boxes off the grid and off the lines of the boxes beside them. */
  MovedPointer: { x: Schema.Finite, y: Schema.Finite, alt: Schema.Boolean },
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
  /** The canvas was pressed where no box lies, or anywhere by the middle button or with Space held, by a pointer of an id, at a place in the viewport: by a button of a mouse or a pen, by its number, or by a touch, with Shift held or not. */
  PressedCanvas: {
    pointer: Schema.Finite,
    x: Schema.Finite,
    y: Schema.Finite,
    button: Schema.Int,
    touch: Schema.Boolean,
    shift: Schema.Boolean,
  },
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
  /** The canvas panel was measured to fit the view to boxes of the design: the boxes, by their ids, and the rectangle of the panel in the viewport, or nothing when it is not drawn. */
  CompletedMeasureFit: { ids: Schema.Array(Schema.String), panel: Schema.NullOr(Rectangle) },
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
  /** The delete button of the selected boxes was clicked in the inspector. */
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
  /** An example was chosen, on the start screen or in the menu of the design file, by the name of its file. */
  ChoseExample: { name: Schema.String },
  /** A design file was read and held a design the editor could have made, by the name of the file. */
  OpenedDesign: { name: Schema.String, design: Design },
  /** A design file was refused, by its name, for a reason. */
  RefusedDesign: { name: Schema.String, reason: Schema.String },
  /** The check button was clicked. */
  ClickedCheck: {},
  /** The run button was clicked. */
  ClickedRun: {},
  /** The checker checked the design being checked and wrote its diagnostics, with the first elements of every stream of its program where the design was run. */
  SucceededCheckDesign: {
    diagnostics: Diagnostics.Diagnostics,
    outputs: Schema.NullOr(Diagnostics.Outputs),
  },
  /** The check of the design being checked brought back no diagnostics, as the request failed or its answer was no diagnostics, for a reason. */
  FailedCheckDesign: { reason: Schema.String },
  /** The checker accepted the design being run, and its run by Falkara Simulation gave no outputs or other outputs than the kernel of Lean, a fault of the program, for a reason. */
  FaultedRunDesign: { diagnostics: Diagnostics.Diagnostics, fault: Schema.String },
  /** Export program was chosen in the menu of the design file. */
  ClickedExport: {},
  /** The checker gave the program of the design and its test, which the browser was given to keep as the files of these names. */
  ExportedProgram: { files: Schema.Array(Schema.String) },
  /** The checker gave the design no program, as Lean refuses it, with the diagnostics that say why. */
  RefusedExportProgram: { diagnostics: Diagnostics.Diagnostics },
  /** The export of the program brought back no program and no refusal, as the request failed or its answer was neither, for a reason. */
  FailedExportProgram: { reason: Schema.String },
  /** The checker beside the editor answered `/design/capabilities` with what it offers, or nothing where no checker answered. */
  AnsweredCapabilities: { offer: Schema.NullOr(Capabilities.Offer) },
  /** The button that adds a value to the opening of the stream of a parameter of a box was clicked. */
  ClickedAddValue: { box: Schema.String, parameter: Schema.String },
  /** The button that removes the value at an index of the opening of the stream of a parameter of a box was clicked. */
  ClickedRemoveValue: { box: Schema.String, parameter: Schema.String, index: Schema.Int },
  /** The checkbox of a boolean of the value of a parameter of a box was ticked or unticked, by the path of the boolean in the value. */
  ToggledValue: {
    box: Schema.String,
    parameter: Schema.String,
    path: Schema.Array(Schema.String),
    checked: Schema.Boolean,
  },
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

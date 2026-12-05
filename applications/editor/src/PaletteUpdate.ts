import { Array, Option } from 'effect';
import { Command } from 'effect/ui';
import { HtmlCommand } from 'effect/ui/html';

import { canvas } from '#src/CanvasView';
import { recorded, withBox } from '#src/Changes';
import type * as Design from '#src/Design';
import {
  EditorDef,
  EditorMessage,
  type EditorModel,
  activeOf,
  groupKey,
  groupsOf,
  isOpen,
  itemsOf,
  middleOf,
  placementOf,
} from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';
import * as Palette from '#src/Palette';
import { paletteItem, searchField } from '#src/PaletteView';

/** Where a box of a primitive chosen in the palette is placed: in the middle of the free canvas, `middleOf`, where the browser has given the size of the canvas panel, else a little down and to the right of the last from the top left corner of the view; on the grid, and moved down and to the right by two steps until no box of the design lies exactly there, so that it never hides one. */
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
          x:
            (middleOf(model, model.panel).x - model.view.x) / model.view.zoom -
            Geometry.boxWidth / 2,
          y:
            (middleOf(model, model.panel).y - model.view.y) / model.view.zoom -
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

/** The update of the palette: a primitive placed by a click, by Enter or by a drag, the search, the groups and the pins, the keys of the list, and the width and the fold of the palette. */
export const paletteUpdate = {
  // A box of the primitive where `insertionOf` places it, in view however the canvas is panned and zoomed, in one step of the history. A name the palette does not offer places nothing. The click a pointer sends as it ends a drag places nothing of its own: the drag placed its box, or gave it up.
  ClickedPrimitive: EditorDef.update('ClickedPrimitive', ($, { primitive, pointer }) =>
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
  ),
  // The press may become a drag that places a box.
  PressedPrimitive: EditorDef.update('PressedPrimitive', ($, { primitive, x, y }) =>
    $.evolve({
      placing: { primitive, press: { x, y }, pointer: { x, y }, panel: null },
      dragged: false,
    }),
  ),
  CompletedMeasurePlacing: EditorDef.update('CompletedMeasurePlacing', ($, { panel }) =>
    $.evolve({ placing: (placing) => (placing === null ? null : { ...placing, panel }) }),
  ),
  // The box follows the pointer once it goes farther than the drag threshold from where it pressed, which makes the press a drag. A pointer event says where the pointer is in the viewport alone, so the canvas panel is measured then, which tells whether the pointer is over the canvas and with the view places it there; a press that stays a click measures nothing.
  MovedPrimitive: EditorDef.update('MovedPrimitive', ($, { x, y }) =>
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
  ),
  // A drag released over the canvas places the box where it followed the pointer to; released anywhere else, it places nothing. A press that never became a drag is a click, which the browser sends next. A name the palette does not offer places nothing.
  ReleasedPrimitive: EditorDef.update('ReleasedPrimitive', ($, { x, y }) =>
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
  ),
  CancelledPrimitive: EditorDef.update('CancelledPrimitive', ($) =>
    $.evolve({ placing: null, dragged: false }),
  ),
  // The palette offers the boxes of the mode chosen from then on, and the design keeps every box it holds, of whatever mode, as nothing placed is taken away by a choice of the palette.
  ChoseMode: EditorDef.update('ChoseMode', ($, { mode }) => $.evolve({ mode })),
  UpdatedSearch: EditorDef.update('UpdatedSearch', ($, { search }) => $.evolve({ search })),
  PressedSearchKey: EditorDef.update('PressedSearchKey', ($) =>
    $.run(HtmlCommand.Focus.make({ ref: searchField }).pipe(Command.asNoop)),
  ),
  // The first primitive the palette shows for the search, at the top of its first group, is placed as a click on it places it, so that a box is found and placed without leaving the keyboard; a search that shows none places nothing.
  SubmittedSearch: EditorDef.update('SubmittedSearch', ($) =>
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
  ),
  // Arrow down goes from the search to the first row it shows.
  PressedSearchDown: EditorDef.update('PressedSearchDown', ($) =>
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
  ),
  // Escape in the search clears it and gives focus back to the canvas, where the work is.
  PressedSearchEscape: EditorDef.update('PressedSearchEscape', ($) =>
    $.evolve({ search: '' }).run(HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop)),
  ),
  // The button that clears the search is gone with the search, so focus stays in the search, to write another.
  ClickedClearSearch: EditorDef.update('ClickedClearSearch', ($) =>
    $.evolve({ search: '' }).run(HtmlCommand.Focus.make({ ref: searchField }).pipe(Command.asNoop)),
  ),
  ToggledGroup: EditorDef.update('ToggledGroup', ($, { group, open }) =>
    $.evolve({
      collapsed: (collapsed) =>
        open
          ? collapsed.filter((closed) => closed !== group)
          : [...collapsed.filter((closed) => closed !== group), group],
    }),
  ),
  // A pinned primitive is unpinned, and any other pinned after the others; either way it keeps its row in its category, so that no row there moves.
  ClickedPin: EditorDef.update('ClickedPin', ($, { primitive }) =>
    $.evolve({
      pinned: (pinned) =>
        pinned.includes(primitive)
          ? pinned.filter((name) => name !== primitive)
          : [...pinned, primitive],
    }),
  ),
  FocusedPaletteItem: EditorDef.update('FocusedPaletteItem', ($, { key }) =>
    $.evolve({ active: key }),
  ),
  // The keys of the list of the palette, which is one stop of the order of focus: the arrows up and down, Home and End move between its items; the arrow left goes from a row to its group and closes an open group, and the arrow right opens a closed group and goes from an open one to its first row; P pins or unpins the primitive of a row; and any other letter or digit goes to the next row whose title starts with it. A group stays open while a search shows it.
  PressedPaletteKey: EditorDef.update('PressedPaletteKey', ($, { key }) => {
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
  }),
  // The edge of the palette follows the pointer from where it pressed, between the narrowest and the widest the palette is.
  PressedPaletteEdge: EditorDef.update('PressedPaletteEdge', ($, { x }) =>
    $.evolve({ resizing: { pointer: x, from: $.model.paletteWidth } }),
  ),
  MovedPaletteEdge: EditorDef.update('MovedPaletteEdge', ($, { x }) =>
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
  ),
  ReleasedPaletteEdge: EditorDef.update('ReleasedPaletteEdge', ($) => $.evolve({ resizing: null })),
  PressedPaletteEdgeArrow: EditorDef.update('PressedPaletteEdgeArrow', ($, { key }) =>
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
  ),
  // The person's own fold or unfold, which the window no longer undoes, `windowFolded`.
  ToggledRail: EditorDef.update('ToggledRail', ($) =>
    $.evolve({
      rail: (rail) => !rail,
      windowFolded: (folded) => ({ ...folded, palette: false }),
    }),
  ),
};

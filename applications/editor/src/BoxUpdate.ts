import { Command, UiStruct } from '@effect/ui';
import { HtmlCommand } from '@effect/ui/html';
import { Array, Option, Schema } from 'effect';

import { boxElement, canvas, firstPort, renameField } from '#src/CanvasView';
import {
  copyOf,
  recorded,
  selecting,
  withCopy,
  withToast,
  withoutBox,
  withoutSelection,
} from '#src/Changes';
import * as Design from '#src/Design';
import {
  EditorDef,
  type Entity,
  boundsOfBox,
  selectedBoxesOf,
  toCanvas,
} from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';
import { quickAddField } from '#src/MenuView';

/** The update of the boxes: Tab and Enter on the canvas, a box renamed, the boxes copied, pasted and duplicated, a box selected by a click or by focus, moved by the arrow keys or by dragging its header, and deleted. */
export const boxUpdate = {
  // Tab steps the selection to the next box in the order a page is read, by rows from the top and in a row from the left, and Shift and Tab to the one before, each focused; past the last, or before the first, focus leaves the boxes, Tab to what follows the canvas and Shift and Tab to the canvas itself. With nothing selected, Tab opens the quick search in the middle of the view, from which Tab goes on to the first box.
  PressedCanvasTab: EditorDef.update('PressedCanvasTab', ($, { shift }) => {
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
  }),
  PressedBoxEnter: EditorDef.update('PressedBoxEnter', ($, { id }) =>
    $.run(HtmlCommand.Focus.make({ ref: firstPort(id) }).pipe(Command.asNoop)),
  ),
  // The title of the box turns into a field holding its name, which focus goes to.
  DoubleClickedTitle: EditorDef.update('DoubleClickedTitle', ($, { id }) =>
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
  ),
  UpdatedName: EditorDef.update('UpdatedName', ($, { text }) =>
    $.evolve({ renaming: (renaming) => (renaming === null ? null : { ...renaming, text }) }),
  ),
  // The name written is the box's, in one step of the history where it changed; an empty name gives the box back the title of its primitive and its number.
  SubmittedName: EditorDef.update('SubmittedName', ($) =>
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
  ),
  PressedCopy: EditorDef.update('PressedCopy', ($) =>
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
  ),
  // The boxes copied last land at the pointer where it is over the canvas, else beside where they were copied from.
  PressedPaste: EditorDef.update('PressedPaste', ($) =>
    $.model.clipboard === null ? $.model : withCopy($.model, $.model.clipboard, $.model.cursor),
  ),
  PressedDuplicate: EditorDef.update('PressedDuplicate', ($) =>
    selectedBoxesOf($.model).length === 0
      ? $.model
      : withCopy($.model, copyOf($.model.design, selectedBoxesOf($.model)), null),
  ),
  // Every box of the design is selected, the first of the design the one the inspector shows, as a marquee around all of them selects them; a design without a box stays as it is.
  PressedSelectAll: EditorDef.update('PressedSelectAll', ($) =>
    Option.match(Array.head($.model.design.boxes), {
      onNone: () => $.model,
      onSome: (first) =>
        $.evolve({
          selected: { _tag: 'Box', id: first.id },
          also: $.model.design.boxes.slice(1).map((box) => box.id),
        }),
    }),
  ),
  // A click selects the box alone; with Shift, it adds the box to those selected, or takes it out of them where it is one, the box clicked becoming the one the inspector shows. The click a pointer sends as it ends a drag of boxes keeps those dragged selected.
  ClickedBox: EditorDef.update('ClickedBox', ($, { id, shift }) => {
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
  }),
  // Focus on a box selected with others keeps them selected; on any other, it selects the box alone.
  FocusedBox: EditorDef.update('FocusedBox', ($, { id }) =>
    selectedBoxesOf($.model).includes(id) ? $.model : $.evolve(selecting({ _tag: 'Box', id })),
  ),
  // The selected boxes move by a step of the grid in the direction of the key, by four with Shift, and land on the grid, as far as the keys take them, as the canvas has no edge; the moves key after key are one step of the history. A box that is not selected moves alone.
  PressedBoxArrow: EditorDef.update('PressedBoxArrow', ($, { id, key, shift }) => {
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
  }),
  // The box held focus, or something in it did, and is gone with it, with every box selected with it: focus goes to the canvas rather than be lost to the document.
  PressedBoxDelete: EditorDef.update('PressedBoxDelete', ($, { id }) =>
    $.set(
      selectedBoxesOf($.model).includes(id)
        ? withoutSelection($.model)
        : UiStruct.evolve($.model, {
            ...withoutBox(id, $.model.design),
            ...recorded($.model, null),
          }),
    ).run(HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop)),
  ),
  // The press starts dragging the box, and with it every box selected with it; a box not selected is selected alone first. With Shift, the selection stays as it is, the box dragged with it, as the click that ends the press adds the box to it or takes it out.
  PressedHeader: EditorDef.update('PressedHeader', ($, { id, x, y, shift }) => {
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
  }),
  // The boxes go as far from where they lay as the pointer went from where it pressed, over the zoom, as the pointer moves in the viewport and the boxes on the canvas. The box pressed is drawn to the edges and the middles of the boxes beside it, else to the grid, and the others keep their places to it; with Alt, nothing draws it.
  MovedPointer: EditorDef.update('MovedPointer', ($, { x, y, alt }) => {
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
  }),
  // A drag that moved the boxes is one step of the history, from where they lay as the header was pressed.
  ReleasedPointer: EditorDef.update('ReleasedPointer', ($) => {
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
  }),
  // The browser took the press over, so the drag never ended where the person meant: the boxes go back to where they lay.
  CancelledPointer: EditorDef.update('CancelledPointer', ($) =>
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
  ),
};

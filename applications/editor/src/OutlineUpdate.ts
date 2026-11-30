import { Command } from '@effect/ui';
import { HtmlCommand } from '@effect/ui/html';
import { Array, Option } from 'effect';

import { canvas } from '#src/CanvasView';
import { recorded, selecting, withoutBox } from '#src/Changes';
import * as Design from '#src/Design';
import {
  EditorDef,
  EditorMessage,
  boxName,
  outlineActiveOf,
  outlineRowsOf,
} from '#src/EditorDefinition';
import { outlineName, outlineRow } from '#src/OutlineView';

/** The update of the outline: a row under the pointer, clicked, unfolded, focused and double clicked, the keys of the tree, and the filter. */
export const outlineUpdate = {
  HoveredOutline: EditorDef.update('HoveredOutline', ($, { entity }) =>
    $.evolve({ highlighted: entity }),
  ),
  // A row selects what it shows, and brings it into view where it lies outside the panel.
  ClickedOutlineRow: EditorDef.update('ClickedOutlineRow', ($, { key }) =>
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
  ),
  ToggledOutlineBox: EditorDef.update('ToggledOutlineBox', ($, { id }) =>
    $.evolve({
      expanded: (expanded) =>
        expanded.includes(id) ? expanded.filter((each) => each !== id) : [...expanded, id],
    }),
  ),
  FocusedOutlineRow: EditorDef.update('FocusedOutlineRow', ($, { key }) =>
    $.evolve({ outlineActive: key }),
  ),
  // The keys of the outline, which is one stop of the order of focus: the arrows up and down, Home and End move between its rows; the arrow right unfolds a box and goes from an unfolded one to its first wire, and the arrow left folds a box and goes from a wire to its box; Enter selects what a row shows, F2 writes the name of a box in place, and Delete removes what a row shows.
  PressedOutlineKey: EditorDef.update('PressedOutlineKey', ($, { key }) => {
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
  }),
  UpdatedOutlineFilter: EditorDef.update('UpdatedOutlineFilter', ($, { filter }) =>
    $.evolve({ outlineFilter: filter }),
  ),
  DoubleClickedOutlineRow: EditorDef.update('DoubleClickedOutlineRow', ($, { id }) =>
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
  ),
};

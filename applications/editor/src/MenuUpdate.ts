import { Array, Option } from 'effect';
import { Command, UiStruct } from 'effect/ui';
import { HtmlCommand } from 'effect/ui/html';

import { boxElement, canvas, renameField } from '#src/CanvasView';
import {
  copyOf,
  fitting,
  recorded,
  selecting,
  withBox,
  withCopy,
  withoutSelection,
} from '#src/Changes';
import * as Design from '#src/Design';
import {
  EditorDef,
  type EditorModel,
  boundsOf,
  isExpert,
  quickOptionsOf,
  selectedBoxesOf,
  toCanvas,
} from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';
import { fileItem, menuItem, quickAddField } from '#src/MenuView';
import * as Palette from '#src/Palette';

/** What placing a box of the option of the quick search at the place it was opened changes, in one step of the history: the box with the middle of its header at the place, drawn to the grid, as a box dropped from the palette lies; or, where a wire was released there, with the input port the wire enters at the place, and the wire drawn into it. The search closes. */
const withQuickBox = (
  model: EditorModel,
  quickAdd: NonNullable<EditorModel['quickAdd']>,
  option: { readonly primitive: Palette.Primitive; readonly port: string | null },
) => {
  // The row of the input port the wire enters, among the inputs of the box as the design with it places it.
  const index = Option.match(
    Palette.ofBox(
      isExpert(model),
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

/** The update of the menus: the quick search opened by a double click, written, moved through and chosen from, and the context menu opened by the pointer or by its key, chosen from and moved through by the arrows. */
export const menuUpdate = {
  // A double click where no box lies opens the quick search there.
  DoubleClickedCanvas: EditorDef.update('DoubleClickedCanvas', ($, point) =>
    $.evolve({
      quickAdd: { at: toCanvas($.model, point), query: '', active: 0, from: null },
      menu: null,
    }).run(HtmlCommand.Focus.make({ ref: quickAddField }).pipe(Command.asNoop)),
  ),
  UpdatedQuickAdd: EditorDef.update('UpdatedQuickAdd', ($, { query }) =>
    $.evolve({
      quickAdd: (quickAdd) => (quickAdd === null ? null : { ...quickAdd, query, active: 0 }),
    }),
  ),
  // The arrows move between the options, going round; Enter places the option the keyboard is on; Escape, which the document hears, closes the search; Tab closes it and steps on to the first box, where there is one, and else lets focus go on.
  PressedQuickAddKey: EditorDef.update('PressedQuickAddKey', ($, { key, shift }) => {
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
  }),
  ChoseQuickAdd: EditorDef.update('ChoseQuickAdd', ($, { index }) =>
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
  ),
  // The menu opens where the pointer asked for it, on what lies there, which is selected unless it is already, and focus goes to its first item.
  OpenedMenu: EditorDef.update('OpenedMenu', ($, { x, y, target }) =>
    $.evolve({
      menu: { at: toCanvas($.model, { x, y }), target },
      quickAdd: null,
      zoomMenu: false,
      ...(target === null || (target._tag === 'Box' && selectedBoxesOf($.model).includes(target.id))
        ? {}
        : selecting(target)),
    }).run(HtmlCommand.Focus.make({ ref: menuItem(0) }).pipe(Command.asNoop)),
  ),
  // The menu of what is selected opens beside it, or the menu of the canvas in the middle of the view where nothing is.
  PressedMenuKey: EditorDef.update('PressedMenuKey', ($) =>
    $.evolve({
      menu: {
        at: Option.getOrElse(
          Option.map(
            Option.flatMap(Option.fromNullishOr($.model.selected), (selected) =>
              boundsOf($.model.design, isExpert($.model), selected),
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
  ),
  // Every item does to what the menu was opened on what its name says, and the menu closes, focus going back to the canvas.
  ChoseMenuItem: EditorDef.update('ChoseMenuItem', ($, { item }) => {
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
    // A derived box gives way to the boxes of its diagram, laid out in a row from where it lay, one step of the history that undo takes back.
    if (item === 'expand' && target?._tag === 'Box')
      return done(
        UiStruct.evolve(closed, {
          ...recorded($.model, null),
          design: Design.unfoldOnce(Palette.derived, target.id, (box, index) =>
            Geometry.snap({
              x: box.position.x + index * (Geometry.boxWidth + Geometry.gridStep * 2),
              y: box.position.y,
            }),
          ),
          ...selecting(null),
        }),
      );
    if (item === 'duplicate' && target?._tag === 'Box')
      return done(withCopy(closed, copyOf($.model.design, selectedBoxesOf($.model)), null));
    if (item === 'disconnect' && target?._tag === 'Box')
      return done(
        UiStruct.evolve(closed, {
          ...recorded($.model, null),
          design: (design) => ({
            ...design,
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
    if (item === 'fit') return done(closed).run(fitting($.model.design.boxes.map((box) => box.id)));
    return done(closed);
  }),
  // The arrows move focus between the items of the menu open, going round, as a menu of the system does.
  PressedMenuArrow: EditorDef.update('PressedMenuArrow', ($, { index, file }) =>
    $.run(
      HtmlCommand.Focus.make({ ref: file ? fileItem(index) : menuItem(index) }).pipe(
        Command.asNoop,
      ),
    ),
  ),
};

import * as stylex from '@stylexjs/stylex';
import { Html } from 'effect/ui/html';
import { Input } from 'effect/ui/kit';

import type * as Design from '#src/Design';
import {
  EditorDef,
  EditorMessage,
  type EditorModel,
  quickOptionsOf,
  selectedBoxesOf,
} from '#src/EditorDefinition';
import * as Glyph from '#src/Glyph';
import * as Palette from '#src/Palette';
import { type Style, styled } from '#src/Styled';
import { common, groupColors, icon, keysOf, marked } from '#src/ViewParts';

/** The field of the quick search on the canvas, which focus goes to as it opens. */
export const quickAddField = Html.ref('quickAdd', 'input');

/** An item of the context menu or the zoom menu, by its index, which focus goes to as the menu opens and as the arrow keys move within it. */
export const menuItem = (index: number) => Html.ref(`menu:${index}`, 'button');

/** An item of the menu of the file, by its index, which focus goes to as the menu opens and as the arrow keys move within it; apart from the items of the menus over the canvas, as the menu of the file is laid out while closed. */
export const fileItem = (index: number) => Html.ref(`file:${index}`, 'button');

/** The styles of the menus and of the quick search. Every length and color comes from `stylex.env`, which the Vite config works out with Falkara Presentation, save the geometry of the canvas, which the view passes in CSS pixels from `Geometry`, as the wires are drawn from the same numbers. */
const styles = stylex.create({
  // Where a menu or the quick search lies in the panel, the place on the canvas it was opened at, through the view, kept within the panel.
  at: (x: number, y: number) => ({
    position: 'absolute',
    insetBlockStart: y,
    insetInlineStart: x,
  }),
  menuItem: {
    display: 'flex',
    alignItems: 'center',
    justifyContent: 'space-between',
    gap: stylex.env.space.two,
    minHeight: 32,
    paddingBlock: 0,
    paddingInline: stylex.env.space.one,
    borderWidth: 0,
    borderRadius: stylex.env.space.half,
    backgroundColor: {
      default: 'transparent',
      ':hover': stylex.env.color.wash,
      ':focus-visible': stylex.env.color.wash,
    },
    color: stylex.env.color.text,
    fontFamily: 'inherit',
    fontSize: 'inherit',
    textAlign: 'start',
    cursor: 'pointer',
    outlineColor: stylex.env.color.accent,
    outlineOffset: -2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  // The line that parts one part of a menu from the next, as the group Theme of the switch of the color scheme is parted.
  menuSeparator: {
    marginBlock: stylex.env.space.half,
    borderBlockStartColor: `color-mix(in oklch, ${stylex.env.color.border} 35%, transparent)`,
    borderBlockStartStyle: 'solid',
    borderBlockStartWidth: 1,
  },
  // The label of a group of items, quiet and small over its first item, as the label Theme of the switch of the color scheme.
  menuHeading: {
    paddingBlock: stylex.env.space.half,
    paddingInline: stylex.env.space.one,
    color: stylex.env.color.mutedText,
    fontFamily: stylex.env.font.mono,
    fontSize: `calc(${stylex.env.fontSize.small} * 0.9)`,
    fontWeight: 500,
    letterSpacing: '0.08em',
    textTransform: 'uppercase',
  },
  menuDanger: {
    color: stylex.env.color.danger,
  },
  // The quick search on the canvas: a raised card with the search at its top and the primitives it shows under it, as many as fit, the rest scrolled to.
  quick: {
    zIndex: 4,
    display: 'grid',
    gap: stylex.env.space.half,
    width: '18rem',
    padding: stylex.env.space.half,
    borderRadius: stylex.env.space.one,
    backgroundColor: stylex.env.color.raised,
    boxShadow: `inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 40%, transparent), 0 12px 32px color-mix(in oklch, black 28%, transparent)`,
    cursor: 'default',
  },
  options: {
    display: 'grid',
    gap: 2,
    maxHeight: '16rem',
    margin: 0,
    padding: 0,
    overflow: 'auto',
    listStyleType: 'none',
  },
  // An option of the quick search, as a row of the palette is, washed where the keyboard is on it.
  option: {
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.oneAndHalf,
    minHeight: 32,
    paddingInline: stylex.env.space.half,
    borderRadius: stylex.env.space.one,
    backgroundColor: { default: 'transparent', ':hover': stylex.env.color.wash },
    cursor: 'pointer',
  },
  activeOption: {
    backgroundColor: { default: stylex.env.color.tint, ':hover': stylex.env.color.tint },
    boxShadow: `inset 3px 0 0 ${stylex.env.color.accent}`,
  },
  optionPorts: {
    marginInlineStart: 'auto',
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
  },
});

/** The keys an item of a menu of a count of items hears: the arrows move to the next and the one before, going round, and Home and End to the first and the last, among the items of the menu of the file or of the menu over the canvas. */
const menuKeys = (index: number, count: number, file: boolean) => (key: string) =>
  key === 'ArrowDown'
    ? EditorMessage.PressedMenuArrow({ index: (index + 1) % count, file })
    : key === 'ArrowUp'
      ? EditorMessage.PressedMenuArrow({ index: (index - 1 + count) % count, file })
      : key === 'Home'
        ? EditorMessage.PressedMenuArrow({ index: 0, file })
        : key === 'End'
          ? EditorMessage.PressedMenuArrow({ index: count - 1, file })
          : undefined;

/** An item of a menu. */
interface Item {
  readonly label: string;
  readonly keys: string;
  readonly message: EditorMessage;
  readonly danger?: boolean;
  readonly disabled?: boolean;
  /** The label of the group the item opens, drawn over it, under a separator. */
  readonly heading?: string;
  /** Whether a separator parts the item from the group over it. */
  readonly divided?: boolean;
  /** What the item does, beyond its words, as its title. */
  readonly description?: string;
}

/** The items of a menu, each a button that makes its choice, its words at its start and its keys at its end, under the label of the group it opens or a separator, one item focused at a time by the arrow keys, named by the refs of the menu of the file or of a menu over the canvas. */
export const menuItems = EditorDef.fragment((h, items: ReadonlyArray<Item>, file: boolean) =>
  items.flatMap((item, index) => [
    ...(item.heading === undefined && item.divided !== true
      ? []
      : [
          styled(
            h.div.key(`${item.label}:separator`).attr('role', 'separator'),
            styles.menuSeparator,
          ),
        ]),
    ...(item.heading === undefined
      ? []
      : [
          styled(
            h.span.key(`${item.label}:heading`).attr('aria-hidden', 'true'),
            styles.menuHeading,
          ).children(item.heading),
        ]),
    styled(
      h.button
        .key(item.label)
        .ref(file ? fileItem(index) : menuItem(index))
        .attrs({
          type: 'button',
          role: 'menuitem',
          title: item.description,
          'aria-disabled': item.disabled === true ? 'true' : undefined,
        })
        .on('click', item.message)
        .on('keydown', ({ key }) => menuKeys(index, items.length, file)(key), {
          preventDefault: true,
        }),
      styles.menuItem,
      item.danger === true && styles.menuDanger,
      item.disabled === true && common.inert,
    ).children(
      h.span.children(item.label),
      item.keys === '' ? [] : [styled(h.kbd, common.keys).children(item.keys)],
    ),
  ]),
);

/** A menu over the canvas: its items; it hears its own presses and clicks, which reach the canvas no further. */
export const menu = EditorDef.fragment(
  (h, label: string, items: ReadonlyArray<Item>, style: Style) =>
    styled(h.div.attrs({ role: 'menu', 'aria-label': label }), common.menu, style)
      .on('pointerdown', () => undefined)
      .on('click', () => undefined)
      .on('dblclick', () => undefined)
      .on('contextmenu', () => undefined, { preventDefault: true })
      .children(menuItems(h, items, false)),
);

/** The quick search on the canvas, where it was opened: a field that searches the primitives as the palette does, and under it the primitives it shows, each placed where the search was opened by a click or by Enter on it; where a wire was released there, only those that take the wire, each with the port it would enter. It hears its own presses and clicks, which reach the canvas no further. */
export const quickSearch = EditorDef.fragment(
  (
    h,
    model: EditorModel,
    cardAt: (point: Design.Position, width: number) => { x: number; y: number },
  ) => {
    const quickAdd = model.quickAdd;
    if (quickAdd === null) return [];
    const options = quickOptionsOf(model);
    const at = cardAt(quickAdd.at, 288);
    return [
      styled(
        h.div.key('quick').attrs({ role: 'dialog', 'aria-label': 'Add a primitive' }),
        styles.quick,
        styles.at(at.x, at.y),
      )
        .on('pointerdown', () => undefined)
        .on('click', () => undefined)
        .on('dblclick', () => undefined)
        .on('contextmenu', () => undefined, { preventDefault: true })
        .children(
          styled(
            Input(h, {
              element: h.input
                .ref(quickAddField)
                .attrs({
                  type: 'search',
                  role: 'combobox',
                  'aria-label': 'Search primitives to add',
                  'aria-expanded': 'true',
                  'aria-controls': 'quick-options',
                  'aria-activedescendant':
                    options.length === 0 ? undefined : `quick-option-${quickAdd.active}`,
                  placeholder:
                    quickAdd.from === null ? 'Search primitives' : 'Search primitives for the wire',
                })
                .on(
                  'keydown',
                  ({ key, shift }) =>
                    key === 'ArrowDown' ||
                    key === 'ArrowUp' ||
                    key === 'Enter' ||
                    (key === 'Tab' && !shift && model.design.boxes.length > 0)
                      ? EditorMessage.PressedQuickAddKey({ key, shift })
                      : undefined,
                  { preventDefault: true },
                ),
              props: { value: quickAdd.query },
              onUpdate: ({ value }) => EditorMessage.UpdatedQuickAdd({ query: value }),
            }),
            common.control,
          ),
          options.length === 0
            ? styled(h.p, common.empty).children(
                quickAdd.from === null
                  ? `No primitive matches “${quickAdd.query.trim()}”.`
                  : 'No primitive takes this wire.',
              )
            : styled(h.ul.attrs({ id: 'quick-options', role: 'listbox' }), styles.options).children(
                options.map(({ primitive, port }, index) =>
                  styled(
                    h.li.key(primitive.name).attrs({
                      id: `quick-option-${index}`,
                      role: 'option',
                      'aria-selected': index === quickAdd.active ? 'true' : 'false',
                    }),
                    groupColors[Palette.categoryOf(primitive)],
                    styles.option,
                    index === quickAdd.active && styles.activeOption,
                  )
                    .on('click', EditorMessage.ChoseQuickAdd({ index }))
                    .children(
                      styled(h.span, common.badge).children(icon(h, Glyph.ofPrimitive(primitive))),
                      styled(h.span, common.tileTitle).children(
                        marked(h, primitive.title, quickAdd.query),
                      ),
                      styled(h.span, styles.optionPorts).children(
                        port === null
                          ? `${primitive.inputs.length} in · ${primitive.outputs.length} out`
                          : `into ${port}`,
                      ),
                    ),
                ),
              ),
        ),
    ];
  },
);

/** The context menu, where it was asked for: of a box, its renaming, its duplicate, the removal of its wires and its deletion, with every box selected with it; of a wire, its deletion; of the canvas, a primitive added there, the boxes copied last pasted there, the view fitted to every box, and the canvas cleared. */
export const contextMenu = EditorDef.fragment(
  (
    h,
    model: EditorModel,
    cardAt: (point: Design.Position, width: number) => { x: number; y: number },
  ) => {
    const open = model.menu;
    if (open === null) return [];
    const at = cardAt(open.at, 208);
    const count = open.target?._tag === 'Box' ? selectedBoxesOf(model).length : 1;
    const target = open.target;
    // A derived box alone expands into the boxes of its diagram, one at a time.
    const isDerived =
      count === 1 &&
      target?._tag === 'Box' &&
      model.design.boxes.some(
        (box) =>
          box.id === target.id &&
          Palette.derived.some((form) => form.primitive.name === box.primitive),
      );
    const items =
      open.target === null
        ? [
            {
              label: 'Add primitive',
              keys: 'Tab',
              message: EditorMessage.ChoseMenuItem({ item: 'add' }),
            },
            {
              label: 'Paste',
              keys: keysOf.paste,
              message: EditorMessage.ChoseMenuItem({ item: 'paste' }),
              disabled: model.clipboard === null,
            },
            {
              label: 'Fit to view',
              keys: keysOf.fit,
              message: EditorMessage.ChoseMenuItem({ item: 'fit' }),
              disabled: model.design.boxes.length === 0,
            },
            {
              label: 'Clear canvas',
              keys: '',
              message: EditorMessage.ClickedClear(),
              disabled: model.design.boxes.length === 0,
              danger: true,
            },
          ]
        : open.target._tag === 'Wire'
          ? [
              {
                label: 'Delete wire',
                keys: keysOf.delete,
                message: EditorMessage.ChoseMenuItem({ item: 'delete' }),
                danger: true,
              },
            ]
          : [
              {
                label: 'Rename',
                keys: '',
                message: EditorMessage.ChoseMenuItem({ item: 'rename' }),
              },
              ...(isDerived
                ? [
                    {
                      label: 'Expand',
                      keys: '',
                      message: EditorMessage.ChoseMenuItem({ item: 'expand' }),
                    },
                  ]
                : []),
              {
                label: count > 1 ? `Duplicate ${count} boxes` : 'Duplicate',
                keys: keysOf.duplicate,
                message: EditorMessage.ChoseMenuItem({ item: 'duplicate' }),
              },
              {
                label: 'Disconnect',
                keys: '',
                message: EditorMessage.ChoseMenuItem({ item: 'disconnect' }),
              },
              {
                label: count > 1 ? `Delete ${count} boxes` : 'Delete',
                keys: keysOf.delete,
                message: EditorMessage.ChoseMenuItem({ item: 'delete' }),
                danger: true,
              },
            ];
    return [
      menu(
        h,
        open.target === null ? 'Canvas' : open.target._tag === 'Wire' ? 'Wire' : 'Box',
        items,
        styles.at(at.x, at.y),
      ),
    ];
  },
);

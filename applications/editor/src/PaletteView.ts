import * as stylex from '@stylexjs/stylex';
import { Html } from 'effect/ui/html';
import { Field, Input } from 'effect/ui/kit';

import {
  EditorDef,
  EditorMessage,
  type EditorModel,
  activeOf,
  groupKey,
  groupsOf,
  isOpen,
  rowKey,
} from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';
import * as Glyph from '#src/Glyph';
import * as Palette from '#src/Palette';
import { Session } from '#src/Session';
import { styled } from '#src/Styled';
import { common, groupColors, icon, listKeys, marked, modeSwitch } from '#src/ViewParts';

// Relative, as StyleX finds variables by the path of the module that defines them.
import { category } from './Category.stylex';

/** The field of the search of the palette. Named so that the keys that go to the search move focus to it. */
export const searchField = Html.ref('search', 'input');

/** The item of the palette of a key, a group or a row, named so that the keys of the list move focus to it. */
export const paletteItem = (key: string) => Html.ref(`palette:${key}`, 'button');

/** The label of a group of the palette of a key, named as a row is, by the same name, as the keys of the list move focus to either. */
export const paletteGroup = (key: string) => Html.ref(`palette:${key}`, 'summary');

/** The styles of the palette. Every length and color comes from `stylex.env`, which the Vite config works out with Falkara Presentation. */
const styles = stylex.create({
  // The palette stands the whole height of its room and holds its edge, which lies on its right side; its top, the way home, the search and the mode, stays where it is while its list scrolls under it.
  palette: {
    position: 'relative',
    display: 'flex',
    flexDirection: 'column',
    flexGrow: 1,
    gap: stylex.env.space.oneAndHalf,
  },
  // The rail the palette folds to, as narrow as a glyph and the room around it.
  rail: {
    paddingInline: stylex.env.space.one,
  },
  // The row of the way home and the button that folds the palette, a column of the two on the rail.
  paletteBar: {
    display: 'flex',
    flexShrink: 0,
    alignItems: 'center',
    gap: stylex.env.space.half,
  },
  railBar: {
    flexDirection: 'column',
  },
  // The way home: the wordmark, Falkara Workspace, in OpenMono as on the start screen, Falkara in full ink and Workspace in the quieter color, a quiet button with no fill at rest, a film of ink under the pointer and the ring of the accent under the keyboard's focus, cut with an ellipsis on a palette too narrow for it; on the rail its mark alone, the F.
  home: {
    minHeight: 32,
    minWidth: 32,
    overflow: 'hidden',
    textOverflow: 'ellipsis',
    whiteSpace: 'nowrap',
    paddingInline: stylex.env.space.one,
    borderWidth: 0,
    borderRadius: stylex.env.space.one,
    backgroundColor: {
      default: 'transparent',
      ':hover': `color-mix(in oklch, ${stylex.env.color.text} 8%, transparent)`,
      ':active': `color-mix(in oklch, ${stylex.env.color.text} 14%, transparent)`,
    },
    color: stylex.env.color.text,
    cursor: 'pointer',
    fontFamily: stylex.env.font.wordmark,
    fontFeatureSettings: "'calt' 0, 'liga' 0, 'dlig' 0",
    fontSize: stylex.env.fontSize.body,
    fontVariantLigatures: 'none',
    fontWeight: 500,
    letterSpacing: '0.02em',
    lineHeight: 1,
    outlineColor: stylex.env.color.accent,
    outlineOffset: 2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  // The name of the product after the name of the company, in the quieter color, as the wordmark of the start screen sets it.
  product: {
    color: stylex.env.color.mutedText,
  },
  // The search on a row of its own under the way home.
  searchRow: {
    flexShrink: 0,
  },
  // The key of the search, shown at the end of the field while it is empty.
  searchHint: {
    position: 'absolute',
    insetBlockStart: '50%',
    insetInlineEnd: stylex.env.space.one,
    paddingInline: stylex.env.space.half,
    borderRadius: stylex.env.space.half,
    boxShadow: `inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 35%, transparent)`,
    color: stylex.env.color.mutedText,
    fontFamily: stylex.env.font.mono,
    fontVariantNumeric: 'tabular-nums',
    fontSize: stylex.env.fontSize.small,
    lineHeight: 1.4,
    pointerEvents: 'none',
    transform: 'translateY(-50%)',
  },
  // The button that clears the search, a glyph at the end of the field.
  clear: {
    position: 'absolute',
    insetBlockStart: '50%',
    insetInlineEnd: 2,
    display: 'grid',
    placeItems: 'center',
    minWidth: 28,
    minHeight: 28,
    padding: 0,
    borderWidth: 0,
    borderRadius: stylex.env.space.half,
    backgroundColor: { default: 'transparent', ':hover': stylex.env.color.wash },
    color: { default: stylex.env.color.mutedText, ':hover': stylex.env.color.text },
    cursor: 'pointer',
    transform: 'translateY(-50%)',
    outlineColor: stylex.env.color.accent,
    outlineOffset: 0,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  // The button that folds the palette to its rail and unfolds it, a glyph as large as a target the pointer hits, at the end of the row of the way home.
  folding: {
    display: 'grid',
    flexShrink: 0,
    placeItems: 'center',
    minWidth: 32,
    minHeight: 32,
    marginInlineStart: 'auto',
    padding: 0,
    borderWidth: 0,
    borderRadius: stylex.env.space.one,
    backgroundColor: {
      default: 'transparent',
      ':hover': `color-mix(in oklch, ${stylex.env.color.text} 8%, transparent)`,
    },
    color: { default: stylex.env.color.mutedText, ':hover': stylex.env.color.text },
    cursor: 'pointer',
    outlineColor: stylex.env.color.accent,
    outlineOffset: 2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  // The list of the groups of the palette and their rows, which scrolls inside the palette, a little wider than its column so that the ring of the keyboard's focus around a row is not cut by the edge it scrolls within.
  list: {
    display: 'grid',
    flexGrow: 1,
    flexShrink: 1,
    alignContent: 'start',
    minHeight: 0,
    marginInline: -4,
    paddingInline: 4,
    paddingBlockEnd: 4,
    overflowY: 'auto',
    scrollbarWidth: 'thin',
  },
  // The search of the palette: a field with the glyph of a lens inside its start, which takes no pointer, so that a click on it reaches the field.
  search: {
    position: 'relative',
  },
  searchGlyph: {
    position: 'absolute',
    insetBlockStart: '50%',
    insetInlineStart: stylex.env.space.one,
    color: stylex.env.color.mutedText,
    pointerEvents: 'none',
    transform: 'translateY(-50%)',
  },
  // The field of the search: a quiet fill a step off the panel within a faint hairline, with no bright edge at rest, and the ring of the accent only under focus.
  searchField: {
    paddingInlineStart: `calc(${stylex.env.space.one} * 2 + 16px)`,
    borderColor: `color-mix(in oklch, ${stylex.env.color.border} 30%, transparent)`,
    borderRadius: stylex.env.space.one,
    backgroundColor: stylex.env.color.wash,
  },
  // A group of the palette lies on the panel itself, one after another in one list, set apart by space alone, so that the palette is quiet and its colors are the glyphs of its rows. It is opened and closed by its label: the whole row, a quiet label in capitals with a chevron at its end that turns as the group opens, with a ring of the accent under the keyboard's focus, as a button has. The marker the browser draws is left out, as the chevron takes its place.
  group: {
    marginBlockStart: {
      default: stylex.env.space.oneAndHalf,
      ':first-child': 0,
    },
  },
  // The title of a group, cut short by an ellipsis where the panel is too narrow for it, rather than pushed past its edge.
  groupTitle: {
    minWidth: 0,
    overflow: 'hidden',
    textOverflow: 'ellipsis',
    whiteSpace: 'nowrap',
  },
  summary: {
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.one,
    minHeight: 32,
    paddingInline: stylex.env.space.half,
    borderRadius: stylex.env.space.one,
    backgroundColor: { default: 'transparent', ':hover': stylex.env.color.wash },
    color: {
      default: stylex.env.color.mutedText,
      ':hover': stylex.env.color.text,
    },
    fontFamily: stylex.env.font.mono,
    fontSize: `calc(${stylex.env.fontSize.small} * 0.9)`,
    fontWeight: 500,
    letterSpacing: '0.08em',
    textTransform: 'uppercase',
    listStyleType: 'none',
    cursor: 'pointer',
    userSelect: 'none',
    outlineColor: stylex.env.color.accent,
    outlineOffset: 2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
    '::-webkit-details-marker': { display: 'none' },
  },
  // The chevron of a group, right after its label, so that the eye finds the two together, while the whole row stays the target; it points along the label while the group is closed and down once it opens, turning between, but where the person asks for less motion.
  chevron: {
    flexShrink: 0,
    transitionDuration: {
      default: '140ms',
      '@media (prefers-reduced-motion: reduce)': '0s',
    },
    transitionProperty: 'transform',
    transitionTimingFunction: 'cubic-bezier(0.2, 0, 0, 1)',
  },
  // The rows of a group, one above another, each as wide as the panel, close together, as each is set off by its wash under the pointer.
  tiles: {
    display: 'grid',
    gap: 2,
    marginBlock: 0,
    padding: 0,
    listStyleType: 'none',
  },
  // An item of the palette: its row, with the pin over the end of the row, so that every row is as wide as the others, and the card of the row, which lies beside the palette.
  item: {
    position: 'relative',
  },
  // A row is a button flat on the panel, washed under the pointer, that shows the glyph of its primitive on the tint of its category and its title on one line, at least as high as a target the pointer hits easily, so that every row is as high as the others and the whole row is the target, with a ring of the accent under the keyboard's focus. A press on it may drag a box of it onto the canvas, so it shows it can be grabbed, a touch that pans along the palette scrolls it, and dragging selects no text.
  tile: {
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.oneAndHalf,
    boxSizing: 'border-box',
    width: '100%',
    minHeight: 32,
    paddingBlock: stylex.env.space.half,
    paddingInlineStart: stylex.env.space.half,
    paddingInlineEnd: 32,
    borderWidth: 0,
    borderRadius: stylex.env.space.one,
    backgroundColor: {
      default: 'transparent',
      ':hover': stylex.env.color.wash,
    },
    color: stylex.env.color.text,
    fontFamily: 'inherit',
    fontSize: 'inherit',
    fontWeight: 500,
    lineHeight: 'inherit',
    overflow: 'hidden',
    textAlign: 'start',
    textOverflow: 'ellipsis',
    whiteSpace: 'nowrap',
    cursor: 'grab',
    touchAction: 'pan-y',
    userSelect: 'none',
    outlineColor: stylex.env.color.accent,
    outlineOffset: 2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
    transitionDuration: {
      default: '120ms',
      '@media (prefers-reduced-motion: reduce)': '0s',
    },
    transitionProperty: 'background-color',
  },
  // The tile whose box is being dragged, on the tint of its category, as the header of the box it carries is.
  lifted: {
    backgroundColor: {
      default: category.tint,
      ':hover': category.tint,
    },
    cursor: 'grabbing',
  },
  // A row of the rail: its glyph alone, in the middle, its title read aloud and not seen.
  railTile: {
    justifyContent: 'center',
    paddingInline: stylex.env.space.half,
  },
  // The pin of a primitive, a glyph in outline over the end of its row, as large as a target the pointer hits, shown while the pointer is over its row or the keyboard's focus is in it, and always, filled and in the accent, once the primitive is pinned.
  pin: {
    position: 'absolute',
    insetBlockStart: '50%',
    insetInlineEnd: 2,
    display: 'grid',
    placeItems: 'center',
    minWidth: 28,
    minHeight: 28,
    padding: 0,
    borderWidth: 0,
    borderRadius: stylex.env.space.half,
    backgroundColor: { default: 'transparent', ':hover': stylex.env.color.tint },
    color: {
      default: stylex.env.color.mutedText,
      ':hover': stylex.env.color.text,
    },
    cursor: 'pointer',
    opacity: {
      default: 0,
      [stylex.when.ancestor(':hover')]: 1,
      [stylex.when.ancestor(':focus-within')]: 1,
    },
    transform: 'translateY(-50%)',
    outlineColor: stylex.env.color.accent,
    outlineOffset: 2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  pinned: {
    color: {
      default: stylex.env.color.accent,
      ':hover': stylex.env.color.accent,
    },
    opacity: 1,
  },
  // A glyph filled with the color of its lines, as the pin of a pinned primitive is.
  filled: {
    fill: 'currentColor',
  },
  // The card of a row: what the primitive makes and its ports, beside the palette, at the top of its row, which it is anchored to by CSS anchor positioning, over the canvas rather than the list, which it never covers. Fixed, it is clipped by no panel that scrolls. It takes the pointer nowhere, so that a click or a drag reaches what lies under it. It shows a short while after the pointer comes to rest on the row or the keyboard's focus comes to it, so that a pointer passing over the list shows none, fading in but where the person asks for less motion, and goes at once, with no fade, so that a card never lingers as it goes, as it would where the page is drawn before its styles reach it, every card fading out from where it was drawn as text.
  card: {
    position: 'fixed',
    insetBlockStart: 'anchor(top)',
    insetInlineStart: `calc(anchor(right) + ${stylex.env.space.two})`,
    zIndex: 2,
    display: 'grid',
    gap: stylex.env.space.half,
    width: '18rem',
    paddingBlock: stylex.env.space.one,
    paddingInline: stylex.env.space.oneAndHalf,
    borderRadius: stylex.env.space.one,
    backgroundColor: stylex.env.color.raised,
    boxShadow: `inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 40%, transparent), 0 8px 24px color-mix(in oklch, black 22%, transparent)`,
    color: stylex.env.color.text,
    fontSize: stylex.env.fontSize.small,
    pointerEvents: 'none',
    opacity: {
      default: 0,
      [stylex.when.ancestor(':hover')]: 1,
      [stylex.when.ancestor(':has(:focus-visible)')]: 1,
    },
    transitionDelay: {
      default: '0s',
      [stylex.when.ancestor(':hover')]: '400ms',
      [stylex.when.ancestor(':has(:focus-visible)')]: '400ms',
    },
    transitionDuration: {
      default: '0s',
      [stylex.when.ancestor(':hover')]: {
        default: '120ms',
        '@media (prefers-reduced-motion: reduce)': '0s',
      },
      [stylex.when.ancestor(':has(:focus-visible)')]: {
        default: '120ms',
        '@media (prefers-reduced-motion: reduce)': '0s',
      },
    },
    transitionProperty: 'opacity',
  },
  cardTitle: {
    fontWeight: 700,
  },
  // What the primitive makes, cut to two lines, as the card says it in passing.
  cardText: {
    display: '-webkit-box',
    overflow: 'hidden',
    color: stylex.env.color.mutedText,
    WebkitBoxOrient: 'vertical',
    WebkitLineClamp: 2,
  },
  // The ports of the primitive, its inputs before the arrow and its outputs after it, in the type of code.
  cardPorts: {
    fontFamily: stylex.env.font.mono,
    fontVariantNumeric: 'tabular-nums',
  },
});

/**
 * The palette, named by its label alone, as its search and its list show what it is: a search, and one list of the primitives in groups, first those the person pinned, while there are any, and then every category, in the order a design flows, each group opened and closed by its label.
 *
 * A row shows the glyph of its primitive, on the tint of its category, as the header of a box of it does, and its title. A click on a row, or Enter, places a box of the primitive in the middle of the view; a drag from it carries the box onto the canvas, where it follows the pointer as a box moved does and is placed where the pointer is released. While the pointer rests on a row, or the keyboard's focus is on it, a card beside the palette says what the primitive makes and what its ports are, and a pin at the end of the row pins it to the first group. A search shows only the primitives whose title or category holds it, every group open, the part it matches marked.
 *
 * The list is one stop of the order of focus, which its keys move within. The palette is as wide as the person drags its edge, and folds to a rail of glyphs by its button or by Command-B or Control-B.
 */
export const palette = EditorDef.fragment((h, model: EditorModel) => {
  const query = model.search.trim();
  const groups = groupsOf(model);
  const active = activeOf(model);
  return styled(
    h.aside.attr('aria-label', 'Palette'),
    common.panel,
    styles.palette,
    model.rail && styles.rail,
  ).children(
    // The way home, which returns to the start screen as New design does, and the fold of the palette.
    styled(h.div.key('bar'), styles.paletteBar, model.rail && styles.railBar).children(
      styled(
        h.button
          .key('home')
          .attrs({
            type: 'button',
            title: 'Back to start',
            // The name begins with the words it shows, so that a person who speaks to the page names it by what they see.
            'aria-label': 'Falkara Workspace: Back to start',
          })
          .on('click', EditorMessage.ChoseFileItem({ item: 'new' })),
        styles.home,
      ).children(
        model.rail
          ? 'F'
          : ['Falkara ', styled(h.span.key('product'), styles.product).children('Workspace')],
      ),
      styled(
        h.button
          .attrs({
            type: 'button',
            'aria-label': model.rail ? 'Unfold the palette' : 'Fold the palette',
            'aria-keyshortcuts': 'Control+B Meta+B',
            'aria-expanded': model.rail ? 'false' : 'true',
            title: model.rail ? 'Unfold the palette (⌘B)' : 'Fold the palette (⌘B)',
          })
          .on('click', EditorMessage.ToggledRail()),
        styles.folding,
      ).children(icon(h, Glyph.controls.sidebar)),
    ),
    model.rail
      ? []
      : [
          styled(h.div.key('search'), styles.searchRow).children(
            Field(h, {
              key: 'search',
              view: (field) =>
                styled(field.root(h.div), styles.search).children(
                  styled(field.label(h.label), common.unseen).children('Search'),
                  icon(h, Glyph.controls.search, styles.searchGlyph),
                  styled(
                    Input(h, {
                      element: field.control(
                        h.input
                          .ref(searchField)
                          .attrs({
                            type: 'search',
                            placeholder: 'Search primitives',
                            'aria-keyshortcuts': '/',
                          })
                          .on(
                            'keydown',
                            ({ key }) =>
                              key === 'Enter'
                                ? EditorMessage.SubmittedSearch()
                                : key === 'ArrowDown'
                                  ? EditorMessage.PressedSearchDown()
                                  : key === 'Escape'
                                    ? EditorMessage.PressedSearchEscape()
                                    : undefined,
                            { preventDefault: true },
                          ),
                      ),
                      props: { value: model.search },
                      onUpdate: ({ value }) => EditorMessage.UpdatedSearch({ search: value }),
                    }),
                    common.control,
                    styles.searchField,
                  ),
                  // The key of the search, shown inside the field while it is empty, and the button that clears it once it is not.
                  query === ''
                    ? styled(h.kbd.attr('aria-hidden', 'true'), styles.searchHint).children('/')
                    : styled(
                        h.button
                          .attrs({
                            type: 'button',
                            'aria-label': 'Clear the search',
                            title: 'Clear',
                          })
                          .on('click', EditorMessage.ClickedClearSearch()),
                        styles.clear,
                      ).children(icon(h, Glyph.controls.clear)),
                ),
            }),
          ),
        ],
    // The switch of the mode, the same switch the start screen shows as tiles, over the same mode.
    model.rail ? [] : [modeSwitch(h, model.mode)],
    query !== '' && groups.length === 0
      ? [styled(h.p.key('no-match'), common.empty).children(`No primitive matches “${query}”.`)]
      : [],
    // The list of the groups and their rows, which hears the keys that move within it.
    styled(h.div.attrs({ role: 'group', 'aria-label': 'Primitives' }), styles.list)
      .on(
        'keydown',
        ({ key, ctrl, meta, alt }) =>
          ctrl || meta || alt
            ? undefined
            : listKeys.includes(key) || /^[\p{L}\p{N}]$/u.test(key)
              ? EditorMessage.PressedPaletteKey({ key })
              : undefined,
        { preventDefault: true },
      )
      .children(
        groups.map(({ group, title, primitives }) => {
          const open = isOpen(model, group);
          return styled(h.details.key(group).open(open), styles.group)
            .on('toggle', ({ open: toggled }) =>
              query === '' && toggled === model.collapsed.includes(group)
                ? EditorMessage.ToggledGroup({ group, open: toggled })
                : undefined,
            )
            .children(
              styled(
                h.summary
                  .ref(paletteGroup(groupKey(group)))
                  .attr('tabindex', active === groupKey(group) ? '0' : '-1')
                  .on('focusin', EditorMessage.FocusedPaletteItem({ key: groupKey(group) })),
                styles.summary,
              ).children(
                styled(h.span, styles.groupTitle, model.rail && common.unseen).children(title),
                icon(h, Glyph.controls.chevron, [
                  styles.chevron,
                  open && common.chevronOpen,
                  model.rail && common.unseen,
                ]),
              ),
              styled(h.ul, styles.tiles).children(
                primitives.map((primitive) => {
                  const key = rowKey(group, primitive);
                  const isPinned = model.pinned.includes(primitive.name);
                  // The id of the card of the row, which the row is described by, and the name of the row as the anchor of its card, of the group too, as a pinned primitive has a row in two groups.
                  const card = `palette-${group}-${primitive.name}`.replaceAll('.', '-');
                  // A press on the row may become a drag that places a box, and holds the pointer from then on. The click that ends a press, or that Enter makes, comes with the kind of pointer that made it, none for the keyboard.
                  const tile = h.button
                    .ref(paletteItem(key))
                    .attrs({
                      type: 'button',
                      tabindex: active === key ? '0' : '-1',
                      'aria-describedby': card,
                    })
                    .on('focusin', EditorMessage.FocusedPaletteItem({ key }))
                    .on(
                      'pointerdown',
                      ({ button, x, y }) =>
                        button === 0
                          ? EditorMessage.PressedPrimitive({ primitive: primitive.name, x, y })
                          : undefined,
                      { capturePointer: true },
                    )
                    .on('click', ({ pointerType }) =>
                      EditorMessage.ClickedPrimitive({
                        primitive: primitive.name,
                        pointer: pointerType !== '',
                      }),
                    );
                  // Whether a box of this primitive is being dragged from the palette.
                  const isLifted = model.placing?.primitive === primitive.name;
                  // The row names itself as the anchor of its card, which StyleX writes no property for, so the style of the element carries it.
                  return styled(
                    h.li.key(primitive.name),
                    groupColors[Palette.categoryOf(primitive)],
                    styles.item,
                    stylex.defaultMarker(),
                  )
                    .style({ anchorName: `--${card}` })
                    .children(
                      // The moves and the end of the press are heard only while it lasts.
                      styled(
                        isLifted
                          ? tile
                              .on('pointermove', ({ x, y }) =>
                                EditorMessage.MovedPrimitive({ x, y }),
                              )
                              .on('pointerup', ({ x, y }) =>
                                EditorMessage.ReleasedPrimitive({ x, y }),
                              )
                              .on('pointercancel', EditorMessage.CancelledPrimitive())
                          : tile,
                        styles.tile,
                        model.rail && styles.railTile,
                        isLifted && model.dragged && styles.lifted,
                      ).children(
                        styled(h.span, common.badge).children(
                          icon(h, Glyph.ofPrimitive(primitive)),
                        ),
                        styled(h.span, common.tileTitle, model.rail && common.unseen).children(
                          marked(h, primitive.title, model.search),
                        ),
                      ),
                      model.rail
                        ? []
                        : [
                            styled(
                              h.button
                                .key('pin')
                                .attrs({
                                  type: 'button',
                                  tabindex: '-1',
                                  'aria-label': `Pin ${primitive.title}`,
                                  'aria-pressed': isPinned ? 'true' : 'false',
                                  title: isPinned ? 'Unpin' : 'Pin',
                                })
                                .on(
                                  'click',
                                  EditorMessage.ClickedPin({ primitive: primitive.name }),
                                ),
                              styles.pin,
                              isPinned && styles.pinned,
                            ).children(icon(h, Glyph.controls.pin, isPinned && styles.filled)),
                          ],
                      // The card of the row, beside the palette, over the canvas, and taking no pointer, so that it covers no row and stops no click or drag; gone while a box is dragged.
                      styled(
                        h.span.key('card').attrs({ id: card, role: 'tooltip' }),
                        styles.card,
                        model.placing !== null && common.unseen,
                      )
                        .style({ positionAnchor: `--${card}` })
                        .children(
                          styled(h.strong, styles.cardTitle).children(primitive.title),
                          styled(h.span, styles.cardText).children(primitive.description),
                          styled(h.span, styles.cardPorts).children(
                            `${primitive.inputs.map(({ name }) => name).join(', ')} → ${primitive.outputs.map(({ name }) => name).join(', ')}`,
                          ),
                        ),
                    );
                }),
              ),
            );
        }),
      ),
    // The edge of the palette, which a pointer drags and the arrow keys move, to make the palette wider or narrower; the rail has none.
    model.rail
      ? []
      : [
          styled(
            h.div
              .key('edge')
              .attrs({
                role: 'separator',
                tabindex: '0',
                'aria-label': 'Width of the palette',
                'aria-orientation': 'vertical',
                'aria-valuemin': String(Geometry.paletteWidths.minimum),
                'aria-valuemax': String(Geometry.paletteWidths.maximum),
                'aria-valuenow': String(model.paletteWidth),
              })
              .on(
                'pointerdown',
                ({ button, x }) =>
                  button === 0 ? EditorMessage.PressedPaletteEdge({ x }) : undefined,
                { capturePointer: true },
              )
              .on('pointermove', ({ x }) =>
                model.resizing === null ? undefined : EditorMessage.MovedPaletteEdge({ x }),
              )
              .on('pointerup', EditorMessage.ReleasedPaletteEdge())
              .on('pointercancel', EditorMessage.ReleasedPaletteEdge())
              .on(
                'keydown',
                ({ key }) =>
                  key === 'ArrowLeft' || key === 'ArrowRight'
                    ? EditorMessage.PressedPaletteEdgeArrow({ key })
                    : undefined,
                { preventDefault: true },
              ),
            common.edge,
            model.resizing !== null && common.edgeActive,
          ),
        ],
    // The reading of the session the browser keeps, a component of its own, which tells the editor what it read and says where the browser keeps nothing.
    Session(h, {
      key: 'session',
      props: {},
      onEmit: {
        RestoredSession: ({ kept }) => EditorMessage.RestoredSession(kept),
        FoundNoSession: () => EditorMessage.FoundNoSession(),
      },
    }),
  );
});

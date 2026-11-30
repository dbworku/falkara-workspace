import { Button, Field, Input, Toggle } from '@effect/ui-kit';
import { Html } from '@effect/ui/html';
import * as stylex from '@stylexjs/stylex';
import { Array, Cause, Exit, HashMap, Option, Rational, Record, Result, Schema } from 'effect';

import * as Design from '#src/Design';
import type * as Diagnostics from '#src/Diagnostics';
import {
  Arrow,
  EditorDef,
  EditorMessage,
  type EditorModel,
  activeOf,
  aimedOf,
  boundsOfBox,
  boxName,
  diagnosticsOf,
  groupKey,
  groupsOf,
  invalidOf,
  isDirty,
  isExpert,
  isOpen,
  isRunOffered,
  isStale,
  marqueedOf,
  outlineActiveOf,
  outlineRowsOf,
  placementOf,
  pointerOf,
  problemsOf,
  quickOptionsOf,
  rejectedOf,
  rowKey,
  selectedBoxesOf,
  sourceOf,
  takes,
} from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';
import * as Glyph from '#src/Glyph';
import * as Palette from '#src/Palette';
import { Scheme } from '#src/Scheme';
import { Session } from '#src/Session';
import { type Style, styled } from '#src/Styled';
import * as Typing from '#src/Typing';
import * as Value from '#src/Value';

// Relative, as StyleX finds variables by the path of the module that defines them.
import { category } from './Category.stylex';
import { layout } from './Layout.stylex';
import { handle, portMarker } from './Port.stylex';

/** The canvas panel, the view the canvas is panned and zoomed in. Named so that focus is moved to it when the box that held focus is deleted and focus would otherwise be lost to the document, and so that it is measured when a pointer needs a place on the canvas: a pointer event says where the pointer is in the viewport, and the place of the panel in the viewport, with the view, turns that into a place among the boxes. */
export const canvas = Html.ref('canvas', 'section');

/** The field of the search of the palette. Named so that the keys that go to the search move focus to it. */
export const searchField = Html.ref('search', 'input');

/** The field of the quick search on the canvas, which focus goes to as it opens. */
export const quickAddField = Html.ref('quickAdd', 'input');

/** The field a box is renamed in, which focus goes to as it opens. */
export const renameField = Html.ref('rename', 'input');

/** An item of the context menu or the zoom menu, by its index, which focus goes to as the menu opens and as the arrow keys move within it. */
export const menuItem = (index: number) => Html.ref(`menu:${index}`, 'button');

/** A box on the canvas, by its id, which focus goes to as Tab steps the selection to it. */
export const boxElement = (id: string) => Html.ref(`box:${id}`, 'div');

/** The first port of a box, by the id of the box, which focus goes to as Enter goes into the box. */
export const firstPort = (id: string) => Html.ref(`port:${id}`, 'button');

/** An item of the menu of the file, by its index, which focus goes to as the menu opens and as the arrow keys move within it; apart from the items of the menus over the canvas, as the menu of the file is laid out while closed. */
export const fileItem = (index: number) => Html.ref(`file:${index}`, 'button');

/** A row of the outline, by its key, which the keys of the outline move focus to. */
export const outlineRow = (key: string) => Html.ref(`outline:${key}`, 'div');

/** The field a box is renamed in on its row of the outline, which focus goes to as it opens. */
export const outlineName = Html.ref('outlineName', 'input');

/** The highlight of a box as it is placed from the palette: a ring of the accent around it that shrinks into the edge of the box, so that the eye finds where it appeared. */
const appear = stylex.keyframes({
  from: {
    boxShadow: `inset 0 0 0 2px ${stylex.env.color.accent}, 0 0 0 10px color-mix(in oklch, ${stylex.env.color.accent} 45%, transparent)`,
  },
});

/** A full turn, which the ring of work going on takes over and over. */
const spin = stylex.keyframes({
  to: { transform: 'rotate(1turn)' },
});

/** A notification coming in from the side it lies on, faint at first. */
const slideIn = stylex.keyframes({
  from: { opacity: 0, transform: 'translateX(12px)' },
});

/** The styles of the editor. Every length and color comes from `stylex.env`, which the Vite config works out with Falkara Presentation, save the geometry of the canvas, which the view passes in CSS pixels from `Geometry`, as the wires are drawn from the same numbers. */
const styles = stylex.create({
  // The three panels side by side, the whole height of the window, the palette as wide as the person set it and the canvas taking what the palette and the inspector leave. Below the width at which the canvas would fall under the two panels together, they stack, so that nothing needs scrolling in two directions, as WCAG 2.2 Reflow requires.
  editor: {
    display: 'grid',
    gridTemplateColumns: {
      default: `${layout.paletteWidth} minmax(0, 1fr) ${layout.inspectorWidth}`,
      '@media (max-width: 60rem)': 'minmax(0, 1fr)',
    },
    gridTemplateRows: {
      default: 'minmax(0, 1fr)',
      '@media (max-width: 60rem)': 'auto minmax(24rem, 1fr) auto',
    },
    gap: stylex.env.space.half,
    boxSizing: 'border-box',
    height: '100%',
    backgroundColor: stylex.env.color.ground,
    color: stylex.env.color.text,
    fontFamily: 'system-ui, sans-serif',
    fontSize: stylex.env.fontSize.body,
    lineHeight: stylex.env.lineHeight,
  },
  // The widths of the palette and of the inspector as the person set them, which the grid of the panels reads.
  widths: (palette: string, inspector: string) => ({
    [layout.paletteWidth]: palette,
    [layout.inspectorWidth]: inspector,
  }),
  panel: {
    minWidth: 0,
    padding: stylex.env.space.two,
    overflow: 'auto',
    backgroundColor: stylex.env.color.panel,
  },
  // The palette holds its edge, which lies on its right side.
  palette: {
    position: 'relative',
    display: 'flex',
    flexDirection: 'column',
    gap: stylex.env.space.oneAndHalf,
  },
  // The rail the palette folds to, as narrow as a glyph and the room around it.
  rail: {
    paddingInline: stylex.env.space.one,
  },
  // The row of the search and the button that folds the palette.
  paletteBar: {
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.half,
  },
  // The key of the search, shown at the end of the field while it is empty.
  searchHint: {
    position: 'absolute',
    insetBlockStart: '50%',
    insetInlineEnd: stylex.env.space.one,
    paddingInline: stylex.env.space.half,
    borderRadius: stylex.env.space.half,
    boxShadow: `inset 0 0 0 1px ${stylex.env.color.border}`,
    color: stylex.env.color.mutedText,
    fontFamily: 'ui-monospace, monospace',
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
  // The button that folds the palette to its rail and unfolds it, a glyph as large as a target the pointer hits.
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
    backgroundColor: { default: 'transparent', ':hover': stylex.env.color.wash },
    color: { default: stylex.env.color.mutedText, ':hover': stylex.env.color.text },
    cursor: 'pointer',
    outlineColor: stylex.env.color.accent,
    outlineOffset: 2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  // What the palette says where the search matches no primitive.
  empty: {
    margin: 0,
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
  },
  // The part of a title the search matches, in the weight of a heading and underlined, so that it is told apart by more than a color.
  match: {
    backgroundColor: 'transparent',
    color: 'inherit',
    fontWeight: 700,
    textDecorationLine: 'underline',
    textDecorationThickness: 2,
    textUnderlineOffset: 3,
  },
  // The edge of the palette, a strip along its right side that shows where it is dragged, in the accent under the pointer, while dragged, and under the keyboard's focus.
  edge: {
    position: 'absolute',
    insetBlock: 0,
    insetInlineEnd: 0,
    width: 6,
    backgroundColor: {
      default: 'transparent',
      ':hover': `color-mix(in oklch, ${stylex.env.color.accent} 50%, transparent)`,
      ':focus-visible': stylex.env.color.accent,
    },
    cursor: 'col-resize',
    touchAction: 'none',
    outline: 'none',
    transitionDuration: { default: '120ms', '@media (prefers-reduced-motion: reduce)': '0s' },
    transitionProperty: 'background-color',
  },
  edgeActive: {
    backgroundColor: {
      default: stylex.env.color.accent,
      ':hover': stylex.env.color.accent,
    },
  },
  heading: {
    marginBlock: 0,
    fontSize: stylex.env.fontSize.heading,
  },
  // A section of a panel is named by a quiet label in capitals, as a group of the palette is, so that the panels read alike.
  subheading: {
    marginBlockStart: stylex.env.space.three,
    marginBlockEnd: 0,
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
    fontWeight: 600,
    letterSpacing: '0.03em',
    textTransform: 'uppercase',
  },
  // The name of what the inspector shows, the one large title of the panel.
  title: {
    marginBlock: 0,
    fontSize: stylex.env.fontSize.heading,
    fontWeight: 700,
  },
  // Where a box comes from and where it lies, quiet and in the type of code, as the design file writes them.
  meta: {
    marginBlockStart: stylex.env.space.one,
    marginBlockEnd: 0,
    color: stylex.env.color.mutedText,
    fontFamily: 'ui-monospace, monospace',
    fontSize: stylex.env.fontSize.small,
  },
  // A port of the inspected box: its name, quiet, above its type.
  portType: {
    display: 'grid',
    gap: 2,
    marginBlockStart: stylex.env.space.oneAndHalf,
    marginBlockEnd: 0,
  },
  portLabel: {
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
    fontWeight: 600,
  },
  // A type as the wires solve it, in the type of code on the ground with rounded corners, broken anywhere rather than pushed past the panel.
  typeText: {
    justifySelf: 'start',
    paddingBlock: 2,
    paddingInline: stylex.env.space.one,
    borderRadius: stylex.env.space.half,
    backgroundColor: stylex.env.color.ground,
    color: stylex.env.color.text,
    fontFamily: 'ui-monospace, monospace',
    fontSize: stylex.env.fontSize.small,
    overflowWrap: 'anywhere',
  },
  // A part of a panel that opens and closes, named as a section is, its marker kept, as no chevron takes its place.
  fold: {
    color: {
      default: stylex.env.color.mutedText,
      ':hover': stylex.env.color.text,
    },
    fontSize: stylex.env.fontSize.small,
    fontWeight: 600,
    letterSpacing: '0.03em',
    textTransform: 'uppercase',
    cursor: 'pointer',
    userSelect: 'none',
    outlineColor: stylex.env.color.accent,
    outlineOffset: 2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  // The list of the groups of the palette and their rows.
  list: {
    display: 'grid',
    alignContent: 'start',
  },
  // What is read aloud and not seen, as the label of the search, which its glyph and its placeholder show.
  unseen: {
    position: 'absolute',
    width: 1,
    height: 1,
    overflow: 'hidden',
    clipPath: 'inset(50%)',
    whiteSpace: 'nowrap',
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
  searchField: {
    paddingInlineStart: `calc(${stylex.env.space.one} * 2 + 16px)`,
    borderRadius: stylex.env.space.one,
  },
  // A group of the palette lies on the panel itself, one after another in one list, set apart by space alone, so that the palette is quiet and its colors are the glyphs of its rows. It is opened and closed by its label: the whole row, a quiet label in capitals with a chevron at its end that turns as the group opens, with a ring of the accent under the keyboard's focus, as a button has. The marker the browser draws is left out, as the chevron takes its place.
  group: {
    marginBlockStart: {
      default: stylex.env.space.oneAndHalf,
      ':first-child': 0,
    },
  },
  // A glyph in the ink of its category.
  inked: {
    color: category.ink,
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
    fontSize: stylex.env.fontSize.small,
    fontWeight: 600,
    letterSpacing: '0.03em',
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
  chevronOpen: {
    transform: 'rotate(90deg)',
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
  // The title of a row, cut short by an ellipsis where the palette is too narrow for it.
  tileTitle: {
    minWidth: 0,
    overflow: 'hidden',
    textOverflow: 'ellipsis',
  },
  // The glyph of a primitive on a row, in the ink of its category on its tint, in a square of three steps of space with rounded corners, as the header of a box of it is tinted.
  badge: {
    display: 'grid',
    flexShrink: 0,
    placeItems: 'center',
    width: stylex.env.space.three,
    height: stylex.env.space.three,
    borderRadius: stylex.env.space.half,
    backgroundColor: category.tint,
    color: category.ink,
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
    fontFamily: 'ui-monospace, monospace',
  },
  // A glyph drawn larger on the canvas than its sixteen pixels where the view is zoomed out, so that it keeps a size the eye tells it apart at.
  glyphSize: (size: number) => ({
    width: size,
    height: size,
  }),
  // A glyph, drawn in the color of the text around it.
  icon: {
    flexShrink: 0,
    fill: 'none',
    stroke: 'currentColor',
    strokeLinecap: 'round',
    strokeLinejoin: 'round',
    strokeWidth: 1.5,
  },
  // The box a drag from the palette would place, under the pointer where it would lie, lifted off the canvas by a deeper shadow, faint, as it is not placed yet, and taking no pointer.
  ghost: (height: number) => ({
    height,
    opacity: 0.85,
    pointerEvents: 'none',
    boxShadow: `inset 0 0 0 2px ${stylex.env.color.accent}, 0 16px 32px color-mix(in oklch, black 30%, transparent)`,
  }),
  // A box being dragged by its header, lifted off the canvas by a deeper shadow, as a box dragged from the palette is.
  carried: {
    boxShadow: `inset 0 0 0 2px ${stylex.env.color.accent}, 0 16px 32px color-mix(in oklch, black 30%, transparent)`,
    cursor: 'grabbing',
    zIndex: 1,
  },
  description: {
    marginBlockStart: stylex.env.space.half,
    marginBlockEnd: 0,
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
  },
  // A button is a soft surface of the wash, named by its words, which the tint takes over under the pointer, with rounded corners and a ring of the accent standing off it under the keyboard's focus.
  button: {
    display: 'inline-flex',
    alignItems: 'center',
    justifyContent: 'center',
    gap: stylex.env.space.one,
    paddingBlock: stylex.env.space.half,
    paddingInline: stylex.env.space.oneAndHalf,
    borderWidth: 0,
    borderRadius: stylex.env.space.one,
    backgroundColor: {
      default: stylex.env.color.wash,
      ':hover': stylex.env.color.tint,
    },
    color: stylex.env.color.text,
    fontFamily: 'inherit',
    fontSize: 'inherit',
    fontWeight: 500,
    lineHeight: 'inherit',
    cursor: 'pointer',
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
  // The button of what the canvas is for, the run of the design: filled with the accent, its words in the color of the panel, and glowing in the accent under the pointer, as its fill keeps the contrast its words are verified at.
  primary: {
    backgroundColor: {
      default: stylex.env.color.accent,
      ':hover': stylex.env.color.accent,
    },
    boxShadow: {
      default: 'none',
      ':hover': `0 2px 10px color-mix(in oklch, ${stylex.env.color.accent} 45%, transparent)`,
    },
    color: stylex.env.color.panel,
    fontWeight: 600,
  },
  // A deletion is said in the danger, on nothing until the pointer is over it, and then on the wash.
  danger: {
    backgroundColor: {
      default: 'transparent',
      ':hover': stylex.env.color.wash,
    },
    boxShadow: `inset 0 0 0 1px ${stylex.env.color.danger}`,
    color: stylex.env.color.danger,
  },
  // The canvas panel is the view the canvas is panned and zoomed in, which the editor draws itself rather than scroll: what lies beyond its edges is clipped, and a press on it drags a marquee, or pans the view by a touch, rather than scroll the page. Clipped rather than hidden, as a box that overflows a hidden panel still lets the browser scroll it, as it did when focus moved within it, which shifted the clusters over the canvas and every point a pointer gives against the view. It shows the ground, the lowest level, under the panels on either side, and a ring of the accent inside its edge while it has the keyboard's focus.
  stage: {
    position: 'relative',
    minWidth: 0,
    overflow: 'clip',
    backgroundColor: stylex.env.color.ground,
    cursor: 'default',
    touchAction: 'none',
    outlineColor: stylex.env.color.accent,
    outlineOffset: -2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  panning: {
    cursor: 'grabbing',
  },
  // The canvas while a box is dragged from the palette, which says it takes the drop: a ring of the accent inside its edge, as it has under the keyboard's focus.
  accepting: {
    boxShadow: `inset 0 0 0 2px ${stylex.env.color.accent}`,
    cursor: 'copy',
  },
  // A box as it is placed from the palette, which appears with the highlight, at once where the person asks for less motion.
  fresh: {
    animationName: appear,
    animationDuration: {
      default: '150ms',
      '@media (prefers-reduced-motion: reduce)': '0s',
    },
    animationTimingFunction: 'ease-out',
  },
  // A wire the editor refuses and what Lean refuses of a design are said in the danger, on the canvas and in the inspector alike, as they name what the design keeps out.
  refusal: {
    color: stylex.env.color.danger,
  },
  // The two clusters of controls that stay over the canvas, in one row along its bottom, the margin off its edges: the navigation at the start, and the actions in the middle, as the room after the navigation is as wide as the navigation itself. Where the panel is too narrow for both, the actions wrap to a row above the navigation rather than lie over it. The row takes the pointer nowhere but on its clusters, so that the canvas around them stays the canvas.
  dock: (margin: number) => ({
    position: 'absolute',
    insetInline: margin,
    insetBlockEnd: margin,
    zIndex: 2,
    display: 'flex',
    flexWrap: 'wrap-reverse',
    alignItems: 'flex-end',
    gap: margin,
    pointerEvents: 'none',
  }),
  // A side of the row, as wide as the other, the start holding the navigation.
  dockSide: {
    display: 'flex',
    flexBasis: 0,
    flexGrow: 1,
    flexShrink: 1,
    minWidth: 'max-content',
  },
  dockEnd: {
    minWidth: 0,
  },
  // A cluster of controls: a raised bar with rounded corners, lifted off the canvas by a soft shadow, its controls close together, holding the menu of the zoom above it.
  cluster: {
    position: 'relative',
    display: 'flex',
    alignItems: 'center',
    gap: 2,
    padding: stylex.env.space.half,
    borderRadius: stylex.env.space.oneAndHalf,
    backgroundColor: stylex.env.color.raised,
    boxShadow: `inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 35%, transparent), 0 4px 16px color-mix(in oklch, black 18%, transparent)`,
    cursor: 'default',
    pointerEvents: 'auto',
  },
  // The cluster of the actions sets its controls apart by its padding, so that the space between the check and Run is the space around them.
  designCluster: {
    gap: stylex.env.space.half,
  },
  // A control of the cluster of the actions holds the ring of the keyboard's focus a pixel off its edge rather than two, so that the ring stays clear of the edge of the cluster and of the control beside it, across the padding and the gap, and still stands off the fill of Run, which is in the accent as the ring is.
  snug: {
    outlineOffset: 1,
  },
  // A control of a cluster is compact, so that the cluster stays small over the canvas, and at least as high as a row of the palette.
  square: {
    minHeight: 32,
    paddingInline: stylex.env.space.one,
  },
  // A flat control, as of the navigation on its cluster, quiet while it does nothing, and under the pointer a film of the text, which darkens what it lies on in the light scheme and lightens it in the dark, on a panel and on a raised surface alike, as the wash is as light as the raised surface in the dark.
  flat: {
    backgroundColor: {
      default: 'transparent',
      ':hover': `color-mix(in oklch, ${stylex.env.color.text} 8%, transparent)`,
    },
    fontVariantNumeric: 'tabular-nums',
  },
  inert: {
    color: stylex.env.color.mutedText,
    cursor: 'default',
  },
  // A button that does nothing for now, faded and refusing the pointer, its title saying why; it keeps its place in the order of focus, so that the title is found.
  unavailable: {
    cursor: 'not-allowed',
    opacity: 0.45,
  },
  // The zoom level is wide enough for every level, so that the cluster does not change its width as the view zooms.
  level: {
    minWidth: '4.5em',
  },
  // A line between the groups of a cluster.
  divider: {
    alignSelf: 'stretch',
    width: 1,
    marginBlock: stylex.env.space.half,
    marginInline: 2,
    backgroundColor: `color-mix(in oklch, ${stylex.env.color.border} 40%, transparent)`,
  },
  // The chip of the check, a ghost on its cluster, which says how the last check stands: nothing under it at rest, so that the edge of the cluster is the one line of the bar and Run its one fill, and under the pointer a film of the text, thicker while it is pressed, which darkens the raised surface in the light scheme and lightens it in the dark, as the wash is as light as the raised surface in the dark; in the danger where Lean found problems, as the warning tells them besides the color.
  chip: {
    backgroundColor: {
      default: 'transparent',
      ':hover': `color-mix(in oklch, ${stylex.env.color.text} 8%, transparent)`,
      ':active': `color-mix(in oklch, ${stylex.env.color.text} 12%, transparent)`,
    },
    fontVariantNumeric: 'tabular-nums',
  },
  chipProblem: {
    color: stylex.env.color.danger,
  },
  // A result of an earlier design: a dot at the end of the chip, so that it reads as no longer current by a shape besides its title.
  staleDot: {
    flexShrink: 0,
    width: 6,
    height: 6,
    borderRadius: '50%',
    backgroundColor: 'currentColor',
    opacity: 0.6,
  },
  // A turning ring that shows work going on, the check or the run, still where the person asks for less motion, as the words beside it say the same.
  spinner: {
    flexShrink: 0,
    boxSizing: 'border-box',
    width: 14,
    height: 14,
    borderWidth: 2,
    borderStyle: 'solid',
    borderColor: 'currentColor',
    borderInlineEndColor: 'transparent',
    borderRadius: '50%',
    animationName: spin,
    animationDuration: '700ms',
    animationIterationCount: {
      default: 'infinite',
      '@media (prefers-reduced-motion: reduce)': 0,
    },
    animationTimingFunction: 'linear',
  },
  // The notifications in the top right corner of the panel, the newest first, the margin off its edges, under the chip of the file where it lies there, never lower than the clusters at its bottom leave room for, in two rows, and never wider than the panel; they take the pointer nowhere but on themselves.
  toasts: (top: number, margin: number, clearance: number) => ({
    position: 'absolute',
    insetBlockStart: top,
    insetInlineEnd: margin,
    zIndex: 3,
    display: 'flex',
    flexDirection: 'column',
    gap: stylex.env.space.one,
    width: `min(22rem, calc(100% - ${margin * 2}px))`,
    maxHeight: `calc(100% - ${top + clearance}px)`,
    overflow: 'hidden',
    pointerEvents: 'none',
  }),
  // The chip of the design file in the top right corner of the canvas, while the inspector is folded: its name, the dot of unsaved changes and the menu of the file, on a raised card as a cluster is.
  fileChip: (margin: number) => ({
    position: 'absolute',
    insetBlockStart: margin,
    insetInlineEnd: margin,
    zIndex: 3,
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.one,
    maxWidth: `calc(100% - ${margin * 2}px)`,
    paddingBlock: stylex.env.space.half,
    paddingInlineStart: stylex.env.space.oneAndHalf,
    paddingInlineEnd: stylex.env.space.half,
    borderRadius: stylex.env.space.oneAndHalf,
    backgroundColor: stylex.env.color.raised,
    boxShadow: `inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 35%, transparent), 0 4px 16px color-mix(in oklch, black 18%, transparent)`,
    fontSize: stylex.env.fontSize.small,
    fontWeight: 600,
  }),
  // The control that unfolds a folded panel, where the fold of the panel lay: at the top of the rail, at the same edge and the same height, so that the pointer does not travel.
  reopen: {
    marginBlockStart: stylex.env.space.oneAndHalf,
  },
  // A notification: a raised card with rounded corners and a shadow, its glyph, what it says and its buttons in a row; one of an error edged at its start by a bar of the danger, its glyph the warning, so that it is told from one of a success by its shape too. It slides in, but where the person asks for less motion.
  toast: {
    display: 'flex',
    alignItems: 'flex-start',
    gap: stylex.env.space.one,
    paddingBlock: stylex.env.space.one,
    paddingInlineStart: stylex.env.space.oneAndHalf,
    paddingInlineEnd: stylex.env.space.half,
    borderRadius: stylex.env.space.one,
    backgroundColor: stylex.env.color.raised,
    boxShadow: `inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 35%, transparent), 0 8px 24px color-mix(in oklch, black 22%, transparent)`,
    color: stylex.env.color.text,
    fontSize: stylex.env.fontSize.small,
    pointerEvents: 'auto',
    animationName: slideIn,
    animationDuration: {
      default: '180ms',
      '@media (prefers-reduced-motion: reduce)': '0s',
    },
    animationTimingFunction: 'cubic-bezier(0.2, 0, 0, 1)',
  },
  toastError: {
    boxShadow: `inset 3px 0 0 ${stylex.env.color.danger}, inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 35%, transparent), 0 8px 24px color-mix(in oklch, black 22%, transparent)`,
  },
  toastGlyph: {
    marginBlockStart: 2,
  },
  toastText: {
    flexGrow: 1,
    minWidth: 0,
    marginBlock: 2,
    overflowWrap: 'anywhere',
  },
  // A button of a notification, compact and flat on it.
  toastButton: {
    flexShrink: 0,
    minHeight: 24,
    minWidth: 24,
    paddingBlock: 0,
    paddingInline: stylex.env.space.half,
    backgroundColor: {
      default: 'transparent',
      ':hover': stylex.env.color.wash,
    },
    fontSize: stylex.env.fontSize.small,
  },
  // A menu over the canvas: the context menu where it was asked for, or the zoom menu above the zoom level; a raised card of items, each a row as wide as the menu, with the key that does the same at its end.
  menu: {
    zIndex: 4,
    display: 'grid',
    minWidth: '13rem',
    padding: stylex.env.space.half,
    borderRadius: stylex.env.space.one,
    backgroundColor: stylex.env.color.raised,
    boxShadow: `inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 40%, transparent), 0 12px 32px color-mix(in oklch, black 28%, transparent)`,
    cursor: 'default',
  },
  // Where a menu or the quick search lies in the panel, the place on the canvas it was opened at, through the view, kept within the panel.
  at: (x: number, y: number) => ({
    position: 'absolute',
    insetBlockStart: y,
    insetInlineStart: x,
  }),
  // The zoom menu lies above the cluster, at the start of the zoom level.
  above: {
    position: 'absolute',
    insetBlockEnd: `calc(100% + ${stylex.env.space.one})`,
    insetInlineStart: 0,
  },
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
  menuDanger: {
    color: stylex.env.color.danger,
  },
  // The key of an item or of a control, quiet, in the type of code.
  keys: {
    color: stylex.env.color.mutedText,
    fontFamily: 'ui-monospace, monospace',
    fontSize: stylex.env.fontSize.small,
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
  // What the canvas says while it holds no box: how to place the first and how to open a design file, in its middle, quiet; it takes the pointer only on its button, so that a double click on it opens the quick search as on the canvas around it.
  hint: {
    position: 'absolute',
    insetBlockStart: '50%',
    insetInlineStart: '50%',
    display: 'grid',
    gap: stylex.env.space.one,
    justifyItems: 'center',
    width: 'min(24rem, calc(100% - 4rem))',
    color: stylex.env.color.mutedText,
    textAlign: 'center',
    pointerEvents: 'none',
    transform: 'translate(-50%, -60%)',
  },
  hintTitle: {
    color: stylex.env.color.text,
    fontSize: stylex.env.fontSize.heading,
    fontWeight: 700,
  },
  hintText: {
    margin: 0,
  },
  // The button of the hint lies on the ground, where the wash of a button does not show in the light scheme, so it is raised and edged as a box is.
  hintButton: {
    backgroundColor: {
      default: stylex.env.color.raised,
      ':hover': stylex.env.color.tint,
    },
    boxShadow: `inset 0 0 0 1px ${stylex.env.color.border}`,
    pointerEvents: 'auto',
  },
  // What lies over the canvas while Space is held: a press anywhere on it pans the view.
  hand: {
    position: 'absolute',
    inset: 0,
    zIndex: 1,
    cursor: { default: 'grab', ':active': 'grabbing' },
    touchAction: 'none',
  },
  // The guides and the marquee, drawn over the boxes in the pixels of the panel, so that their lines stay a pixel thin at every zoom, taking no pointer.
  overlay: {
    position: 'absolute',
    inset: 0,
    overflow: 'hidden',
    pointerEvents: 'none',
  },
  guide: (x: number, y: number, width: number, height: number) => ({
    position: 'absolute',
    insetBlockStart: y,
    insetInlineStart: x,
    width,
    height,
    backgroundColor: stylex.env.color.accent,
  }),
  marquee: (x: number, y: number, width: number, height: number) => ({
    position: 'absolute',
    insetBlockStart: y,
    insetInlineStart: x,
    width,
    height,
    boxSizing: 'border-box',
    borderWidth: 1,
    borderStyle: 'solid',
    borderColor: stylex.env.color.accent,
    backgroundColor: `color-mix(in oklch, ${stylex.env.color.accent} 10%, transparent)`,
  }),
  // The inspector holds the header of its file over its views, which scroll on their own, and its edge, so that it lies on the panel itself rather than scrolls; its padding is its views'.
  inspector: {
    position: 'relative',
    display: 'grid',
    gridTemplateRows: 'auto minmax(0, 1fr)',
    padding: 0,
    overflow: 'hidden',
  },
  // The rail the inspector folds to: its button to unfold and the dot of unsaved changes, as narrow as the rail of the palette.
  inspectorRail: {
    display: 'flex',
    flexDirection: 'column',
    alignItems: 'center',
    gap: stylex.env.space.one,
    paddingInline: stylex.env.space.one,
  },
  // The header of the design file: its name, the dot, the menu and the fold in one row, as the bar of the palette lies, holding the menu of the file under it.
  fileHeader: {
    position: 'relative',
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.half,
    minHeight: 32,
    paddingBlock: stylex.env.space.two,
    paddingInline: stylex.env.space.two,
  },
  fileName: {
    minWidth: 0,
    marginBlock: 0,
    overflow: 'hidden',
    fontSize: stylex.env.fontSize.body,
    fontWeight: 600,
    textOverflow: 'ellipsis',
    whiteSpace: 'nowrap',
  },
  // The dot of unsaved changes, in the accent, a shape beside the name rather than a color of it.
  dirty: {
    flexShrink: 0,
    width: 8,
    height: 8,
    borderRadius: '50%',
    backgroundColor: stylex.env.color.accent,
  },
  pushEnd: {
    marginInlineStart: 'auto',
  },
  // The views of the inspector lie on one another in one cell: the outline under, laid out even while hidden, so that it keeps where it was scrolled to, and the view of the selection over it.
  views: {
    display: 'grid',
    minHeight: 0,
  },
  view: {
    gridArea: '1 / 1',
    minHeight: 0,
    overflow: 'auto',
    paddingBlockEnd: stylex.env.space.two,
    paddingInline: stylex.env.space.two,
  },
  // A view comes in from the side it lies on, faint at first, in 150 milliseconds, at once where the person asks for less motion; a hidden view keeps its place, unseen and out of reach.
  shownView: {
    animationName: slideIn,
    animationDuration: {
      default: '150ms',
      '@media (prefers-reduced-motion: reduce)': '0s',
    },
    animationTimingFunction: 'cubic-bezier(0.2, 0, 0, 1)',
  },
  hiddenView: {
    visibility: 'hidden',
  },
  // The line that sums the design up, quiet, as the label of a section is.
  tally: {
    marginBlock: 0,
    paddingBlockEnd: stylex.env.space.one,
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
  },
  // What Lean refuses, in full, in the danger, edged at its start by a bar of it, so that it is told by a shape too.
  problem: {
    marginBlock: stylex.env.space.one,
    paddingInlineStart: stylex.env.space.one,
    boxShadow: `inset 2px 0 0 ${stylex.env.color.danger}`,
    color: stylex.env.color.danger,
    fontSize: stylex.env.fontSize.small,
  },
  filter: {
    marginBlockEnd: stylex.env.space.one,
  },
  tree: {
    display: 'grid',
    gap: 2,
  },
  // A row of the outline or a connection of the inspector is a row of the palette: at least as high as a target the pointer hits easily, flat on the panel and washed under the pointer, the whole row the target, with a ring of the accent under the keyboard's focus.
  row: {
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.one,
    boxSizing: 'border-box',
    width: '100%',
    minWidth: 0,
    minHeight: 32,
    paddingBlock: 2,
    paddingInline: stylex.env.space.half,
    borderWidth: 0,
    borderRadius: stylex.env.space.one,
    backgroundColor: { default: 'transparent', ':hover': stylex.env.color.wash },
    color: stylex.env.color.text,
    fontFamily: 'inherit',
    fontSize: 'inherit',
    lineHeight: 'inherit',
    textAlign: 'start',
    whiteSpace: 'nowrap',
    cursor: 'pointer',
    userSelect: 'none',
    outlineColor: stylex.env.color.accent,
    outlineOffset: -2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  // The row of what is selected: on the tint, marked by a bar of the accent at its start, as the palette marks the row being dragged.
  currentRow: {
    backgroundColor: { default: stylex.env.color.tint, ':hover': stylex.env.color.tint },
    boxShadow: `inset 3px 0 0 ${stylex.env.color.accent}`,
    fontWeight: 600,
  },
  // A wire under its box, set in by the width of the toggle and the chip, in the small type of its ports.
  wireRow: {
    gap: 0,
    paddingInlineStart: `calc(${stylex.env.space.half} + 24px + ${stylex.env.space.one})`,
    fontSize: stylex.env.fontSize.small,
  },
  // The connection of a port, set in under the name of the port, its parts spaced by the spaces of its arrow alone.
  linkRow: {
    gap: 0,
    fontSize: stylex.env.fontSize.small,
  },
  // A type in the inspector, cut to two lines, its whole in its title.
  typeClamp: {
    display: '-webkit-box',
    overflow: 'hidden',
    WebkitBoxOrient: 'vertical',
    WebkitLineClamp: 2,
  },
  // The toggle that unfolds the wires of a box, a chevron, its place kept by a box without wires so that the chips line up.
  toggle: {
    display: 'grid',
    flexShrink: 0,
    placeItems: 'center',
    width: 24,
    height: 24,
    padding: 0,
    borderWidth: 0,
    borderRadius: stylex.env.space.half,
    backgroundColor: { default: 'transparent', ':hover': stylex.env.color.tint },
    color: stylex.env.color.mutedText,
    cursor: 'pointer',
  },
  rowTitle: {
    minWidth: 0,
    overflow: 'hidden',
    textOverflow: 'ellipsis',
  },
  rowWarning: {
    display: 'grid',
    marginInlineStart: 'auto',
    color: stylex.env.color.danger,
  },
  inlineName: {
    minWidth: 0,
    flexGrow: 1,
    paddingBlock: 0,
  },
  // A part of a line quieter than the rest, as the names of the ports beside the name of a box.
  quiet: {
    color: stylex.env.color.mutedText,
  },
  // A part of a line kept whole, and the part cut short by an ellipsis in its stead, so that a long line is cut in its middle.
  keep: {
    flexShrink: 0,
    whiteSpace: 'pre',
  },
  cut: {
    minWidth: 0,
    overflow: 'hidden',
    textOverflow: 'ellipsis',
    whiteSpace: 'nowrap',
  },
  // The head of the properties of a box: its chip and the field of its name in a row.
  head: {
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.one,
    marginBlockStart: stylex.env.space.one,
  },
  nameField: {
    flexGrow: 1,
    marginBlockStart: 0,
  },
  // What a box or a wire is, quieter, under its name.
  kind: {
    minWidth: 0,
    marginBlock: stylex.env.space.half,
    overflow: 'hidden',
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
    textOverflow: 'ellipsis',
    whiteSpace: 'nowrap',
  },
  // A text of the inspector cut to two lines, so that nothing in the panel runs longer, its whole in its title where it says something of its own.
  clamped: {
    display: '-webkit-box',
    marginBlock: stylex.env.space.half,
    overflow: 'hidden',
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
    WebkitBoxOrient: 'vertical',
    WebkitLineClamp: 2,
  },
  // The label of a field, above it, quiet and small, as every label of the inspector is.
  fieldLabel: {
    marginBlock: 0,
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
    fontWeight: 600,
  },
  fieldError: {
    marginBlock: 0,
    color: stylex.env.color.danger,
    fontSize: stylex.env.fontSize.small,
  },
  // Two fields side by side, as the coordinates of a box and the numerator and the denominator of a rational number.
  pair: {
    display: 'grid',
    gridTemplateColumns: '1fr 1fr',
    gap: stylex.env.space.one,
  },
  // The fields of the value of a parameter, a group named by the parameter, which draws no frame of its own, so that it reads as the other fields do.
  values: {
    display: 'grid',
    minWidth: 0,
    marginInline: 0,
    marginBlockStart: stylex.env.space.oneAndHalf,
    marginBlockEnd: 0,
    padding: 0,
    borderWidth: 0,
  },
  // The name of the parameter over the fields of its value, laid out as the label of a field is.
  legend: {
    padding: 0,
  },
  // A button that adds a value to the opening of a stream or removes one, set off from the fields around it.
  valueAction: {
    justifySelf: 'start',
    marginBlockStart: stylex.env.space.one,
  },
  portEntry: {
    marginBlockStart: stylex.env.space.one,
  },
  portLine: {
    display: 'grid',
    gap: 2,
    marginBlock: 0,
  },
  quietLine: {
    marginBlock: stylex.env.space.half,
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
  },
  // The back control, at the start of the view, quiet.
  back: {
    gap: stylex.env.space.half,
    marginInlineStart: `calc(${stylex.env.space.one} * -1)`,
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
  },
  // The actions of a view in a row at its bottom, apart from what is above them.
  actions: {
    display: 'flex',
    flexWrap: 'wrap',
    gap: stylex.env.space.one,
    marginBlockStart: stylex.env.space.three,
  },
  // The edge of the inspector lies on its left side.
  leftEdge: {
    insetInlineStart: 0,
    insetInlineEnd: 'auto',
  },
  // A dialog over the editor: a raised card in the middle of the window, as tall as its content and no taller than the window, over the editor dimmed.
  dialog: {
    width: 'min(44rem, calc(100vw - 2rem))',
    maxHeight: 'calc(100vh - 4rem)',
    padding: 0,
    borderWidth: 0,
    borderRadius: stylex.env.space.oneAndHalf,
    backgroundColor: stylex.env.color.raised,
    boxShadow: `inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 40%, transparent), 0 24px 64px color-mix(in oklch, black 35%, transparent)`,
    color: stylex.env.color.text,
    '::backdrop': {
      backgroundColor: 'color-mix(in oklch, black 40%, transparent)',
    },
  },
  dialogHead: {
    position: 'sticky',
    insetBlockStart: 0,
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.one,
    paddingBlock: stylex.env.space.oneAndHalf,
    paddingInline: stylex.env.space.two,
    backgroundColor: stylex.env.color.raised,
  },
  // The text of the design file in its dialog, as tall as the window leaves under the head of the dialog, on the raised surface of the dialog, where the colors of its syntax are verified.
  dialogCode: {
    maxBlockSize: 'calc(100vh - 12rem)',
    marginBlock: 0,
    marginInline: stylex.env.space.two,
    marginBlockEnd: stylex.env.space.two,
    backgroundColor: stylex.env.color.raised,
    boxShadow: `inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 35%, transparent)`,
  },
  // A line of the text of the design file, its number in a gutter that is not selected with it.
  codeLine: {
    display: 'block',
  },
  gutter: {
    display: 'inline-block',
    width: '3ch',
    marginInlineEnd: stylex.env.space.two,
    color: stylex.env.color.mutedText,
    textAlign: 'end',
    userSelect: 'none',
  },
  syntaxKey: {
    color: stylex.env.color.text,
    fontWeight: 600,
  },
  syntaxString: {
    color: stylex.env.color.syntaxString,
  },
  syntaxNumber: {
    color: stylex.env.color.syntaxNumber,
  },
  // The sheet of the keys in groups, side by side where the dialog is wide enough.
  sheet: {
    display: 'grid',
    gridTemplateColumns: 'repeat(auto-fit, minmax(18rem, 1fr))',
    gap: stylex.env.space.three,
    paddingBlockEnd: stylex.env.space.three,
    paddingInline: stylex.env.space.two,
  },
  sheetGroup: {
    minWidth: 0,
  },
  sheetList: {
    display: 'grid',
    gridTemplateColumns: 'auto 1fr',
    gap: `${stylex.env.space.half} ${stylex.env.space.oneAndHalf}`,
    marginBlock: stylex.env.space.one,
    fontSize: stylex.env.fontSize.small,
  },
  sheetKeys: {
    whiteSpace: 'nowrap',
  },
  sheetWhat: {
    margin: 0,
  },
  // The menu of the file, fixed under its button, its end at the end of the button, anchored to it by CSS anchor positioning, so that no panel that clips clips it; laid out and unseen while it is closed.
  fileMenu: {
    position: 'fixed',
    insetBlockStart: `calc(anchor(bottom) + ${stylex.env.space.half})`,
    insetInlineEnd: 'anchor(right)',
    zIndex: 5,
  },
  closedMenu: {
    display: 'none',
  },
  // The square grid boxes are placed on, drawn as the background of the panel itself, so that it runs across the whole panel at every pan and zoom and has no edge, as the canvas has none. A dot marks where two lines of the grid cross, the corners a box is placed at and the points its wires end at, barely off the ground, so that the grid is felt rather than seen, and fainter the further the view zooms out, by the share of it drawn, so that it never turns into a haze. Each dot is the middle of a tile as large as the spacing of the dots on the screen, the tiles laid from half a tile before the origin of the canvas, so that the dots fall on the origin and on every line the spacing takes. A dot keeps its size on the screen at every zoom. A dot is soft, its color falling off over two pixels rather than cut at one: at most zooms the spacing is no whole count of pixels, so each dot lies at another fraction of a pixel, and a dot with a hard edge covers more pixels at one fraction than at another, up to two fifths more where the screen has one pixel to a CSS pixel, which reads as a grid brighter in one part of the canvas than in another; a soft dot draws the same light at every fraction, within a few hundredths.
  grid: (spacing: number, x: number, y: number, share: string) => ({
    [layout.gridShare]: share,
    backgroundImage: `radial-gradient(circle, color-mix(in oklch, ${stylex.env.color.grid} ${layout.gridShare}, transparent) 0, color-mix(in oklch, ${stylex.env.color.grid} calc(${layout.gridShare} * 0.8), transparent) 0.5px, color-mix(in oklch, ${stylex.env.color.grid} calc(${layout.gridShare} * 0.4), transparent) 1px, color-mix(in oklch, ${stylex.env.color.grid} calc(${layout.gridShare} * 0.1), transparent) 1.5px, transparent 2px)`,
    backgroundPosition: `${x - spacing / 2}px ${y - spacing / 2}px`,
    backgroundSize: `${spacing}px ${spacing}px`,
  }),
  // The view glides to where the person asked it to go, as to a fitted view or to a problem, at once where the person asks for less motion; the grid glides with the canvas.
  glidingGrid: {
    transitionDuration: {
      default: '180ms',
      '@media (prefers-reduced-motion: reduce)': '0s',
    },
    transitionProperty: 'background-position, background-size',
    transitionTimingFunction: 'cubic-bezier(0.2, 0, 0, 1)',
  },
  gliding: {
    transitionDuration: {
      default: '180ms',
      '@media (prefers-reduced-motion: reduce)': '0s',
    },
    transitionProperty: 'transform',
    transitionTimingFunction: 'cubic-bezier(0.2, 0, 0, 1)',
  },
  // The canvas lies in its panel as the view says: its origin moved from the top left corner of the panel and the canvas drawn larger or smaller from there. It is a point with no size of its own, everything on it overflowing it, so that a box lies at any position, negative ones too, and nothing clips it but the edges of the panel.
  canvas: (x: number, y: number, zoom: number) => ({
    position: 'absolute',
    insetBlockStart: 0,
    insetInlineStart: 0,
    width: 0,
    height: 0,
    overflow: 'visible',
    transformOrigin: '0 0',
    transform: `translate(${x}px, ${y}px) scale(${zoom})`,
  }),
  // The drawing of the wires: a pixel at the origin of the canvas whose paths overflow it to wherever their boxes lie, as SVG draws and hit-tests what overflows when overflow is visible, so that no wire is clipped however far its boxes lie and the drawing need not be sized from them. The pointer reaches only the paths that ask for it.
  wires: {
    position: 'absolute',
    insetBlockStart: 0,
    insetInlineStart: 0,
    overflow: 'visible',
    pointerEvents: 'none',
  },
  wire: {
    fill: 'none',
    stroke: stylex.env.color.text,
    strokeWidth: 2,
    transitionDuration: {
      default: '120ms',
      '@media (prefers-reduced-motion: reduce)': '0s',
    },
    transitionProperty: 'stroke-width',
  },
  // A band of the ground under every wire, wider than the wire, so that where two wires cross, the one drawn over parts the one under, and each reads on through the crossing.
  wireHalo: {
    fill: 'none',
    stroke: stylex.env.color.ground,
    strokeWidth: 6,
  },
  // The wire the pointer is over, thicker, as its ends are highlighted.
  hoveredWire: {
    strokeWidth: 3,
  },
  // The selected wire, in the accent, thicker, and with a glow of the accent along it, so that it stands out by more than its color, as a selected box is ringed.
  chosenWire: {
    stroke: stylex.env.color.accent,
    strokeWidth: 3,
    filter: `drop-shadow(0 0 3px color-mix(in oklch, ${stylex.env.color.accent} 60%, transparent))`,
  },
  // A wire Lean refuses, in the danger and dashed, selected or not, as a box Lean refuses is edged in the danger.
  refusedWire: {
    stroke: stylex.env.color.danger,
    strokeDasharray: '8 3',
  },
  // What the pointer clicks to select a wire: its path, unseen, wider than the wire, so that a thin wire need not be hit exactly.
  wireTarget: (width: number) => ({
    fill: 'none',
    stroke: 'transparent',
    strokeWidth: width,
    cursor: 'pointer',
  }),
  // The wire a drag is drawing, dashed and in the accent, as it is not yet part of the design; in the danger over a port that does not take it.
  drawing: {
    stroke: stylex.env.color.accent,
    strokeDasharray: '6 4',
  },
  drawingRefused: {
    stroke: stylex.env.color.danger,
  },
  // A box is placed by a transform from the corner of the canvas. It is a raised surface, its border an inset shadow, which takes no room, so that the rows of its ports lie exactly where the wires are drawn to, under two soft shadows that lift it off the canvas. Its corners are rounded by a spacing unit, less than half a row, so that its edges still run along the lines of the grid and its ports, in the middle of their rows, stay clear of the corners. Under the keyboard's focus a ring of the accent stands off it.
  box: (x: number, y: number, width: number) => ({
    position: 'absolute',
    insetBlockStart: 0,
    insetInlineStart: 0,
    transform: `translate(${x}px, ${y}px)`,
    width,
    borderRadius: stylex.env.space.one,
    backgroundColor: stylex.env.color.raised,
    outlineColor: stylex.env.color.accent,
    outlineOffset: 6,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  }),
  // A box at rest is edged by the border and lifted by two soft shadows; under the pointer its edge darkens to the text and it lifts further, so that the box the pointer is on stands out by its depth as well as its edge.
  idle: {
    boxShadow: {
      default: `inset 0 0 0 1px ${stylex.env.color.border}, 0 1px 2px color-mix(in oklch, black 14%, transparent), 0 6px 16px color-mix(in oklch, black 14%, transparent)`,
      ':hover': `inset 0 0 0 1px ${stylex.env.color.text}, 0 2px 4px color-mix(in oklch, black 18%, transparent), 0 12px 28px color-mix(in oklch, black 22%, transparent)`,
    },
  },
  // A box whose row of the outline the pointer rests on, lifted and edged as under the pointer, so that the eye finds it on the canvas.
  highlightedBox: {
    boxShadow: `inset 0 0 0 1px ${stylex.env.color.text}, 0 2px 4px color-mix(in oklch, black 18%, transparent), 0 12px 28px color-mix(in oklch, black 22%, transparent)`,
  },
  // A selected box: edged twice as thick in the accent, and ringed by a band of the accent a gap off it, so that it stands out by a shape besides its color.
  selected: {
    boxShadow: `inset 0 0 0 2px ${stylex.env.color.accent}, 0 0 0 2px ${stylex.env.color.ground}, 0 0 0 4px ${stylex.env.color.accent}, 0 8px 20px color-mix(in oklch, black 18%, transparent)`,
  },
  // A box Lean refuses: edged twice as thick in the danger, the warning on its header, so that it stands out by a glyph besides its color.
  refusedBox: {
    boxShadow: {
      default: `inset 0 0 0 2px ${stylex.env.color.danger}, 0 1px 2px color-mix(in oklch, black 14%, transparent), 0 6px 16px color-mix(in oklch, black 14%, transparent)`,
      ':hover': `inset 0 0 0 2px ${stylex.env.color.danger}, 0 2px 4px color-mix(in oklch, black 18%, transparent), 0 12px 28px color-mix(in oklch, black 22%, transparent)`,
    },
  },
  // A selected box Lean refuses: edged in the danger, ringed by the band of the accent that marks what is selected.
  selectedRefusedBox: {
    boxShadow: `inset 0 0 0 2px ${stylex.env.color.danger}, 0 0 0 2px ${stylex.env.color.ground}, 0 0 0 4px ${stylex.env.color.accent}, 0 8px 20px color-mix(in oklch, black 18%, transparent)`,
  },
  // The warning on the header of a box Lean refuses, in the danger.
  warning: {
    marginInlineStart: 'auto',
    color: stylex.env.color.danger,
  },
  // What Lean says of a box, under it, shown while the pointer is over the box or the box is selected, so that the message is read where the problem is; it takes no pointer.
  callout: {
    position: 'absolute',
    insetBlockStart: `calc(100% + ${stylex.env.space.one})`,
    insetInlineStart: 0,
    zIndex: 2,
    width: '100%',
    boxSizing: 'border-box',
    paddingBlock: stylex.env.space.half,
    paddingInline: stylex.env.space.one,
    borderRadius: stylex.env.space.half,
    backgroundColor: stylex.env.color.raised,
    boxShadow: `inset 3px 0 0 ${stylex.env.color.danger}, 0 6px 16px color-mix(in oklch, black 22%, transparent)`,
    color: stylex.env.color.danger,
    fontSize: stylex.env.fontSize.small,
    pointerEvents: 'none',
    visibility: {
      default: 'hidden',
      [stylex.when.ancestor(':hover')]: 'visible',
    },
  },
  shownCallout: {
    visibility: 'visible',
  },
  // The title of a box, cut short by an ellipsis where the box is too narrow for it, and the field it is renamed in, as wide as the room the title takes.
  boxTitle: {
    minWidth: 0,
    overflow: 'hidden',
    textOverflow: 'ellipsis',
  },
  renameField: {
    minWidth: 0,
    flexGrow: 1,
    paddingBlock: 0,
    paddingInline: stylex.env.space.half,
    borderWidth: 1,
    borderStyle: 'solid',
    borderColor: stylex.env.color.accent,
    borderRadius: stylex.env.space.half,
    backgroundColor: stylex.env.color.raised,
    color: stylex.env.color.text,
    fontFamily: 'inherit',
    fontSize: 'inherit',
    fontWeight: 'inherit',
    outline: 'none',
  },
  // The header of a box lies on the tint of its category, so that the box reads as of the category it was taken from in the palette. The tint is painted by the box itself, as high as the header, under the inset shadow that is its border, which a background of the header would cover.
  headerTint: (height: number) => ({
    backgroundImage: `linear-gradient(${category.tint}, ${category.tint})`,
    backgroundRepeat: 'no-repeat',
    backgroundSize: `100% ${height}px`,
  }),
  // The header is what a box is dragged by: the glyph of its category in its ink, and its title. A touch on it drags the box rather than scrolls the canvas, and dragging selects no text. A faint line, within its height, parts it from the ports.
  header: (height: number) => ({
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.one,
    boxSizing: 'border-box',
    height,
    borderBlockEndColor: `color-mix(in oklch, ${stylex.env.color.border} 50%, transparent)`,
    borderBlockEndStyle: 'solid',
    borderBlockEndWidth: 1,
    paddingInline: stylex.env.space.oneAndHalf,
    overflow: 'hidden',
    fontWeight: 600,
    whiteSpace: 'nowrap',
    cursor: 'grab',
    touchAction: 'none',
    userSelect: 'none',
  }),
  ports: {
    display: 'grid',
    gridTemplateColumns: 'minmax(0, 1fr) minmax(0, 1fr)',
  },
  side: {
    display: 'grid',
    alignContent: 'start',
  },
  // A port is a row of its side of the box: its handle, which lies on the edge of the box where its wires end, and its name beside the handle. The row is the whole target, so that the handle need not be hit exactly, and under the keyboard's focus a ring of the accent runs inside it.
  port: (height: number) => ({
    display: 'flex',
    alignItems: 'center',
    boxSizing: 'border-box',
    minWidth: 0,
    height,
    padding: 0,
    borderWidth: 0,
    backgroundColor: 'transparent',
    color: stylex.env.color.text,
    fontFamily: 'inherit',
    fontSize: stylex.env.fontSize.body,
    cursor: 'pointer',
    outlineColor: stylex.env.color.accent,
    outlineOffset: -2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
    transitionDuration: {
      default: '120ms',
      '@media (prefers-reduced-motion: reduce)': '0s',
    },
    transitionProperty: 'opacity',
  }),
  input: { flexDirection: 'row' },
  // A touch on an output port drags a wire rather than scrolls the canvas.
  output: { flexDirection: 'row-reverse', touchAction: 'none' },
  // The handle is the target of the port on the edge of the box, as large as WCAG 2.2 Target Size (Minimum) asks of a target whatever size its dot is drawn at, centred on the edge by a margin of half its size to either side, so that it takes no room in the row, and its centre lies where a line of the grid crosses the edge.
  handle: (size: number) => ({
    display: 'grid',
    flexShrink: 0,
    placeItems: 'center',
    width: size,
    height: size,
    marginInline: size / -2,
  }),
  // The dot of a handle stays round, the one round thing on the canvas, as it marks a point, the end of a wire, rather than an area as the square box does. Its fill, its edge and its glow are the port's to set. It grows while the pointer is over its port, but where the person asks for less motion.
  dot: (size: number) => ({
    boxSizing: 'border-box',
    width: size,
    height: size,
    borderRadius: '50%',
    backgroundColor: handle.fill,
    boxShadow: `inset 0 0 0 2px ${handle.ring}, 0 0 0 4px ${handle.halo}`,
    transform: {
      default: 'none',
      [stylex.when.ancestor(':hover', portMarker)]: 'scale(1.3)',
    },
    transitionDuration: {
      default: '120ms',
      '@media (prefers-reduced-motion: reduce)': '0s',
    },
    transitionProperty: 'transform',
  }),
  // A port that does not take the wire being drawn fades, so that the ports that do stand out.
  dimmed: {
    opacity: 0.35,
    cursor: 'not-allowed',
  },
  // A port at an end of the wire the pointer is over: its dot glows in the accent and grows, as the wire thickens.
  ended: {
    [handle.fill]: stylex.env.color.accent,
    [handle.ring]: stylex.env.color.accent,
    [handle.halo]: `color-mix(in oklch, ${stylex.env.color.accent} 30%, transparent)`,
  },
  // An input port Lean refuses with no wire into it, as one left free: its dot edged in the danger, glowing.
  faulty: {
    color: stylex.env.color.danger,
    [handle.ring]: stylex.env.color.danger,
    [handle.halo]: `color-mix(in oklch, ${stylex.env.color.danger} 30%, transparent)`,
  },
  name: {
    minWidth: 0,
    paddingInline: stylex.env.space.oneAndHalf,
    overflow: 'hidden',
    textOverflow: 'ellipsis',
    whiteSpace: 'nowrap',
  },
  // A port that answers a press: its handle fills under the pointer and under focus, and glows while it is pressed.
  live: {
    [handle.fill]: {
      default: stylex.env.color.raised,
      ':hover': stylex.env.color.accent,
      ':focus-visible': stylex.env.color.accent,
    },
    [handle.ring]: {
      default: stylex.env.color.border,
      ':hover': stylex.env.color.accent,
      ':focus-visible': stylex.env.color.accent,
    },
    [handle.halo]: {
      default: 'transparent',
      ':active': `color-mix(in oklch, ${stylex.env.color.accent} 30%, transparent)`,
    },
  },
  // A port with a wire: its handle is filled, as the end of the wire.
  wired: {
    [handle.fill]: {
      default: stylex.env.color.text,
      ':hover': stylex.env.color.accent,
      ':focus-visible': stylex.env.color.accent,
    },
    [handle.ring]: {
      default: stylex.env.color.text,
      ':hover': stylex.env.color.accent,
      ':focus-visible': stylex.env.color.accent,
    },
  },
  // The output port a wire is being drawn from: its handle filled with the accent and glowing, its name in the accent.
  drawn: {
    color: stylex.env.color.accent,
    fontWeight: 700,
    [handle.fill]: stylex.env.color.accent,
    [handle.ring]: stylex.env.color.accent,
    [handle.halo]: `color-mix(in oklch, ${stylex.env.color.accent} 30%, transparent)`,
  },
  // An input port the wire being drawn can enter: its handle edged with the accent and glowing, and filled under the pointer and under focus, its name in the accent.
  offered: {
    color: stylex.env.color.accent,
    fontWeight: 700,
    [handle.fill]: {
      default: stylex.env.color.raised,
      ':hover': stylex.env.color.accent,
      ':focus-visible': stylex.env.color.accent,
    },
    [handle.ring]: stylex.env.color.accent,
    [handle.halo]: `color-mix(in oklch, ${stylex.env.color.accent} 30%, transparent)`,
  },
  // The input port a dragged wire is over and would enter: its handle filled, as under a pointer, which the port never feels while the output port holds the pointer.
  aimed: {
    [handle.fill]: stylex.env.color.accent,
  },
  // An input port a click does nothing to: while no wire is being drawn, or while one is drawn that it does not take.
  idlePort: {
    cursor: 'default',
  },
  // A port no wire ends at, on either side: its name quieter, as its dot is hollow, so that the names of the ports read alike on both sides and quieter only where nothing is wired.
  unwired: {
    color: stylex.env.color.mutedText,
  },
  field: {
    display: 'grid',
    gap: stylex.env.space.half,
    marginBlockStart: stylex.env.space.oneAndHalf,
  },
  // A field is sunk into its panel, on the ground, the level below it, edged by the border, with a ring of the accent under the keyboard's focus, as a button has.
  control: {
    boxSizing: 'border-box',
    width: '100%',
    paddingBlock: stylex.env.space.half,
    paddingInline: stylex.env.space.one,
    borderWidth: 1,
    borderStyle: 'solid',
    borderColor: stylex.env.color.border,
    borderRadius: stylex.env.space.one,
    backgroundColor: stylex.env.color.ground,
    color: stylex.env.color.text,
    fontFamily: 'inherit',
    fontSize: 'inherit',
    lineHeight: 'inherit',
    outlineColor: stylex.env.color.accent,
    outlineOffset: 2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  // The deletion of the selected box or wire stands apart from what is above it.
  action: {
    marginBlockStart: stylex.env.space.oneAndHalf,
  },
  // The lists of every box and every wire, an item to a line, close together.
  entities: {
    display: 'grid',
    gap: 2,
    marginBlockStart: stylex.env.space.one,
    marginBlockEnd: 0,
    padding: 0,
    listStyleType: 'none',
  },
  // An item of a list is a button the width of the panel with rounded corners, flat on the panel and washed under the pointer, its name read from the start, a line of it the height WCAG 2.2 Target Size (Minimum) asks of a target at the least.
  entity: {
    boxSizing: 'border-box',
    width: '100%',
    minHeight: 24,
    paddingBlock: stylex.env.space.half,
    paddingInline: stylex.env.space.one,
    borderWidth: 0,
    borderRadius: stylex.env.space.one,
    backgroundColor: { default: 'transparent', ':hover': stylex.env.color.wash },
    boxShadow: 'none',
    color: stylex.env.color.text,
    fontFamily: 'inherit',
    fontSize: stylex.env.fontSize.small,
    lineHeight: 'inherit',
    textAlign: 'start',
    cursor: 'pointer',
    outlineColor: stylex.env.color.accent,
    outlineOffset: -2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  // The item of what is selected: on the tint, bold, and marked by a bar of the accent at its start, as the canvas edges what is selected in the accent.
  currentEntity: {
    backgroundColor: { default: stylex.env.color.tint, ':hover': stylex.env.color.tint },
    boxShadow: `inset 3px 0 0 ${stylex.env.color.accent}`,
    fontWeight: 600,
  },
  file: {
    marginBlockStart: stylex.env.space.three,
  },
  copy: {
    display: 'flex',
    flexWrap: 'wrap',
    gap: stylex.env.space.one,
    alignItems: 'center',
    marginBlockStart: stylex.env.space.one,
    fontSize: stylex.env.fontSize.small,
  },
  // The text of the design file as it is written, every line whole: a line longer than the panel scrolls rather than break within a name or a number, and a file longer than the block scrolls within it.
  json: {
    maxBlockSize: '24rem',
    marginBlock: stylex.env.space.one,
    padding: stylex.env.space.oneAndHalf,
    overflow: 'auto',
    borderRadius: stylex.env.space.one,
    backgroundColor: stylex.env.color.ground,
    fontFamily: 'ui-monospace, monospace',
    fontSize: stylex.env.fontSize.small,
    whiteSpace: 'pre',
    tabSize: 2,
  },
  // The texts of Lean and Effect stand apart from the fields above them.
  source: {
    marginBlockStart: stylex.env.space.two,
  },
  // A text of Lean or Effect as it is written, every line whole, on the ground with rounded corners, as the design file is: a line longer than the panel scrolls rather than break within a name, and a text longer than the block scrolls within it.
  code: {
    maxBlockSize: '16rem',
    marginBlock: stylex.env.space.one,
    padding: stylex.env.space.oneAndHalf,
    overflow: 'auto',
    borderRadius: stylex.env.space.one,
    backgroundColor: stylex.env.color.ground,
    fontFamily: 'ui-monospace, monospace',
    fontSize: stylex.env.fontSize.small,
    whiteSpace: 'pre',
    tabSize: 2,
  },
});

/** The colors of every group of the palette, set on its card, on a tile and on a box of its category for what lies in them to read: the neutral colors of the editor for the pinned group, whose tiles each take the colors of their own category, and the three colors of its hue for every category. */
const groupColors = stylex.create({
  pinned: {
    [category.surface]: stylex.env.color.wash,
    [category.tint]: stylex.env.color.tint,
    [category.ink]: stylex.env.color.accent,
  },
  machines: {
    [category.surface]: stylex.env.color.machinesSurface,
    [category.tint]: stylex.env.color.machinesTint,
    [category.ink]: stylex.env.color.machinesInk,
  },
  transformations: {
    [category.surface]: stylex.env.color.transformationsSurface,
    [category.tint]: stylex.env.color.transformationsTint,
    [category.ink]: stylex.env.color.transformationsInk,
  },
  compositions: {
    [category.surface]: stylex.env.color.compositionsSurface,
    [category.tint]: stylex.env.color.compositionsTint,
    [category.ink]: stylex.env.color.compositionsInk,
  },
  runs: {
    [category.surface]: stylex.env.color.runsSurface,
    [category.tint]: stylex.env.color.runsTint,
    [category.ink]: stylex.env.color.runsInk,
  },
  signals: {
    [category.surface]: stylex.env.color.signalsSurface,
    [category.tint]: stylex.env.color.signalsTint,
    [category.ink]: stylex.env.color.signalsInk,
  },
});

/** A glyph of `src/Glyph.ts`, drawn on a square of sixteen, for the eye alone, as the words beside it or the label of its control say the same. */
const icon = EditorDef.fragment((h, paths: ReadonlyArray<string>, style?: Style) =>
  styled(
    h.svg.attrs({ viewBox: '0 0 16 16', width: '16', height: '16', 'aria-hidden': 'true' }),
    styles.icon,
    style,
  ).children(paths.map((path, index) => h.path.key(`${index}`).attr('d', path))),
);

/** The item of the palette of a key, a group or a row, named so that the keys of the list move focus to it. */
export const paletteItem = (key: string) => Html.ref(`palette:${key}`, 'button');

/** The label of a group of the palette of a key, named as a row is, by the same name, as the keys of the list move focus to either. */
export const paletteGroup = (key: string) => Html.ref(`palette:${key}`, 'summary');

/** The keys the list of the palette hears, besides a letter or a digit, which goes to a row by its title. */
const listKeys = ['ArrowDown', 'ArrowUp', 'ArrowLeft', 'ArrowRight', 'Home', 'End'];

/** A title with the part of it a search matches marked, the first one, in any case; the title as it is where the search is empty or matches no part of it. */
const marked = EditorDef.fragment((h, title: string, search: string) => {
  const query = search.trim().toLowerCase();
  const start = query === '' ? -1 : title.toLowerCase().indexOf(query);
  return start < 0
    ? [title]
    : [
        title.slice(0, start),
        styled(h.mark, styles.match).children(title.slice(start, start + query.length)),
        title.slice(start + query.length),
      ];
});

/**
 * The palette, named by its label alone, as its search and its list show what it is: a search, and one list of the primitives in groups, first those the person pinned, while there are any, and then every category, in the order a design flows, each group opened and closed by its label.
 *
 * A row shows the glyph of its primitive, on the tint of its category, as the header of a box of it does, and its title. A click on a row, or Enter, places a box of the primitive in the middle of the view; a drag from it carries the box onto the canvas, where it follows the pointer as a box moved does and is placed where the pointer is released. While the pointer rests on a row, or the keyboard's focus is on it, a card beside the palette says what the primitive makes and what its ports are, and a pin at the end of the row pins it to the first group. A search shows only the primitives whose title or category holds it, every group open, the part it matches marked.
 *
 * The list is one stop of the order of focus, which its keys move within. The palette is as wide as the person drags its edge, and folds to a rail of glyphs by its button or by Command-B or Control-B.
 */
const palette = EditorDef.fragment((h, model: EditorModel) => {
  const query = model.search.trim();
  const groups = groupsOf(model);
  const active = activeOf(model);
  return styled(
    h.aside.attr('aria-label', 'Palette'),
    styles.panel,
    styles.palette,
    model.rail && styles.rail,
  ).children(
    styled(h.div, styles.paletteBar).children(
      model.rail
        ? []
        : [
            Field(h, {
              key: 'search',
              view: (field) =>
                styled(field.root(h.div), styles.search).children(
                  styled(field.label(h.label), styles.unseen).children('Search'),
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
                    styles.control,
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
          ],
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
    query !== '' && groups.length === 0
      ? [styled(h.p.key('no-match'), styles.empty).children(`No primitive matches “${query}”.`)]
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
                styled(h.span, styles.groupTitle, model.rail && styles.unseen).children(title),
                icon(h, Glyph.controls.chevron, [
                  styles.chevron,
                  open && styles.chevronOpen,
                  model.rail && styles.unseen,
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
                        styled(h.span, styles.badge).children(
                          icon(h, Glyph.ofPrimitive(primitive)),
                        ),
                        styled(h.span, styles.tileTitle, model.rail && styles.unseen).children(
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
                        model.placing !== null && styles.unseen,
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
            styles.edge,
            model.resizing !== null && styles.edgeActive,
          ),
        ],
    // The reading of the session the browser keeps, a component of its own, which tells the editor what it read and says where the browser keeps nothing.
    Session(h, {
      key: 'session',
      props: {},
      onEmit: { RestoredSession: ({ kept }) => EditorMessage.RestoredSession(kept) },
    }),
  );
});

/** A box of a design with the primitive it is of. */
type Placed = { readonly box: Design.Box; readonly primitive: Palette.Primitive };

/** A box of a design with the primitive it is of, with the ports and the parameters the design places it with, `Palette.ofBox`; a box whose primitive the palette does not offer, as in a design file written for a later theory, is shown by the name of the primitive, with no ports. */
const placedOf =
  (design: Design.Design) =>
  (box: Design.Box): Placed => ({
    box,
    primitive: Option.getOrElse(
      Palette.ofBox(design.boxes, box.primitive),
      (): Palette.Primitive => ({
        name: box.primitive,
        declaration: box.primitive,
        title: box.primitive,
        description: '',
        typeParameters: [],
        inputs: [],
        outputs: [],
        parameters: [],
        leaf: false,
        source: { lean: '', effect: '' },
      }),
    ),
  });

/** Writes the type of a port of a box as the types of the design solve it: in the type parameters of the box, each as the wires of the design bind it. */
const typeTextOf = (
  substitution: Typing.Substitution,
  box: Design.Box,
  primitive: Palette.Primitive,
  port: Palette.Port,
) => Typing.format(Typing.apply(substitution, Typing.rename(box.id, primitive, port.type)));

/** The name a box of an id goes by among the boxes of the design, as `boxName` gives it; an id no box has goes by itself. */
const nameOf = (placed: ReadonlyArray<Placed>, id: string): string =>
  Option.match(
    Array.findFirst(placed, ({ box }) => box.id === id),
    { onNone: () => id, onSome: ({ box }) => boxName(box) },
  );

/** The name a wire goes by where a person reads it: the box it leaves, the box it enters and the input port it enters, as `Series 1 → Map input 2: machine`; and the output port it leaves too, when the box it leaves has more than one. */
const wireNameOf = (placed: ReadonlyArray<Placed>, wire: Design.Wire) =>
  `${nameOf(placed, wire.from.box)}${placed.some(({ box, primitive }) => box.id === wire.from.box && primitive.outputs.length > 1) ? `: ${wire.from.port}` : ''} → ${nameOf(placed, wire.to.box)}: ${wire.to.port}`;

/** Says why a wire was refused, by the ports it would join of the boxes of a design, and the two types that do not unify or the loop through no delay it would close, as the canvas announces it, a notification shows it and the inspector says it. */
export const refusalOf = (design: Design.Design, refusal: Typing.Refusal) =>
  `Refused the wire from ${refusal.wire.from.port} of ${nameOf(design.boxes.map(placedOf(design)), refusal.wire.from.box)} into ${refusal.wire.to.port} of ${nameOf(design.boxes.map(placedOf(design)), refusal.wire.to.box)}: ${refusal._tag === 'Mismatch' ? `the output gives ${Typing.format(refusal.from)}, and the input takes ${Typing.format(refusal.to)}.` : 'it closes a loop through no delay, where a value would wait on itself.'}`;

/** Says how the last check of the design stands, as the status of the canvas announces it: checking or running, accepted, and run where it was, refused with the count of the refusals, failed with the reason, or changed since; nothing while the design was never checked. */
const checkStatusOf = (model: EditorModel): Option.Option<string> =>
  model.check === null
    ? Option.none()
    : model.check._tag === 'Checking'
      ? Option.some(model.check.run ? 'Running the design.' : 'Checking the design with Lean.')
      : isStale(model)
        ? Option.some('Changed since the last check.')
        : model.check._tag === 'Failed'
          ? Option.some(`The check failed: ${model.check.reason}`)
          : model.check.diagnostics.accepted
            ? Option.some(
                model.check.outputs === null
                  ? 'Lean accepts the design.'
                  : 'Lean accepts the design, and its program ran.',
              )
            : Option.some(
                `Lean refuses the design: ${model.check.diagnostics.refusals.length} ${model.check.diagnostics.refusals.length === 1 ? 'refusal' : 'refusals'}.`,
              );

/** The term of a box as the last check of the design gave it; or why there is none to show: the design was never checked, is being checked, changed since, or its check failed, or Lean gave the box no term. */
const checkedTermOf = (model: EditorModel, id: string): Result.Result<Diagnostics.Term, string> =>
  model.check === null
    ? Result.fail('Not checked yet.')
    : model.check._tag === 'Checking'
      ? Result.fail('Checking the design with Lean.')
      : isStale(model)
        ? Result.fail('Changed since the last check.')
        : model.check._tag === 'Failed'
          ? Result.fail('The last check failed.')
          : Result.fromOption(
              Record.get(model.check.diagnostics.terms, id),
              () => 'Lean gave this box no term.',
            );

/** The first elements the stream of a box gave as the last run of the design took them, if the design was run and has not changed since in a way Lean reads, and the box is a stream. */
const outputsOf = (model: EditorModel, id: string): Option.Option<ReadonlyArray<string>> =>
  model.check?._tag === 'Checked' && !isStale(model) && model.check.outputs !== null
    ? Record.get(model.check.outputs, id)
    : Option.none();

/** The keys of the controls of the canvas, written as macOS writes them, which the titles of the controls and the items of the menus show beside what they do. */
const keysOf = {
  run: '⌘↵',
  check: '⇧⌘↵',
  undo: '⌘Z',
  redo: '⇧⌘Z',
  zoomIn: '⌘+',
  zoomOut: '⌘−',
  actual: '⌘0',
  fit: '⇧1',
  selection: '⇧2',
  duplicate: '⌘D',
  paste: '⌘V',
  delete: '⌫',
};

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
}

/** The items of a menu, each a button that makes its choice, its words at its start and its keys at its end, one item focused at a time by the arrow keys, named by the refs of the menu of the file or of a menu over the canvas. */
const menuItems = EditorDef.fragment((h, items: ReadonlyArray<Item>, file: boolean) =>
  items.map((item, index) =>
    styled(
      h.button
        .key(item.label)
        .ref(file ? fileItem(index) : menuItem(index))
        .attrs({
          type: 'button',
          role: 'menuitem',
          'aria-disabled': item.disabled === true ? 'true' : undefined,
        })
        .on('click', item.message)
        .on('keydown', ({ key }) => menuKeys(index, items.length, file)(key), {
          preventDefault: true,
        }),
      styles.menuItem,
      item.danger === true && styles.menuDanger,
      item.disabled === true && styles.inert,
    ).children(
      h.span.children(item.label),
      item.keys === '' ? [] : [styled(h.kbd, styles.keys).children(item.keys)],
    ),
  ),
);

/** A menu over the canvas: its items; it hears its own presses and clicks, which reach the canvas no further. */
const menu = EditorDef.fragment((h, label: string, items: ReadonlyArray<Item>, style: Style) =>
  styled(h.div.attrs({ role: 'menu', 'aria-label': label }), styles.menu, style)
    .on('pointerdown', () => undefined)
    .on('click', () => undefined)
    .on('dblclick', () => undefined)
    .on('contextmenu', () => undefined, { preventDefault: true })
    .children(menuItems(h, items, false)),
);

/**
 * The menu of the design file: open a file, save, copy as JSON, view JSON, the sheet of the keys, and the theme, the switch of the color scheme, a component of its own whose tick marks the scheme chosen. It lies under its button, at the end of the header of the inspector, or of the chip of the file on the canvas while the inspector is folded, anchored to it by CSS anchor positioning. It is laid out while closed, unseen, so that the switch it holds keeps setting the scheme on the document.
 */
const fileMenu = EditorDef.fragment((h, model: EditorModel) =>
  styled(
    h.div.attrs({ role: 'menu', 'aria-label': 'File' }),
    styles.menu,
    styles.fileMenu,
    !model.fileMenu && styles.closedMenu,
  )
    .style({ positionAnchor: '--file' })
    .on('pointerdown', () => undefined)
    .on('click', () => undefined)
    .on('dblclick', () => undefined)
    .children(
      menuItems(
        h,
        [
          { label: 'Open…', keys: '⌘O', message: EditorMessage.ChoseFileItem({ item: 'open' }) },
          { label: 'Save', keys: '⌘S', message: EditorMessage.ChoseFileItem({ item: 'save' }) },
          {
            label: 'Copy as JSON',
            keys: '',
            message: EditorMessage.ChoseFileItem({ item: 'copy' }),
          },
          { label: 'View JSON', keys: '', message: EditorMessage.ChoseFileItem({ item: 'json' }) },
          {
            label: 'Keyboard shortcuts',
            keys: '?',
            message: EditorMessage.ChoseFileItem({ item: 'shortcuts' }),
          },
        ],
        true,
      ),
      Scheme(h, {
        key: 'scheme',
        props: {},
        onEmit: { ChoseScheme: () => EditorMessage.ChoseTheme() },
      }),
    ),
);

/** The button of the menu of the design file, the anchor the menu lies under. */
const fileMenuButton = EditorDef.fragment((h, model: EditorModel) =>
  styled(
    Button(h, { element: h.button.key('menu'), onPress: EditorMessage.ClickedFileMenu() })
      .attrs({
        'aria-label': 'File',
        'aria-haspopup': 'menu',
        'aria-expanded': model.fileMenu ? 'true' : 'false',
        title: 'File and theme',
      })
      .style({ anchorName: '--file' }),
    styles.button,
    styles.square,
    styles.flat,
  ).children(icon(h, Glyph.controls.more)),
);

/** The cluster of the navigation at the bottom left of the canvas: undo and redo, the zoom out, the zoom level, which opens the menu of the zoom levels above it, the zoom in, and the fit of the view to every box, each with its keys in its title. On a canvas narrower than `Geometry.compactCanvasWidth`, where it would meet the actions, it keeps the zoom level and the fit alone, undo, redo and the steps of the zoom left to their keys. */
const navigation = EditorDef.fragment((h, model: EditorModel) => {
  const compact = model.panel !== null && model.panel.width < Geometry.compactCanvasWidth;
  return styled(h.div.attrs({ role: 'group', 'aria-label': 'Navigation' }), styles.cluster)
    .on('pointerdown', () => undefined)
    .on('click', () => undefined)
    .on('dblclick', () => undefined)
    .on('contextmenu', () => undefined)
    .on('keydown', () => undefined)
    .children(
      compact
        ? []
        : (
            [
              [
                'Undo',
                keysOf.undo,
                Glyph.controls.undo,
                model.history.past.length === 0,
                EditorMessage.PressedUndo(),
              ],
              [
                'Redo',
                keysOf.redo,
                Glyph.controls.redo,
                model.history.future.length === 0,
                EditorMessage.PressedRedo(),
              ],
            ] as const
          ).map(([label, keys, glyph, disabled, message]) =>
            styled(
              Button(h, {
                element: h.button.key(label),
                props: { disabled, focusableWhenDisabled: true },
                onPress: message,
              }).attrs({ 'aria-label': label, title: `${label} (${keys})` }),
              styles.button,
              styles.square,
              styles.flat,
              disabled && styles.inert,
            ).children(icon(h, glyph)),
          ),
      compact
        ? []
        : [
            styled(h.span.key('divider').attr('aria-hidden', 'true'), styles.divider),
            styled(
              Button(h, {
                element: h.button.key('zoom-out'),
                props: {
                  disabled: model.view.zoom <= Geometry.minimumZoom,
                  focusableWhenDisabled: true,
                },
                onPress: EditorMessage.ClickedZoom({ direction: 'out' }),
              }).attrs({ 'aria-label': 'Zoom out', title: `Zoom out (${keysOf.zoomOut})` }),
              styles.button,
              styles.square,
              styles.flat,
            ).children(icon(h, Glyph.controls.zoomOut)),
          ],
      styled(
        Button(h, {
          element: h.button.key('level'),
          onPress: EditorMessage.ClickedZoomLevel(),
        }).attrs({
          'aria-label': `Zoom ${Math.round(model.view.zoom * 100)}%`,
          'aria-haspopup': 'menu',
          'aria-expanded': model.zoomMenu ? 'true' : 'false',
          title: 'Zoom levels',
        }),
        styles.button,
        styles.square,
        styles.flat,
        styles.level,
      ).children(`${Math.round(model.view.zoom * 100)}%`),
      compact
        ? []
        : [
            styled(
              Button(h, {
                element: h.button.key('zoom-in'),
                props: {
                  disabled: model.view.zoom >= Geometry.maximumZoom,
                  focusableWhenDisabled: true,
                },
                onPress: EditorMessage.ClickedZoom({ direction: 'in' }),
              }).attrs({ 'aria-label': 'Zoom in', title: `Zoom in (${keysOf.zoomIn})` }),
              styles.button,
              styles.square,
              styles.flat,
            ).children(icon(h, Glyph.controls.zoomIn)),
          ],
      styled(
        Button(h, {
          element: h.button.key('fit'),
          props: { disabled: model.design.boxes.length === 0, focusableWhenDisabled: true },
          onPress: EditorMessage.ChoseZoom({ choice: 'fit' }),
        }).attrs({ 'aria-label': 'Fit to view', title: `Fit to view (${keysOf.fit})` }),
        styles.button,
        styles.square,
        styles.flat,
        model.design.boxes.length === 0 && styles.inert,
      ).children(icon(h, Glyph.controls.fit)),
      model.zoomMenu
        ? [
            menu(
              h,
              'Zoom levels',
              [
                {
                  label: 'Zoom to fit',
                  keys: keysOf.fit,
                  message: EditorMessage.ChoseZoom({ choice: 'fit' }),
                },
                {
                  label: 'Zoom to selection',
                  keys: keysOf.selection,
                  message: EditorMessage.ChoseZoom({ choice: 'selection' }),
                  disabled: selectedBoxesOf(model).length === 0,
                },
                { label: '50%', keys: '', message: EditorMessage.ChoseZoom({ choice: 0.5 }) },
                {
                  label: '100%',
                  keys: keysOf.actual,
                  message: EditorMessage.ChoseZoom({ choice: 1 }),
                },
                { label: '200%', keys: '', message: EditorMessage.ChoseZoom({ choice: 2 }) },
              ],
              styles.above,
            ),
          ]
        : [],
    );
});

/**
 * The chip of the check, which says how the last check of the design stands and is its one control. A check of a typical design takes Lean about two seconds once it is warm and ten as it starts, far more than a check after every change could take without lagging the person, so the check runs only when asked, and the chip keeps its last result: Check while the design was never checked; the work going on while it is checked; No problems where Lean accepts it; the count of the problems where Lean refuses it, in the danger with the warning, which steps through them; and Check failed where no answer came. Where the design changed since that result, the chip keeps saying it, with a dot that marks it as of an earlier design, and checks again.
 */
const checkChip = EditorDef.fragment((h, model: EditorModel) => {
  const stale = isStale(model);
  const again = `Check again (${keysOf.check})`;
  const changed = 'The design changed since this result.';
  const [label, glyph, title, message, problem] =
    model.check?._tag === 'Checking'
      ? (['Checking…', null, 'Lean is checking the design', null, false] as const)
      : model.check?._tag === 'Checked' && model.check.diagnostics.refusals.length > 0
        ? ([
            `${model.check.diagnostics.refusals.length} ${model.check.diagnostics.refusals.length === 1 ? 'problem' : 'problems'}`,
            Glyph.controls.warning,
            stale ? `${changed} ${again}` : 'Step to the next problem',
            stale ? EditorMessage.ClickedCheck() : EditorMessage.ClickedProblems(),
            true,
          ] as const)
        : model.check?._tag === 'Checked'
          ? ([
              'No problems',
              Glyph.controls.check,
              stale ? `${changed} ${again}` : `Lean accepts the design. ${again}`,
              EditorMessage.ClickedCheck(),
              false,
            ] as const)
          : model.check?._tag === 'Failed'
            ? ([
                'Check failed',
                Glyph.controls.warning,
                `${model.check.reason} ${again}`,
                EditorMessage.ClickedCheck(),
                true,
              ] as const)
            : ([
                'Check',
                Glyph.controls.check,
                `Check the design with Lean (${keysOf.check})`,
                EditorMessage.ClickedCheck(),
                false,
              ] as const);
  return styled(
    Button(h, {
      props: { disabled: message === null, focusableWhenDisabled: true },
      onPress: message ?? EditorMessage.ClickedCheck(),
    }).attrs({ title, 'aria-keyshortcuts': 'Shift+Meta+Enter Shift+Control+Enter' }),
    styles.button,
    styles.square,
    styles.chip,
    styles.snug,
    problem && styles.chipProblem,
  ).children(
    glyph === null ? styled(h.span.attr('aria-hidden', 'true'), styles.spinner) : icon(h, glyph),
    label,
    stale && model.check?._tag !== 'Checking'
      ? [
          styled(
            h.span.key('changed').attrs({ role: 'img', 'aria-label': changed }),
            styles.staleDot,
          ),
        ]
      : [],
  );
});

/** The quick search on the canvas, where it was opened: a field that searches the primitives as the palette does, and under it the primitives it shows, each placed where the search was opened by a click or by Enter on it; where a wire was released there, only those that take the wire, each with the port it would enter. It hears its own presses and clicks, which reach the canvas no further. */
const quickSearch = EditorDef.fragment(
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
            styles.control,
          ),
          options.length === 0
            ? styled(h.p, styles.empty).children(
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
                      styled(h.span, styles.badge).children(icon(h, Glyph.ofPrimitive(primitive))),
                      styled(h.span, styles.tileTitle).children(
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

/** The context menu, where it was asked for: of a box, its renaming, its duplicate, the removal of its wires and its deletion, with every box selected with it; of a wire, its deletion; of the canvas, a primitive added there, the boxes copied last pasted there, and the view fitted to every box. */
const contextMenu = EditorDef.fragment(
  (
    h,
    model: EditorModel,
    cardAt: (point: Design.Position, width: number) => { x: number; y: number },
  ) => {
    const open = model.menu;
    if (open === null) return [];
    const at = cardAt(open.at, 208);
    const count = open.target?._tag === 'Box' ? selectedBoxesOf(model).length : 1;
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

/** A press of a pointer on the canvas as the message that pans or drags a marquee, from what the browser says of the press. */
const pressOf = ({
  button,
  pointerId,
  pointerType,
  shift,
  x,
  y,
}: {
  readonly button: number;
  readonly pointerId: number;
  readonly pointerType: string;
  readonly shift: boolean;
  readonly x: number;
  readonly y: number;
}) =>
  EditorMessage.PressedCanvas({
    pointer: pointerId,
    x,
    y,
    button,
    touch: pointerType === 'touch',
    shift,
  });

/** A port of a box, its handle on the edge of the box where its wires end and its name beside the handle, for the boxes the canvas holds and for the box a drag from the palette carries. */
const portRow = EditorDef.fragment((h, name: string, labelled: boolean) => [
  styled(h.span.attr('aria-hidden', 'true'), styles.handle(Geometry.portTarget)).children(
    styled(h.span, styles.dot(Geometry.handleSize)),
  ),
  styled(h.span, labelled ? styles.name : styles.unseen).children(name),
]);

/**
 * The canvas: the wires, drawn under the boxes, every box with its header and its ports, and over them the guides of a drag, the marquee, what the canvas says while it holds no box, the quick search and the context menu where they were opened, the notifications in its top right corner, and the two clusters of controls along its bottom, the navigation and the actions.
 *
 * The panel takes focus, so that the arrow keys pan the view and Tab steps through the boxes, and holds the pointer that presses it where no box lies, so that a marquee or a pan follows the pointer wherever it goes; a double click there opens the quick search, and a right click the context menu. Every cluster and every card over the canvas hears its own presses, clicks and keys, so that none of them reaches the canvas.
 */
const stage = EditorDef.fragment((h, model: EditorModel) => {
  const placed = model.design.boxes.map(placedOf(model.design));
  // The place of every box, which every wire goes around.
  const obstacles = model.design.boxes.map(boundsOfBox);
  const source = sourceOf(model);
  const aimed = aimedOf(model);
  const rejected = rejectedOf(model);
  // The types of the design as its wires solve them; a design whose types do not unify, as one read from a file may be, solves none, and its ports show their own types.
  const substitution = Result.getOrElse(Typing.solve(model.design), () =>
    HashMap.empty<string, Palette.Type>(),
  );
  // What Lean refuses of the design as it stands; none while it was never checked or changed since.
  const refusals = problemsOf(model);
  // The boxes selected, and those a marquee being dragged touches, which are highlighted as selected ones are.
  const selected = [...selectedBoxesOf(model), ...marqueedOf(model)];
  // The input ports that take the wire being drawn, by the box and the name of the port.
  const offered =
    source === null
      ? []
      : placed.flatMap(({ box, primitive }) =>
          primitive.inputs
            .filter((port) => takes(model.design, source, { box: box.id, port: port.name }))
            .map((port) => `${box.id}:${port.name}`),
        );
  // Where a point of the canvas lies in the panel, through the view.
  const onPanel = (point: Design.Position) => ({
    x: point.x * model.view.zoom + model.view.x,
    y: point.y * model.view.zoom + model.view.y,
  });
  // Where a card of a width opened at a point of the canvas lies in the panel, kept within the panel by the margin of the clusters, while the browser has given the size of the panel.
  const cardAt = (point: Design.Position, width: number) => {
    const at = onPanel(point);
    const room = model.panel?.width ?? Infinity;
    return {
      x: Math.max(Math.min(at.x, room - width - Geometry.floatMargin), Geometry.floatMargin),
      y: Math.max(at.y, Geometry.floatMargin),
    };
  };
  // Where the wire a drag draws ends: at the input port it snaps to, which it would enter, or else at the pointer.
  const end = Option.getOrUndefined(
    Option.orElse(
      Option.flatMap(aimed, (to) =>
        Option.map(
          Array.findFirst(placed, (target) => target.box.id === to.box),
          (target) =>
            Geometry.inputAnchor(
              target.box.position,
              Math.max(
                target.primitive.inputs.findIndex((port) => port.name === to.port),
                0,
              ),
            ),
        ),
      ),
      () => pointerOf(model),
    ),
  );
  // How far apart the dots of the grid lie on the screen: a step of the grid at the zoom of the view, times the fewest doublings, none at most zooms, that keep them at the closest spacing or farther, so that every dot drawn lies where lines of the grid cross; and how much of each dot is drawn, less the further the view zooms out.
  const spacing =
    Geometry.gridStep *
    model.view.zoom *
    2 **
      Math.max(
        Math.ceil(Math.log2(Geometry.minimumDotSpacing / (Geometry.gridStep * model.view.zoom))),
        0,
      );
  const share = Math.min(
    Math.max(
      (model.view.zoom - Geometry.gridFadeZooms.none) /
        (Geometry.gridFadeZooms.full - Geometry.gridFadeZooms.none),
      0,
    ),
    1,
  );
  const checking = model.check?._tag === 'Checking';
  const running = model.check?._tag === 'Checking' && model.check.run;
  // The wire the pointer rests on, on the canvas or on its row of the outline, which thickens and whose ends glow.
  const hovered =
    model.hoveredWire ?? (model.highlighted?._tag === 'Wire' ? model.highlighted.to : null);
  return (
    styled(
      h.section.ref(canvas).attrs({ 'aria-label': 'Canvas', tabindex: '0' }),
      styles.stage,
      styles.grid(spacing, model.view.x, model.view.y, `${share * 100}%`),
      model.gliding && styles.glidingGrid,
      model.panning !== null && styles.panning,
      model.placing !== null && model.dragged && styles.accepting,
    )
      .on('click', EditorMessage.ClickedCanvas())
      .on('dblclick', ({ x, y }) => EditorMessage.DoubleClickedCanvas({ x, y }))
      .on('contextmenu', ({ x, y }) => EditorMessage.OpenedMenu({ x, y, target: null }), {
        preventDefault: true,
      })
      .on(
        'pointerdown',
        (press) => (press.button === 0 || press.button === 1 ? pressOf(press) : undefined),
        { capturePointer: true },
      )
      .on('pointermove', ({ pointerId, x, y }) =>
        model.panning !== null || model.marquee !== null
          ? EditorMessage.MovedCanvas({ pointer: pointerId, x, y })
          : EditorMessage.MovedOverCanvas({ x, y }),
      )
      .on('pointerup', ({ pointerId }) =>
        model.panning === null && model.marquee === null
          ? undefined
          : EditorMessage.ReleasedCanvas({ pointer: pointerId }),
      )
      .on('pointercancel', ({ pointerId }) =>
        model.panning === null && model.marquee === null
          ? undefined
          : EditorMessage.CancelledCanvas({ pointer: pointerId }),
      )
      .on('mouseleave', EditorMessage.LeftCanvas())
      // The arrows pan the view; Tab steps through the boxes, but Shift and Tab with nothing selected leaves the canvas, as focus would; the key of the context menu, or Shift and F10, opens it.
      .on(
        'keydown',
        ({ key, shift }) =>
          Schema.is(Arrow)(key)
            ? EditorMessage.PressedCanvasArrow({ key })
            : key === 'Tab' && !(shift && model.selected === null)
              ? EditorMessage.PressedCanvasTab({ shift })
              : key === 'ContextMenu' || (key === 'F10' && shift)
                ? EditorMessage.PressedMenuKey()
                : undefined,
        { preventDefault: true },
      )
      .children(
        // The status says what wire is being drawn, else why the last wire was refused, else how the last check of the design stands, read aloud and not seen, as the canvas, the chip of the check and the notifications show the same.
        styled(h.p.attr('role', 'status'), styles.unseen).children(
          source !== null
            ? `Drawing a wire from ${source.port} of ${nameOf(placed, source.box)}. Choose an input port of another box, or press Escape.`
            : model.refused !== null
              ? refusalOf(model.design, model.refused)
              : Option.getOrElse(checkStatusOf(model), () => ''),
        ),
        styled(
          h.div,
          styles.canvas(model.view.x, model.view.y, model.view.zoom),
          model.gliding && styles.gliding,
        ).children(
          // The wires are drawn for the eye and the pointer alone: the ports and the inspector say the same in words, and the inspector selects a wire by the keyboard. The drawing is a pixel at the origin, in CSS pixels of the canvas, its paths overflowing it.
          styled(
            h.svg.attrs({
              width: '1',
              height: '1',
              'aria-hidden': 'true',
            }),
            styles.wires,
          ).children(
            model.design.wires.flatMap((wire) => {
              const from = placed.find(({ box }) => box.id === wire.from.box);
              const to = placed.find(({ box }) => box.id === wire.to.box);
              if (from === undefined || to === undefined) return [];
              const path = Geometry.wirePath(
                Geometry.wireRoute(
                  Geometry.outputAnchor(
                    from.box.position,
                    Math.max(
                      from.primitive.outputs.findIndex((port) => port.name === wire.from.port),
                      0,
                    ),
                  ),
                  Geometry.inputAnchor(
                    to.box.position,
                    Math.max(
                      to.primitive.inputs.findIndex((port) => port.name === wire.to.port),
                      0,
                    ),
                  ),
                  obstacles,
                ),
              );
              const key = `${wire.to.box}:${wire.to.port}`;
              // The band of the ground under the wire, which parts it where it crosses another; the wire as it is seen, thicker under the pointer, in the accent while it is selected and in the danger while Lean refuses the input it enters; and over it the same path, unseen and wider, which is what the pointer clicks to select the wire. SVG's own attribute lets the pointer at that path alone, as the drawing of the wires lets it at nothing. A press on it drags no marquee, so that its click reaches it, but the middle button still pans.
              return [
                styled(h.path.key(`${key}:halo`), styles.wireHalo).attr('d', path),
                styled(
                  h.path.key(key),
                  styles.wire,
                  hovered?.box === wire.to.box &&
                    hovered.port === wire.to.port &&
                    styles.hoveredWire,
                  model.selected?._tag === 'Wire' &&
                    model.selected.to.box === wire.to.box &&
                    model.selected.to.port === wire.to.port &&
                    styles.chosenWire,
                  refusals.some(
                    (refusal) => refusal.box === wire.to.box && refusal.port === wire.to.port,
                  ) && styles.refusedWire,
                ).attr('d', path),
                styled(
                  h.path.key(`${key}:target`).attrs({ d: path, 'pointer-events': 'stroke' }),
                  styles.wireTarget(Geometry.wireTargetWidth),
                )
                  .on('pointerdown', (press) => (press.button === 1 ? pressOf(press) : undefined), {
                    capturePointer: true,
                  })
                  .on('click', EditorMessage.ClickedWire({ to: wire.to }))
                  .on('dblclick', () => undefined)
                  .on(
                    'contextmenu',
                    ({ x, y }) =>
                      EditorMessage.OpenedMenu({ x, y, target: { _tag: 'Wire', to: wire.to } }),
                    { preventDefault: true },
                  )
                  .on('mouseenter', EditorMessage.EnteredWire({ to: wire.to }))
                  .on('mouseleave', EditorMessage.LeftWire()),
              ];
            }),
            // The wire a drag draws, from its output port to the input port it snaps to, or to the pointer, in the danger over a port that does not take it.
            placed.flatMap(({ box, primitive }) =>
              end === undefined || source === null || source.box !== box.id
                ? []
                : [
                    styled(
                      h.path.key('drawing'),
                      styles.wire,
                      styles.drawing,
                      Option.isSome(rejected) && styles.drawingRefused,
                    ).attr(
                      'd',
                      Geometry.wirePath(
                        Geometry.wireRoute(
                          Geometry.outputAnchor(
                            box.position,
                            Math.max(
                              primitive.outputs.findIndex((port) => port.name === source.port),
                              0,
                            ),
                          ),
                          end,
                          obstacles,
                        ),
                      ),
                    ),
                  ],
            ),
          ),
          placed.map(({ box, primitive }) => {
            // The primitive of the box, where the palette offers it; a box of a primitive it does not offer keeps the neutral colors and shows no glyph.
            const known = Palette.find(box.primitive);
            const name = nameOf(placed, box.id);
            // What Lean says of the box, where it refuses something of it.
            const messages = refusals
              .filter((refusal) => refusal.box === box.id)
              .map((refusal) => refusal.message);
            const isSelected = selected.includes(box.id);
            // The box the inspector shows, which takes the keyboard's focus as the canvas is tabbed into, as the boxes are one stop of the order of focus.
            const isCurrent = model.selected?._tag === 'Box' && model.selected.id === box.id;
            // The ports of the box are in the order of focus while the box is the current one, and the input ports that take a wire started by the keyboard, so that it can be ended there.
            const portFocus = (offer: boolean) => (isCurrent || offer ? '0' : '-1');
            const firstName = primitive.inputs[0]?.name ?? primitive.outputs[0]?.name;
            // The title of the box: its name, which a double click turns into the field it is renamed in; drawn only where the zoom leaves it readable, the glyph standing for it below.
            const title =
              model.renaming?.box === box.id
                ? styled(
                    Input(h, {
                      element: h.input
                        .key('rename')
                        .ref(renameField)
                        .attrs({ 'aria-label': `Name of ${name}`, placeholder: name })
                        .on('pointerdown', () => undefined)
                        .on('dblclick', () => undefined)
                        .on('focusout', EditorMessage.SubmittedName())
                        .on(
                          'keydown',
                          ({ key }) =>
                            key === 'Enter' ? EditorMessage.SubmittedName() : undefined,
                          { preventDefault: true },
                        ),
                      props: { value: model.renaming.text },
                      onUpdate: ({ value }) => EditorMessage.UpdatedName({ text: value }),
                    }),
                    styles.renameField,
                  )
                : styled(
                    h.span.key('title').attr('title', 'Double-click to rename'),
                    styles.boxTitle,
                    model.view.zoom < Geometry.labelZooms.titles && styles.unseen,
                  )
                    .on('dblclick', EditorMessage.DoubleClickedTitle({ id: box.id }))
                    .children(name);
            const header = styled(h.div, styles.header(Geometry.headerHeight))
              .on(
                'pointerdown',
                (press) =>
                  press.button === 0
                    ? EditorMessage.PressedHeader({
                        id: box.id,
                        x: press.x,
                        y: press.y,
                        shift: press.shift,
                      })
                    : press.button === 1
                      ? pressOf(press)
                      : undefined,
                { capturePointer: true },
              )
              .children(
                Option.toArray(
                  Option.map(known, (found) =>
                    icon(h, Glyph.ofPrimitive(found), [
                      styles.inked,
                      styles.glyphSize(
                        Math.min(
                          Math.max(16, Geometry.minimumGlyphSize / model.view.zoom),
                          Geometry.headerHeight - 4,
                        ),
                      ),
                    ]),
                  ),
                ),
                title,
                messages.length === 0
                  ? []
                  : [
                      styled(
                        h.span.key('warning').attr('title', messages.join(' ')),
                        styles.warning,
                      ).children(icon(h, Glyph.controls.warning)),
                    ],
              );
            // A press on the box, where it has no handle of its own, drags no marquee: its handler sends no message, and the canvas, which hears only what no element within it hears, neither drags nor holds the pointer, so that a click on a port still reaches the port; the middle button pans. A box Lean refuses is edged in the danger, warns on its header and is described by what Lean says of it, so that focus on it reads the refusal too, and says it under itself while the pointer is over it or it is selected.
            return styled(
              h.div
                .key(box.id)
                .ref(boxElement(box.id))
                .attrs({
                  role: 'group',
                  tabindex: isCurrent ? '0' : '-1',
                  'aria-label': name,
                  'aria-current': isSelected ? 'true' : undefined,
                  'aria-description': messages.length === 0 ? undefined : messages.join(' '),
                }),
              Option.match(known, {
                onNone: () => null,
                onSome: (found) => groupColors[Palette.categoryOf(found)],
              }),
              styles.box(box.position.x, box.position.y, Geometry.boxWidth),
              styles.headerTint(Geometry.headerHeight),
              stylex.defaultMarker(),
              messages.length === 0
                ? isSelected
                  ? styles.selected
                  : styles.idle
                : isSelected
                  ? styles.selectedRefusedBox
                  : styles.refusedBox,
              !isSelected &&
                messages.length === 0 &&
                model.highlighted?._tag === 'Box' &&
                model.highlighted.id === box.id &&
                styles.highlightedBox,
              model.dragging?.origins[box.id] !== undefined && styles.carried,
              model.inserted === box.id && styles.fresh,
            )
              .on('pointerdown', (press) => (press.button === 1 ? pressOf(press) : undefined), {
                capturePointer: true,
              })
              .on('click', ({ shift }) => EditorMessage.ClickedBox({ id: box.id, shift }))
              .on('dblclick', () => undefined)
              .on(
                'contextmenu',
                ({ x, y }) =>
                  EditorMessage.OpenedMenu({ x, y, target: { _tag: 'Box', id: box.id } }),
                { preventDefault: true },
              )
              .on('focusin', EditorMessage.FocusedBox({ id: box.id }))
              .on(
                'keydown',
                ({ key, shift }) =>
                  Schema.is(Arrow)(key)
                    ? EditorMessage.PressedBoxArrow({ id: box.id, key, shift })
                    : key === 'Delete' || key === 'Backspace'
                      ? EditorMessage.PressedBoxDelete({ id: box.id })
                      : key === 'Tab'
                        ? EditorMessage.PressedCanvasTab({ shift })
                        : key === 'Enter'
                          ? EditorMessage.PressedBoxEnter({ id: box.id })
                          : key === 'ContextMenu' || (key === 'F10' && shift)
                            ? EditorMessage.PressedMenuKey()
                            : undefined,
                { preventDefault: true },
              )
              .children(
                // The moves and the end of a press are heard only while this box is dragged, as the header holds the pointer from the press on.
                model.dragging?.box === box.id
                  ? header
                      .on('pointermove', ({ x, y, alt }) =>
                        EditorMessage.MovedPointer({ x, y, alt }),
                      )
                      .on('pointerup', EditorMessage.ReleasedPointer())
                      .on('pointercancel', EditorMessage.CancelledPointer())
                  : header,
                styled(h.div, styles.ports).children(
                  styled(h.div, styles.side).children(
                    primitive.inputs.map((port) => {
                      const wire = model.design.wires.find(
                        (wire) => wire.to.box === box.id && wire.to.port === port.name,
                      );
                      // An input port takes a wire only while one is drawn from another box and their types unify, and is highlighted then; it fades while a wire it does not take is drawn, and a click on it says why it does not, unless the wire leaves its own box. It keeps its place in the order of focus meanwhile, so that it can be found before a wire is drawn. Its title is the type it takes, as the types of the design solve it. Its keys are its own, as a button's, rather than the box's.
                      const isOffered = offered.includes(`${box.id}:${port.name}`);
                      const element = h.button.key(port.name);
                      return styled(
                        Button(h, {
                          element:
                            port.name === firstName ? element.ref(firstPort(box.id)) : element,
                          props: {
                            disabled: source === null || source.box === box.id,
                            focusableWhenDisabled: true,
                          },
                          onPress: EditorMessage.ClickedInput({ box: box.id, port: port.name }),
                        })
                          .attrs({
                            tabindex: portFocus(isOffered && model.connecting !== null),
                            'aria-label':
                              wire === undefined
                                ? `Input ${port.name} of ${name}`
                                : `Input ${port.name} of ${name}, wired from ${wire.from.port} of ${nameOf(placed, wire.from.box)}`,
                            title: typeTextOf(substitution, box, primitive, port),
                          })
                          .on('keydown', () => undefined),
                        styles.port(Geometry.portHeight),
                        styles.input,
                        portMarker,
                        wire !== undefined ? styles.wired : styles.unwired,
                        isOffered ? styles.offered : styles.idlePort,
                        source !== null && !isOffered && styles.dimmed,
                        !isOffered &&
                          refusals.some(
                            (refusal) => refusal.box === box.id && refusal.port === port.name,
                          ) &&
                          wire === undefined &&
                          styles.faulty,
                        hovered?.box === box.id && hovered.port === port.name && styles.ended,
                        Option.exists(aimed, (to) => to.box === box.id && to.port === port.name) &&
                          styles.aimed,
                      ).children(
                        portRow(h, port.name, model.view.zoom >= Geometry.labelZooms.ports),
                      );
                    }),
                  ),
                  styled(h.div, styles.side).children(
                    primitive.outputs.map((port) => {
                      const isDrawn =
                        source !== null && source.box === box.id && source.port === port.name;
                      // A press on the port may become a drag that draws a wire, and holds the pointer from then on; the middle button pans. The click that ends a press, or that Enter makes, comes with the kind of pointer that made it, none for the keyboard, which the toggle of the kit would not pass on; so the kit writes the pressed state alone and the click is heard here. Its keys are its own, as a button's, rather than the box's.
                      const output = (
                        port.name === firstName
                          ? h.button.key(port.name).ref(firstPort(box.id))
                          : h.button.key(port.name)
                      )
                        .on(
                          'pointerdown',
                          (press) =>
                            press.button === 0
                              ? EditorMessage.PressedOutput({
                                  box: box.id,
                                  port: port.name,
                                  x: press.x,
                                  y: press.y,
                                })
                              : press.button === 1
                                ? pressOf(press)
                                : undefined,
                          { capturePointer: true },
                        )
                        .on('click', ({ pointerType }) =>
                          EditorMessage.ClickedOutput({
                            box: box.id,
                            port: port.name,
                            pointer: pointerType !== '',
                          }),
                        )
                        .on('keydown', () => undefined);
                      return styled(
                        Toggle(h, {
                          // The moves and the end of the press are heard only while it lasts.
                          element:
                            model.drawing !== null &&
                            model.drawing.from.box === box.id &&
                            model.drawing.from.port === port.name
                              ? output
                                  .on('pointermove', ({ x, y }) =>
                                    EditorMessage.MovedWire({ x, y }),
                                  )
                                  .on('pointerup', ({ x, y }) =>
                                    EditorMessage.ReleasedWire({ x, y }),
                                  )
                                  .on('pointercancel', EditorMessage.CancelledWire())
                              : output,
                          props: { pressed: isDrawn },
                        }).attrs({
                          tabindex: portFocus(false),
                          'aria-label': `Output ${port.name} of ${name}`,
                          title: typeTextOf(substitution, box, primitive, port),
                        }),
                        styles.port(Geometry.portHeight),
                        styles.output,
                        portMarker,
                        model.design.wires.some(
                          (wire) => wire.from.box === box.id && wire.from.port === port.name,
                        )
                          ? styles.wired
                          : [styles.live, styles.unwired],
                        hovered !== null &&
                          model.design.wires.some(
                            (wire) =>
                              wire.from.box === box.id &&
                              wire.from.port === port.name &&
                              wire.to.box === hovered.box &&
                              wire.to.port === hovered.port,
                          ) &&
                          styles.ended,
                        isDrawn && styles.drawn,
                      ).children(
                        portRow(h, port.name, model.view.zoom >= Geometry.labelZooms.ports),
                      );
                    }),
                  ),
                ),
                messages.length === 0
                  ? []
                  : [
                      styled(
                        h.div.key('callout').attr('aria-hidden', 'true'),
                        styles.callout,
                        isCurrent && styles.shownCallout,
                      ).children(messages.join(' ')),
                    ],
              );
          }),
          // The box a drag from the palette would place, over the others, where it would lie: as wide and as high as a box of its primitive, its header titled, for the eye alone, as the palette names what is dragged.
          Option.match(
            Option.all([
              placementOf(model),
              Option.flatMap(Option.fromNullishOr(model.placing), ({ primitive }) =>
                Palette.find(primitive),
              ),
            ]),
            {
              onNone: () => [],
              onSome: ([place, primitive]) => [
                styled(
                  h.div.key('placing').attr('aria-hidden', 'true'),
                  groupColors[Palette.categoryOf(primitive)],
                  styles.box(place.x, place.y, Geometry.boxWidth),
                  styles.headerTint(Geometry.headerHeight),
                  styles.ghost(
                    Geometry.boxHeight(Math.max(primitive.inputs.length, primitive.outputs.length)),
                  ),
                ).children(
                  styled(h.div, styles.header(Geometry.headerHeight)).children(
                    icon(h, Glyph.ofPrimitive(primitive), styles.inked),
                    primitive.title,
                  ),
                  // Its ports, each a row with its handle and its name, as the box shows them once it is placed, so that nothing of it changes as it is released.
                  styled(h.div, styles.ports).children(
                    (['inputs', 'outputs'] as const).map((side) =>
                      styled(h.div.key(side), styles.side).children(
                        primitive[side].map((port) =>
                          styled(
                            h.div.key(port.name),
                            styles.port(Geometry.portHeight),
                            side === 'inputs' ? styles.input : styles.output,
                          ).children(
                            portRow(h, port.name, model.view.zoom >= Geometry.labelZooms.ports),
                          ),
                        ),
                      ),
                    ),
                  ),
                ),
              ],
            },
          ),
        ),
        // The guides a dragged box is drawn to and the marquee, in the pixels of the panel.
        styled(h.div.attr('aria-hidden', 'true'), styles.overlay).children(
          model.guides.map((guide, index) => {
            const from = onPanel(
              guide.axis === 'x' ? { x: guide.at, y: guide.from } : { x: guide.from, y: guide.at },
            );
            const length = (guide.to - guide.from) * model.view.zoom;
            return styled(
              h.div.key(`guide:${index}`),
              guide.axis === 'x'
                ? styles.guide(from.x, from.y, 1, length)
                : styles.guide(from.x, from.y, length, 1),
            );
          }),
          Option.match(Option.fromNullishOr(model.marquee), {
            onNone: () => [],
            onSome: (marquee) => [
              styled(
                h.div.key('marquee'),
                styles.marquee(
                  Math.min(marquee.press.x, marquee.at.x) - (model.panel?.x ?? 0),
                  Math.min(marquee.press.y, marquee.at.y) - (model.panel?.y ?? 0),
                  Math.abs(marquee.at.x - marquee.press.x),
                  Math.abs(marquee.at.y - marquee.press.y),
                ),
              ),
            ],
          }),
        ),
        // What the canvas says while it holds no box: how to place the first, and the button that opens a design file.
        model.design.boxes.length === 0 && model.placing === null
          ? [
              styled(h.div.key('hint'), styles.hint).children(
                styled(h.p, styles.hintTitle, styles.hintText).children('Start a design'),
                styled(h.p, styles.hintText).children(
                  'Click a primitive in the palette, drag one in, or double-click here to add the first box. Tab searches for one from the keyboard.',
                ),
                styled(
                  Button(h, { onPress: EditorMessage.ClickedOpen() })
                    .on('pointerdown', () => undefined)
                    .on('dblclick', () => undefined),
                  styles.button,
                  styles.hintButton,
                ).children('Open a design file'),
              ),
            ]
          : [],
        // While Space is held, a press anywhere on the canvas pans the view.
        model.spaceHeld
          ? [
              styled(h.div.key('hand').attr('aria-hidden', 'true'), styles.hand).on(
                'pointerdown',
                (press) => pressOf(press),
                { capturePointer: true },
              ),
            ]
          : [],
        quickSearch(h, model, cardAt),
        contextMenu(h, model, cardAt),
        // While the inspector is folded, the design file stays named in the top right corner, with its menu.
        model.inspectorFolded
          ? [
              styled(
                h.div.key('file').attrs({ role: 'group', 'aria-label': 'Design file' }),
                styles.fileChip(Geometry.floatMargin),
              )
                .on('pointerdown', () => undefined)
                .on('click', () => undefined)
                .on('dblclick', () => undefined)
                .on('keydown', () => undefined)
                .children(
                  styled(h.span, styles.cut).children(model.file?.name ?? 'Untitled design'),
                  isDirty(model)
                    ? [
                        styled(
                          h.span.key('dirty').attrs({
                            role: 'img',
                            'aria-label': 'Unsaved changes',
                            title: 'Unsaved changes',
                          }),
                          styles.dirty,
                        ),
                      ]
                    : [],
                  fileMenuButton(h, model),
                ),
            ]
          : [],
        // The notifications, the newest first, three at most, under the chip of the file where it lies in their corner.
        styled(
          h.div.attrs({ role: 'region', 'aria-label': 'Notifications' }),
          styles.toasts(
            model.inspectorFolded
              ? Geometry.floatMargin * 2 + Geometry.clusterHeight
              : Geometry.floatMargin,
            Geometry.floatMargin,
            Geometry.fitInsets.bottom,
          ),
        ).children(
          Array.reverse(model.toasts.slice(-3)).map((toast) =>
            styled(
              h.div.key(`toast:${toast.id}`),
              styles.toast,
              toast.kind === 'error' && styles.toastError,
            )
              .on('mouseenter', EditorMessage.HoveredToast({ id: toast.id, paused: true }))
              .on('mouseleave', EditorMessage.HoveredToast({ id: toast.id, paused: false }))
              .on('pointerdown', () => undefined)
              .on('click', () => undefined)
              .on('dblclick', () => undefined)
              .on('contextmenu', () => undefined)
              .on('keydown', () => undefined)
              .children(
                icon(h, toast.kind === 'error' ? Glyph.controls.warning : Glyph.controls.check, [
                  styles.toastGlyph,
                  toast.kind === 'error' && styles.refusal,
                ]),
                styled(h.p, styles.toastText).children(toast.text),
                toast.action === null
                  ? []
                  : [
                      styled(
                        Button(h, {
                          element: h.button.key('action'),
                          onPress: EditorMessage.ClickedToastAction({ id: toast.id }),
                        }),
                        styles.button,
                        styles.toastButton,
                      ).children('Show'),
                    ],
                styled(
                  Button(h, {
                    element: h.button.key('dismiss'),
                    onPress: EditorMessage.DismissedToast({ id: toast.id }),
                  }).attrs({ 'aria-label': 'Dismiss', title: 'Dismiss' }),
                  styles.button,
                  styles.toastButton,
                ).children(icon(h, Glyph.controls.clear)),
              ),
          ),
        ),
        // The two clusters along the bottom of the canvas, the only controls that stay on it; the actions only where a checker of the image of the palette answers, as nothing else checks a design.
        styled(h.div, styles.dock(Geometry.floatMargin)).children(
          styled(h.div, styles.dockSide).children(navigation(h, model)),
          model.capabilities?.check !== true
            ? []
            : styled(
                h.div.attrs({ role: 'group', 'aria-label': 'Design' }),
                styles.cluster,
                styles.designCluster,
              )
                .on('pointerdown', () => undefined)
                .on('click', () => undefined)
                .on('dblclick', () => undefined)
                .on('contextmenu', () => undefined)
                .on('keydown', () => undefined)
                .children(
                  checkChip(h, model),
                  // The run checks the design and runs its program where Lean accepts it, the one button in the accent, as it is what the canvas is for. While it runs, it shows the work going on and stops it. It waits for a check, and runs nothing while there is no box, saying why in its title. It is offered only where the checker runs the program, `isRunOffered`.
                  !running && !isRunOffered(model)
                    ? []
                    : running
                      ? styled(
                          Button(h, { onPress: EditorMessage.ClickedStop() }).attrs({
                            title: 'Stop the run',
                          }),
                          styles.button,
                          styles.square,
                          styles.primary,
                          styles.snug,
                        ).children(
                          styled(h.span.attr('aria-hidden', 'true'), styles.spinner),
                          'Stop',
                        )
                      : styled(
                          Button(h, {
                            props: {
                              disabled: checking || model.design.boxes.length === 0,
                              focusableWhenDisabled: true,
                            },
                            onPress: EditorMessage.ClickedRun(),
                          }).attrs({
                            title:
                              model.design.boxes.length === 0
                                ? 'Place a box to run the design'
                                : checking
                                  ? 'Waiting for the check to finish'
                                  : `Run the design (${keysOf.run})`,
                            'aria-keyshortcuts': 'Meta+Enter Control+Enter',
                          }),
                          styles.button,
                          styles.square,
                          styles.primary,
                          styles.snug,
                          (checking || model.design.boxes.length === 0) && styles.unavailable,
                        ).children(icon(h, Glyph.controls.run), 'Run'),
                ),
          styled(h.div, styles.dockSide, styles.dockEnd),
        ),
      )
  );
});

/** A text of Lean or Effect as it is written, read-only, in a region of its own that scrolls both ways and takes focus, so that the keyboard scrolls it too, named by what the text is. */
const codeBlock = EditorDef.fragment((h, key: string, label: string, text: string) =>
  styled(
    h.pre.key(key).attrs({ role: 'group', tabindex: '0', 'aria-label': label }),
    styles.code,
  ).children(text),
);

/** The texts of the primitive of a box in Lean and in Effect: the definition and the signature the primitive is declared by, always, the term the kernel of Lean checked for the box and the expression the translator writes for it, after a check of the design as it stands, else why there are none, and the first elements the expression gave, after a run of a box that is a stream. The editor writes no term and computes no element itself, as the translator and its program are the ones that give them. */
const sourcePanel = EditorDef.fragment(
  (
    h,
    name: string,
    primitive: Palette.Primitive,
    checked: Result.Result<Diagnostics.Term, string>,
    type: Option.Option<string>,
    outputs: Option.Option<ReadonlyArray<string>>,
  ) =>
    styled(h.details.key('lean'), styles.source).children(
      styled(h.summary, styles.fold).children('Lean'),
      styled(h.h4, styles.subheading).children('Lean'),
      codeBlock(h, 'definition', `Definition of ${primitive.title} in Lean`, primitive.source.lean),
      Result.match(checked, {
        onFailure: (note) => [styled(h.p.key('term-note'), styles.description).children(note)],
        onSuccess: (term) => [
          ...Option.toArray(
            Option.map(type, (type) =>
              styled(h.p.key('type'), styles.description).children(`Type: ${type}`),
            ),
          ),
          codeBlock(h, 'term', `Checked term of ${name} in Lean`, term.lean),
        ],
      }),
      styled(h.h4, styles.subheading).children('Effect'),
      codeBlock(
        h,
        'signature',
        `Signature of ${primitive.title} in Effect`,
        primitive.source.effect,
      ),
      Result.match(checked, {
        onFailure: (note) => styled(h.p.key('expression-note'), styles.description).children(note),
        onSuccess: (term) =>
          codeBlock(h, 'expression', `Expression of ${name} in Effect`, term.effect),
      }),
      Option.match(outputs, {
        onNone: () => [],
        onSome: (outputs) => [
          styled(h.p.key('outputs-note'), styles.description).children(
            `The first ${outputs.length} elements the program gave:`,
          ),
          codeBlock(h, 'outputs', `Outputs of ${name} in Effect`, outputs.join(', ')),
        ],
      }),
    ),
);

/** The chip of a box: the glyph of its primitive in the ink of its category on its tint, as a row of the palette and the header of the box show it; neutral for a primitive the palette does not offer. */
const chip = EditorDef.fragment((h, box: Design.Box) =>
  Option.match(Palette.find(box.primitive), {
    onNone: () => styled(h.span.attr('aria-hidden', 'true'), styles.badge),
    onSome: (primitive) =>
      styled(
        h.span.attr('aria-hidden', 'true'),
        groupColors[Palette.categoryOf(primitive)],
        styles.badge,
      ).children(icon(h, Glyph.ofPrimitive(primitive))),
  }),
);

/** A field of the inspector, which writes a draft of a key that the design takes as Enter is pressed or focus leaves it, and that Escape gives up: its label above it, which a click on focuses the field, and beside it why its text is no value the design takes, or what Lean refuses of it. A field of a number steps by a step of the grid on the arrow keys up and down, and by four with Shift. */
const draftField = EditorDef.fragment(
  (
    h,
    model: EditorModel,
    key: string,
    label: string,
    value: string,
    options: {
      readonly number?: boolean;
      readonly refused?: ReadonlyArray<string>;
      readonly unseenLabel?: boolean;
      readonly style?: Style;
    } = {},
  ) => {
    const text = model.draft?.key === key ? model.draft.value : value;
    const why = [...Option.toArray(invalidOf(key, text)), ...(options.refused ?? [])];
    return Field(h, {
      key,
      props: { invalid: why.length > 0 },
      view: (field) =>
        styled(field.root(h.div), styles.field, options.style).children(
          styled(
            field.label(h.label),
            styles.fieldLabel,
            options.unseenLabel === true && styles.unseen,
          ).children(label),
          styled(
            Input(h, {
              element: field
                .control(h.input)
                .attrs({ inputmode: options.number === true ? 'numeric' : undefined })
                .on('focusout', EditorMessage.SubmittedDraft())
                .on(
                  'keydown',
                  ({ key: pressed, shift }) =>
                    pressed === 'Enter'
                      ? EditorMessage.SubmittedDraft()
                      : pressed === 'Escape'
                        ? EditorMessage.RevertedDraft()
                        : options.number === true &&
                            (pressed === 'ArrowUp' || pressed === 'ArrowDown')
                          ? EditorMessage.SteppedDraft({
                              key,
                              delta:
                                (pressed === 'ArrowUp' ? 1 : -1) *
                                (shift ? Geometry.largeStep : Geometry.gridStep),
                            })
                          : undefined,
                  { preventDefault: true },
                ),
              props: { value: text },
              onUpdate: ({ value: written }) => EditorMessage.UpdatedDraft({ key, value: written }),
            }),
            styles.control,
          ),
          Option.match(Option.fromNullishOr(field.error(h.p)), {
            onNone: () => [],
            onSome: (error) => [
              styled(error.attr('role', undefined), styles.fieldError).children(why.join(' ')),
            ],
          }),
        ),
    });
  },
);

/** The back control of a view of the selection, which goes back to the outline, as Escape does. */
const back = EditorDef.fragment((h) =>
  styled(
    Button(h, { element: h.button.key('back'), onPress: EditorMessage.ClickedBack() }).attrs({
      title: 'Back to the outline (Esc)',
    }),
    styles.button,
    styles.square,
    styles.flat,
    styles.back,
  ).children(icon(h, Glyph.controls.back), 'Outline'),
);

/** The actions of the selected boxes at the bottom of their view, duplicate and delete, each with its key in its title. */
const boxActions = EditorDef.fragment((h, count: number) =>
  styled(h.div.key('actions'), styles.actions).children(
    styled(
      Button(h, {
        element: h.button.key('duplicate'),
        onPress: EditorMessage.ClickedDuplicate(),
      }).attrs({
        title: `Duplicate (${keysOf.duplicate})`,
      }),
      styles.button,
    ).children(count > 1 ? `Duplicate ${count} boxes` : 'Duplicate'),
    styled(
      Button(h, { element: h.button.key('delete'), onPress: EditorMessage.ClickedDelete() }).attrs({
        title: `Delete (${keysOf.delete})`,
      }),
      styles.button,
      styles.danger,
    ).children(count > 1 ? `Delete ${count} boxes` : 'Delete'),
  ),
);

/** A connection of a port to a port of another box, written as `port → Box: port`, the names of the ports quieter than the name of the box, which is cut short in the middle of the line, between the ports, rather than wrapped, so that both ports stay read. */
const connection = EditorDef.fragment(
  (h, port: string, arrow: '→' | '←', other: string, otherPort: string) => [
    styled(h.span, styles.quiet, styles.keep).children(port),
    styled(h.span, styles.quiet, styles.keep).children(` ${arrow} `),
    styled(h.span, styles.cut).children(other),
    styled(h.span, styles.quiet, styles.keep).children(`: ${otherPort}`),
  ],
);

/** The outline, while nothing is selected: one line that sums the design up, what Lean refuses of the design as a whole, a filter where the design holds more boxes than a glance takes, and one tree of the boxes, each a row with its chip, its name and a warning where Lean refuses it, unfolding to the wires it sends and takes. The tree is one stop of the order of focus, its rows moved between by the keys `PressedOutlineKey` hears. The pointer resting on a row highlights what it shows on the canvas, a click selects it, and a double click on a box, or F2, writes its name in place. */
const outline = EditorDef.fragment((h, model: EditorModel) => {
  const placed = model.design.boxes.map(placedOf(model.design));
  const refusals = problemsOf(model);
  const rows = outlineRowsOf(model);
  const active = outlineActiveOf(model);
  const boxes = model.design.boxes.length;
  const wires = model.design.wires.length;
  return [
    styled(h.p.key('summary'), styles.tally).children(
      boxes === 0
        ? 'Nothing placed yet'
        : `${boxes} ${boxes === 1 ? 'box' : 'boxes'}, ${wires} ${wires === 1 ? 'wire' : 'wires'}${refusals.length === 0 ? '' : ` · ${refusals.length} ${refusals.length === 1 ? 'problem' : 'problems'}`}`,
    ),
    refusals
      .filter((refusal) => refusal.box === undefined)
      .map((refusal, index) =>
        styled(h.p.key(`design-refusal:${index}`), styles.problem).children(refusal.message),
      ),
    boxes > Geometry.outlineFilterCount
      ? [
          styled(
            Input(h, {
              element: h.input.key('filter').attrs({
                type: 'search',
                'aria-label': 'Filter the outline',
                placeholder: 'Filter boxes',
              }),
              props: { value: model.outlineFilter },
              onUpdate: ({ value }) => EditorMessage.UpdatedOutlineFilter({ filter: value }),
            }),
            styles.control,
            styles.filter,
          ),
        ]
      : [],
    boxes === 0
      ? []
      : [
          styled(h.div.key('tree').attrs({ role: 'tree', 'aria-label': 'Outline' }), styles.tree)
            .on(
              'keydown',
              ({ key, ctrl, meta, alt, editable }) =>
                ctrl || meta || alt || editable
                  ? undefined
                  : [...listKeys, 'Enter', 'F2', 'Delete', 'Backspace'].includes(key)
                    ? EditorMessage.PressedOutlineKey({ key })
                    : undefined,
              { preventDefault: true },
            )
            .on('mouseleave', EditorMessage.HoveredOutline({ entity: null }))
            .children(
              rows.map(({ key, entity, box }) => {
                const isSelected =
                  entity._tag === 'Box'
                    ? selectedBoxesOf(model).includes(entity.id)
                    : model.selected?._tag === 'Wire' &&
                      model.selected.to.box === entity.to.box &&
                      model.selected.to.port === entity.to.port;
                // The row, one stop of the order of focus while it is the active one, which a click selects what it shows by, and the pointer resting on highlights it on the canvas.
                const base = h.div
                  .key(key)
                  .ref(outlineRow(key))
                  .attrs({
                    role: 'treeitem',
                    tabindex: active === key ? '0' : '-1',
                    'aria-selected': isSelected ? 'true' : 'false',
                    'aria-level': entity._tag === 'Box' ? '1' : '2',
                  })
                  .on('click', EditorMessage.ClickedOutlineRow({ key }))
                  .on('focusin', EditorMessage.FocusedOutlineRow({ key }))
                  .on('mouseenter', EditorMessage.HoveredOutline({ entity }));
                if (entity._tag === 'Box') {
                  const messages = refusals
                    .filter((refusal) => refusal.box === box.id)
                    .map((refusal) => refusal.message);
                  const hasWires = model.design.wires.some(
                    (wire) => wire.from.box === box.id || wire.to.box === box.id,
                  );
                  const isOpen = model.expanded.includes(box.id);
                  return styled(
                    base
                      .attrs({
                        'aria-expanded': hasWires ? (isOpen ? 'true' : 'false') : undefined,
                      })
                      .on('dblclick', EditorMessage.DoubleClickedOutlineRow({ id: box.id })),
                    styles.row,
                    isSelected && styles.currentRow,
                  ).children(
                    hasWires
                      ? styled(
                          h.button
                            .key('toggle')
                            .attrs({
                              type: 'button',
                              tabindex: '-1',
                              'aria-hidden': 'true',
                              title: isOpen ? 'Fold its wires' : 'Unfold its wires',
                            })
                            .on('click', EditorMessage.ToggledOutlineBox({ id: box.id }))
                            .on('dblclick', () => undefined),
                          styles.toggle,
                        ).children(icon(h, Glyph.controls.chevron, isOpen && styles.chevronOpen))
                      : styled(h.span.key('toggle'), styles.toggle),
                    chip(h, box),
                    model.draft?.key === `outline:${box.id}`
                      ? styled(
                          Input(h, {
                            element: h.input
                              .key('name')
                              .ref(outlineName)
                              .attrs({ 'aria-label': `Name of ${nameOf(placed, box.id)}` })
                              .on('click', () => undefined)
                              .on('dblclick', () => undefined)
                              .on('focusout', EditorMessage.SubmittedDraft())
                              .on(
                                'keydown',
                                ({ key: pressed }) =>
                                  pressed === 'Enter'
                                    ? EditorMessage.SubmittedDraft()
                                    : pressed === 'Escape'
                                      ? EditorMessage.RevertedDraft()
                                      : undefined,
                                { preventDefault: true },
                              ),
                            props: { value: model.draft.value },
                            onUpdate: ({ value }) =>
                              EditorMessage.UpdatedDraft({ key: `outline:${box.id}`, value }),
                          }),
                          styles.control,
                          styles.inlineName,
                        )
                      : styled(h.span.key('name'), styles.rowTitle).children(
                          nameOf(placed, box.id),
                        ),
                    messages.length === 0
                      ? []
                      : [
                          styled(
                            h.span.key('warning').attrs({
                              role: 'img',
                              'aria-label': `Problem: ${messages.join(' ')}`,
                              title: messages.join(' '),
                            }),
                            styles.rowWarning,
                          ).children(icon(h, Glyph.controls.warning)),
                        ],
                  );
                }
                const wire = model.design.wires.find(
                  (each) => each.to.box === entity.to.box && each.to.port === entity.to.port,
                );
                const sends = wire?.from.box === box.id;
                return styled(base, styles.row, styles.wireRow, isSelected && styles.currentRow)
                  .attr('title', wire === undefined ? undefined : wireNameOf(placed, wire))
                  .children(
                    wire === undefined
                      ? []
                      : sends
                        ? connection(
                            h,
                            wire.from.port,
                            '→',
                            nameOf(placed, wire.to.box),
                            wire.to.port,
                          )
                        : connection(
                            h,
                            wire.to.port,
                            '←',
                            nameOf(placed, wire.from.box),
                            wire.from.port,
                          ),
                  );
              }),
            ),
        ],
  ];
});

/** A part of the fields of a value: a rational number, by the path of its parts in the value, the label of its fields and the number where the value has one; the removal of a value of the opening of a stream, by its index; or the addition of one. */
type Part =
  | {
      readonly _tag: 'Rational';
      readonly path: ReadonlyArray<string>;
      readonly label: string;
      readonly value: Option.Option<Rational.Rational>;
    }
  | { readonly _tag: 'Remove'; readonly index: number }
  | { readonly _tag: 'Add' };

/** The parts of the fields of a value of a type, in the order they are shown, from the value where the box has one, at a path of the parts and under a label: a rational number is one part; a pair the parts of its first component and then of its second; and a stream every value of its opening, each with its removal, then the value it goes on with, labelled After, then the addition of a value to its opening. A type of no value has none. */
const partsOf = (
  type: Palette.Type,
  value: Option.Option<Value.Value>,
  path: ReadonlyArray<string>,
  label: string,
): ReadonlyArray<Part> =>
  type._tag === 'Rational'
    ? [{ _tag: 'Rational', path, label, value: Option.filter(value, Rational.isRational) }]
    : type._tag === 'Product'
      ? [
          ...partsOf(
            type.first,
            Option.flatMap(value, (pair) =>
              'first' in pair ? Option.some(pair.first) : Option.none(),
            ),
            [...path, 'first'],
            `${label} first`,
          ),
          ...partsOf(
            type.second,
            Option.flatMap(value, (pair) =>
              'second' in pair ? Option.some(pair.second) : Option.none(),
            ),
            [...path, 'second'],
            `${label} second`,
          ),
        ]
      : type._tag === 'Stream'
        ? [
            ...Option.match(
              Option.flatMap(value, (stream) =>
                'opening' in stream ? Option.some(stream.opening) : Option.none(),
              ),
              { onNone: () => [], onSome: (opening) => opening },
            ).flatMap((element, index): ReadonlyArray<Part> => [
              { _tag: 'Remove', index },
              ...partsOf(
                type.element,
                Option.some(element),
                [...path, 'opening', `${index}`],
                `value ${index + 1}`,
              ),
            ]),
            ...partsOf(
              type.element,
              Option.flatMap(value, (stream) =>
                'rest' in stream ? Option.some(stream.rest) : Option.none(),
              ),
              [...path, 'rest'],
              'after',
            ),
            { _tag: 'Add' },
          ]
        : [];

/** The properties of the selected box: the back control, its chip and its name to write, the primitive it is in quieter text with what it makes, what Lean refuses of it in full, its settings, the parameters of its primitive, each in the fields of its type, and where it lies, each a field of its own, its ports, each with its type and what it is wired to, which a click selects, its texts in Lean and Effect, and its actions. */
const boxProperties = EditorDef.fragment((h, model: EditorModel, found: Placed) => {
  const { box, primitive } = found;
  const placed = model.design.boxes.map(placedOf(model.design));
  const name = nameOf(placed, box.id);
  const substitution = Result.getOrElse(Typing.solve(model.design), () =>
    HashMap.empty<string, Palette.Type>(),
  );
  const refusals = problemsOf(model).filter((refusal) => refusal.box === box.id);
  const diagnostics = diagnosticsOf(model);
  // A connection of a port, which selects its wire and brings both its ends into view.
  const wireButton = (wire: Design.Wire, sends: boolean) =>
    styled(
      Button(h, {
        element: h.button.key(`${wire.to.box}:${wire.to.port}`),
        onPress: EditorMessage.ClickedEntity({ entity: { _tag: 'Wire', to: wire.to } }),
      }).attrs({ title: wireNameOf(placed, wire) }),
      styles.row,
      styles.linkRow,
    ).children(
      sends
        ? connection(h, wire.from.port, '→', nameOf(placed, wire.to.box), wire.to.port)
        : connection(h, wire.to.port, '←', nameOf(placed, wire.from.box), wire.from.port),
    );
  return [
    back(h),
    styled(h.div.key('head'), styles.head).children(
      chip(h, box),
      draftField(h, model, `name:${box.id}`, 'Name', name, {
        unseenLabel: true,
        style: styles.nameField,
      }),
    ),
    styled(h.p.key('kind'), styles.kind).children(`${primitive.title} · ${primitive.name}`),
    primitive.description === ''
      ? []
      : [styled(h.p.key('description'), styles.clamped).children(primitive.description)],
    refusals.map((refusal, index) =>
      styled(h.p.key(`problem:${index}`), styles.problem).children(refusal.message),
    ),
    styled(h.h3.key('settings'), styles.subheading).children('Settings'),
    primitive.parameters.flatMap(({ name: parameter, type: stated }) => {
      // The type of the parameter as the wires solve it.
      const type = Typing.apply(substitution, Typing.rename(box.id, primitive, stated));
      const refused = refusals
        .filter((refusal) => refusal.parameter === parameter)
        .map(() => 'Lean refuses it, as said above.');
      const parts = partsOf(type, Option.fromNullishOr(box.values?.[parameter]), [], '');
      // A value is written in the fields of its type; a text of Lean only where the checker elaborates one, or where the parameter takes no value, as a function, which only a text gives; a value whose type no wire fixes yet waits for one.
      const typed = Value.isValueType(type);
      const text = isExpert(model) || !(typed || type._tag === 'Variable');
      return [
        ...(typed
          ? [
              styled(h.fieldset.key(`values:${parameter}`), styles.values).children(
                styled(h.legend, styles.fieldLabel, styles.legend).children(parameter),
                parts.map((part, index) =>
                  part._tag === 'Rational'
                    ? styled(h.div.key(part.path.join('.')), styles.pair).children(
                        (['numerator', 'denominator'] as const).map((side) =>
                          draftField(
                            h,
                            model,
                            `value:${box.id}:${parameter}:${[...part.path, side].join('.')}`,
                            `${part.label} ${side}`
                              .trim()
                              .replace(/^./, (first) => first.toUpperCase()),
                            Option.match(part.value, {
                              onNone: () => '',
                              onSome: (rational) => `${rational[side]}`,
                            }),
                            {
                              refused:
                                index === parts.findIndex(({ _tag }) => _tag === 'Rational') &&
                                side === 'numerator'
                                  ? refused
                                  : [],
                            },
                          ),
                        ),
                      )
                    : part._tag === 'Remove'
                      ? styled(
                          Button(h, {
                            element: h.button.key(`remove:${part.index}`),
                            onPress: EditorMessage.ClickedRemoveValue({
                              box: box.id,
                              parameter,
                              index: part.index,
                            }),
                          }),
                          styles.button,
                          styles.flat,
                          styles.valueAction,
                        ).children(`Remove value ${part.index + 1}`)
                      : styled(
                          Button(h, {
                            element: h.button.key('add'),
                            onPress: EditorMessage.ClickedAddValue({ box: box.id, parameter }),
                          }),
                          styles.button,
                          styles.valueAction,
                        ).children('Add value'),
                ),
              ),
            ]
          : []),
        ...(text
          ? [
              draftField(
                h,
                model,
                `parameter:${box.id}:${parameter}`,
                typed ? `${parameter} in Lean` : parameter,
                box.parameters[parameter] ?? '',
                { refused: typed ? [] : refused },
              ),
            ]
          : []),
        ...(!typed && !text
          ? [
              styled(h.div.key(`waiting:${parameter}`), styles.field).children(
                styled(h.p, styles.fieldLabel).children(parameter),
                styled(h.p, styles.quietLine).children('Takes a value once a wire gives its type.'),
              ),
            ]
          : []),
      ];
    }),
    styled(h.div.key('position'), styles.pair).children(
      draftField(h, model, `x:${box.id}`, 'X', String(box.position.x), { number: true }),
      draftField(h, model, `y:${box.id}`, 'Y', String(box.position.y), { number: true }),
    ),
    styled(h.h3.key('ports'), styles.subheading).children('Ports'),
    [
      ...primitive.inputs.map((port) => ({ port, side: 'Input' as const })),
      ...primitive.outputs.map((port) => ({ port, side: 'Output' as const })),
    ].map(({ port, side }) => {
      const wires = model.design.wires.filter((wire) =>
        side === 'Input'
          ? wire.to.box === box.id && wire.to.port === port.name
          : wire.from.box === box.id && wire.from.port === port.name,
      );
      return styled(h.div.key(`${side}:${port.name}`), styles.portEntry).children(
        styled(h.p, styles.portLine).children(
          styled(h.span, styles.portLabel).children(`${side} ${port.name}`),
          styled(h.span, styles.unseen).children(': '),
          styled(
            h.code.attr('title', typeTextOf(substitution, box, primitive, port)),
            styles.typeText,
            styles.typeClamp,
          ).children(typeTextOf(substitution, box, primitive, port)),
        ),
        wires.length === 0
          ? styled(h.p, styles.quietLine).children('Not connected')
          : wires.map((wire) => wireButton(wire, side === 'Output')),
      );
    }),
    sourcePanel(
      h,
      name,
      primitive,
      checkedTermOf(model, box.id),
      Option.flatMap(diagnostics, (diagnostics) => Record.get(diagnostics.types, box.id)),
      outputsOf(model, box.id),
    ),
    boxActions(h, 1),
  ];
});

/** The properties of the selected wire: the back control, what it carries, its two ends, each a row that selects its box, what Lean refuses of the input it enters, and its deletion. */
const wireProperties = EditorDef.fragment((h, model: EditorModel, wire: Design.Wire) => {
  const placed = model.design.boxes.map(placedOf(model.design));
  const substitution = Result.getOrElse(Typing.solve(model.design), () =>
    HashMap.empty<string, Palette.Type>(),
  );
  const carried = Option.getOrElse(
    Option.flatMap(
      Array.findFirst(placed, ({ box }) => box.id === wire.from.box),
      ({ box, primitive }) =>
        Option.map(
          Array.findFirst(primitive.outputs, (port) => port.name === wire.from.port),
          (port) => typeTextOf(substitution, box, primitive, port),
        ),
    ),
    () => 'a type the palette does not state',
  );
  const end = (label: string, id: string, port: string) =>
    Option.match(
      Array.findFirst(placed, ({ box }) => box.id === id),
      {
        onNone: () => [],
        onSome: ({ box }) => [
          styled(h.p.key(`${label}:label`), styles.fieldLabel).children(label),
          styled(
            Button(h, {
              element: h.button.key(label),
              onPress: EditorMessage.ClickedEntity({ entity: { _tag: 'Box', id } }),
            }),
            styles.row,
            styles.linkRow,
          ).children(
            chip(h, box),
            styled(h.span, styles.cut).children(nameOf(placed, id)),
            styled(h.span, styles.quiet, styles.keep).children(`: ${port}`),
          ),
        ],
      },
    );
  return [
    back(h),
    styled(h.h2.key('title'), styles.title).children('Wire'),
    styled(h.p.key('kind'), styles.kind).children(wireNameOf(placed, wire)),
    styled(h.p.key('carried'), styles.clamped)
      .attr('title', carried)
      .children(`Carries ${carried}`),
    problemsOf(model)
      .filter((refusal) => refusal.box === wire.to.box && refusal.port === wire.to.port)
      .map((refusal, index) =>
        styled(h.p.key(`problem:${index}`), styles.problem).children(refusal.message),
      ),
    styled(h.h3.key('ends'), styles.subheading).children('Ends'),
    end('From', wire.from.box, wire.from.port),
    end('To', wire.to.box, wire.to.port),
    styled(h.div.key('actions'), styles.actions).children(
      styled(
        Button(h, {
          element: h.button.key('delete'),
          onPress: EditorMessage.ClickedRemoveWire({ box: wire.to.box, port: wire.to.port }),
        }).attrs({
          'aria-label': `Delete the wire ${wireNameOf(placed, wire)}`,
          title: `Delete (${keysOf.delete})`,
        }),
        styles.button,
        styles.danger,
      ).children('Delete'),
    ),
  ];
});

/** The header of the inspector, the design file: its name, untitled while the design has none, a dot while the design has changes no file keeps, the menu of the file, and the fold of the inspector. */
const fileHeader = EditorDef.fragment((h, model: EditorModel) =>
  styled(h.div.key('file'), styles.fileHeader).children(
    styled(h.h2.attr('title', model.file?.name ?? 'Untitled design'), styles.fileName).children(
      model.file?.name ?? 'Untitled design',
    ),
    isDirty(model)
      ? [
          styled(
            h.span
              .key('dirty')
              .attrs({ role: 'img', 'aria-label': 'Unsaved changes', title: 'Unsaved changes' }),
            styles.dirty,
          ),
        ]
      : [],
    styled(h.span, styles.pushEnd),
    fileMenuButton(h, model),
    styled(
      Button(h, { element: h.button.key('fold'), onPress: EditorMessage.ToggledInspector() }).attrs(
        {
          'aria-label': 'Fold the inspector',
          'aria-keyshortcuts': 'Shift+Meta+B Shift+Control+B',
          title: 'Fold the inspector (⇧⌘B)',
        },
      ),
      styles.button,
      styles.square,
      styles.flat,
    ).children(icon(h, Glyph.controls.sidebarRight)),
  ),
);

/** The inspector: the header of the design file, and under it the outline while nothing is selected, or the purpose of the selection, the properties of a box, of a wire, or the actions of several boxes, which slides in over the outline as it is chosen and back out as Escape or the back control goes back; the outline stays laid out under it, hidden, so that it keeps where it was scrolled to. Its edge on its left side widens and narrows it, and it folds to a rail by its button or Shift-Command-B, as the palette does by Command-B. */
const inspector = EditorDef.fragment((h, model: EditorModel) => {
  const placed = model.design.boxes.map(placedOf(model.design));
  const selected = model.selected;
  const boxes = selectedBoxesOf(model);
  if (model.inspectorFolded)
    return styled(
      h.aside.attr('aria-label', 'Inspector'),
      styles.panel,
      styles.inspectorRail,
    ).children(
      styled(
        Button(h, {
          element: h.button.key('unfold'),
          onPress: EditorMessage.ToggledInspector(),
        }).attrs({
          'aria-label': 'Unfold the inspector',
          'aria-keyshortcuts': 'Shift+Meta+B Shift+Control+B',
          'aria-expanded': 'false',
          title: 'Unfold the inspector (⇧⌘B)',
        }),
        styles.button,
        styles.square,
        styles.flat,
        styles.reopen,
      ).children(icon(h, Glyph.controls.sidebarRight)),
    );
  // The view of the selection, if something is selected: the properties of a box, of a wire, or the actions of several boxes, keyed by what it shows, so that it slides in anew for every selection.
  const selection = Option.orElse(
    boxes.length > 1
      ? Option.some(
          styled(h.div.key('boxes'), styles.view, styles.shownView).children(
            back(h),
            styled(h.h2.key('title'), styles.title).children(`${boxes.length} boxes selected`),
            styled(h.p.key('names'), styles.clamped).children(
              boxes.map((id) => nameOf(placed, id)).join(', '),
            ),
            boxActions(h, boxes.length),
          ),
        )
      : Option.flatMap(
          Option.fromNullishOr(selected?._tag === 'Box' ? selected : undefined),
          (chosen) =>
            Option.map(
              Array.findFirst(placed, ({ box }) => box.id === chosen.id),
              (found) =>
                styled(h.div.key(`box:${found.box.id}`), styles.view, styles.shownView).children(
                  ...boxProperties(h, model, found),
                ),
            ),
        ),
    () =>
      Option.flatMap(
        Option.fromNullishOr(selected?._tag === 'Wire' ? selected : undefined),
        (chosen) =>
          Option.map(
            Array.findFirst(
              model.design.wires,
              (wire) => wire.to.box === chosen.to.box && wire.to.port === chosen.to.port,
            ),
            (wire) =>
              styled(
                h.div.key(`wire:${wire.to.box}:${wire.to.port}`),
                styles.view,
                styles.shownView,
              ).children(...wireProperties(h, model, wire)),
          ),
      ),
  );
  return styled(h.aside.attr('aria-label', 'Inspector'), styles.panel, styles.inspector).children(
    fileHeader(h, model),
    styled(h.div.key('views'), styles.views).children(
      styled(
        h.div
          .key('outline')
          .attrs({ 'aria-hidden': Option.isSome(selection) ? 'true' : undefined }),
        styles.view,
        Option.isSome(selection) ? styles.hiddenView : styles.shownView,
      ).children(...outline(h, model)),
      Option.toArray(selection),
    ),
    // The edge of the inspector, on its left side, which a pointer drags and the arrow keys move.
    styled(
      h.div
        .key('edge')
        .attrs({
          role: 'separator',
          tabindex: '0',
          'aria-label': 'Width of the inspector',
          'aria-orientation': 'vertical',
          'aria-valuemin': String(Geometry.inspectorWidths.minimum),
          'aria-valuemax': String(Geometry.inspectorWidths.maximum),
          'aria-valuenow': String(model.inspectorWidth),
        })
        .on(
          'pointerdown',
          ({ button, x }) => (button === 0 ? EditorMessage.PressedInspectorEdge({ x }) : undefined),
          { capturePointer: true },
        )
        .on('pointermove', ({ x }) =>
          model.resizingInspector === null ? undefined : EditorMessage.MovedInspectorEdge({ x }),
        )
        .on('pointerup', EditorMessage.ReleasedInspectorEdge())
        .on('pointercancel', EditorMessage.ReleasedInspectorEdge())
        .on(
          'keydown',
          ({ key }) =>
            key === 'ArrowLeft' || key === 'ArrowRight'
              ? EditorMessage.PressedInspectorEdgeArrow({ key })
              : undefined,
          { preventDefault: true },
        ),
      styles.edge,
      styles.leftEdge,
      model.resizingInspector !== null && styles.edgeActive,
    ),
  );
});

/** The text of a design file as it is written, a line at a time, each token in the color of its kind: a key in the text, a string in its green, a number or a literal in its amber, and the punctuation quieter. */
const highlighted = EditorDef.fragment((h, line: string) =>
  [
    ...line.matchAll(
      /("(?:[^"\\]|\\.)*")(\s*:)?|(-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?|true|false|null)|([{}[\],:])|(\s+)/g,
    ),
  ].flatMap(([token, string, colon, literal, punctuation], index) =>
    string !== undefined
      ? colon !== undefined
        ? [
            styled(h.span.key(`${index}`), styles.syntaxKey).children(string),
            styled(h.span.key(`${index}:`), styles.quiet).children(colon),
          ]
        : [styled(h.span.key(`${index}`), styles.syntaxString).children(string)]
      : literal !== undefined
        ? [styled(h.span.key(`${index}`), styles.syntaxNumber).children(literal)]
        : punctuation !== undefined
          ? [styled(h.span.key(`${index}`), styles.quiet).children(punctuation)]
          : [styled(h.span.key(`${index}`), styles.keep).children(token)],
  ),
);

/** The dialogs over the editor: the text of the design file, every line numbered and highlighted, with its copy; and the sheet of every key of the editor, by where it works. Each is a modal dialog, which Escape closes, as its button does. */
const dialogs = EditorDef.fragment((h, model: EditorModel) => {
  const close = styled(
    Button(h, { element: h.button.key('close'), onPress: EditorMessage.ClosedDialog() }).attrs({
      'aria-label': 'Close',
      title: 'Close (Esc)',
    }),
    styles.button,
    styles.square,
    styles.flat,
  ).children(icon(h, Glyph.controls.clear));
  const json = Exit.match(Design.toJson(model.design), {
    onSuccess: (text) => text,
    onFailure: (cause) => Cause.pretty(cause),
  });
  return [
    styled(
      h.dialog
        .key('json')
        .attrs({ 'aria-label': 'Design file as JSON' })
        .modal(model.dialog === 'json'),
      styles.dialog,
    )
      .on('cancel', EditorMessage.ClosedDialog())
      .children(
        styled(h.div, styles.dialogHead).children(
          styled(h.h2, styles.title).children('Design file'),
          styled(h.span, styles.kind, styles.cut).children(model.file?.name ?? 'Untitled design'),
          styled(
            Button(h, { element: h.button.key('copy'), onPress: EditorMessage.ClickedCopy() }),
            styles.button,
            styles.pushEnd,
          ).children('Copy'),
          close,
        ),
        styled(
          h.pre.attrs({ role: 'group', tabindex: '0', 'aria-label': 'Design file' }),
          styles.json,
          styles.dialogCode,
        ).children(
          json
            .split('\n')
            .map((line, index) =>
              styled(h.span.key(`${index}`), styles.codeLine).children(
                styled(h.span.attr('aria-hidden', 'true'), styles.gutter).children(
                  String(index + 1),
                ),
                highlighted(h, line),
              ),
            ),
        ),
      ),
    styled(
      h.dialog
        .key('shortcuts')
        .attrs({ 'aria-label': 'Keyboard shortcuts' })
        .modal(model.dialog === 'shortcuts'),
      styles.dialog,
    )
      .on('cancel', EditorMessage.ClosedDialog())
      .children(
        styled(h.div, styles.dialogHead).children(
          styled(h.h2, styles.title).children('Keyboard shortcuts'),
          styled(h.span, styles.pushEnd),
          close,
        ),
        styled(h.div, styles.sheet).children(
          shortcutGroups.map(({ title, rows }) =>
            styled(h.section.key(title), styles.sheetGroup).children(
              styled(h.h3, styles.subheading, styles.hintText).children(title),
              styled(h.dl, styles.sheetList).children(
                // The keys of the check and of the run only where the canvas offers them.
                rows
                  .filter(
                    ([keys]) =>
                      (keys !== keysOf.check || model.capabilities?.check === true) &&
                      (keys !== keysOf.run || isRunOffered(model)),
                  )
                  .flatMap(([keys, what]) => [
                    styled(h.dt.key(`${keys}:keys`), styles.sheetKeys).children(
                      styled(h.kbd, styles.keys).children(keys),
                    ),
                    styled(h.dd.key(`${keys}:what`), styles.sheetWhat).children(what),
                  ]),
              ),
            ),
          ),
        ),
      ),
  ];
});

/** Every key of the editor, by where it works, as the sheet of the keys lists them: the keys and what they do. */
const shortcutGroups: ReadonlyArray<{
  readonly title: string;
  readonly rows: ReadonlyArray<readonly [string, string]>;
}> = [
  {
    title: 'Palette',
    rows: [
      ['/  ⌘K', 'Search the primitives'],
      ['↑ ↓  Home End', 'Move between the groups and the rows'],
      ['← →', 'Fold and unfold a group'],
      ['Enter', 'Place the primitive in the middle of the view'],
      ['A–Z', 'Go to the next primitive of the letter'],
      ['P', 'Pin or unpin the primitive'],
      ['⌘B', 'Fold the palette'],
    ],
  },
  {
    title: 'Canvas',
    rows: [
      [keysOf.run, 'Run the design'],
      [keysOf.check, 'Check the design with Lean'],
      [`${keysOf.undo}  ${keysOf.redo}`, 'Undo and redo'],
      ['⌘C  ⌘V  ⌘D', 'Copy, paste at the pointer, duplicate'],
      ['⌫', 'Delete what is selected'],
      ['Tab  ⇧Tab', 'Step through the boxes; with none selected, search to add one'],
      ['↑ ↓ ← →  ⇧', 'Move the selected boxes, by four steps with Shift'],
      ['Enter', 'Go into the ports of a box'],
      ['⇧F10', 'Open the menu of what is selected'],
      ['Esc', 'Close what is open, then clear the selection'],
      ['Space + drag', 'Pan the view'],
      [`${keysOf.zoomIn}  ${keysOf.zoomOut}  ${keysOf.actual}`, 'Zoom in, out, to 100%'],
      [`${keysOf.fit}  ${keysOf.selection}`, 'Fit the view to every box, to the selection'],
    ],
  },
  {
    title: 'Panel',
    rows: [
      ['⌘O', 'Open a design file'],
      ['⌘S', 'Save the design file'],
      ['?', 'Show these shortcuts'],
      ['⇧⌘B', 'Fold the inspector'],
      ['↑ ↓  Home End', 'Move between the rows of the outline'],
      ['← →', 'Fold and unfold the wires of a box'],
      ['Enter', 'Select the row on the canvas'],
      ['F2', 'Rename the box'],
      ['⌫', 'Delete the box or the wire'],
      ['Esc', 'Back to the outline'],
    ],
  },
];

/** The editor as it is drawn: the palette, the canvas and the inspector, in the order they are read and reached by keyboard, the whole height of the window theirs, with the menu of the file and the dialogs over them. */
export const view = EditorDef.view((h, model) =>
  styled(
    h.main
      .dropTarget({ accepts: ['Files'], dropEffect: 'copy' })
      .on('drop', ({ files }) => EditorMessage.DroppedFiles({ files })),
    styles.editor,
    styles.widths(
      `${model.rail ? Geometry.railWidth : model.paletteWidth}px`,
      `${model.inspectorFolded ? Geometry.railWidth : model.inspectorWidth}px`,
    ),
  ).children(
    palette(h, model),
    stage(h, model),
    inspector(h, model),
    fileMenu(h, model),
    dialogs(h, model),
  ),
);

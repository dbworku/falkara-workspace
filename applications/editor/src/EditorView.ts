import { Button, Field, Input, Toggle } from '@effect/ui-kit';
import { Html } from '@effect/ui/html';
import * as stylex from '@stylexjs/stylex';
import { Array, Cause, Exit, HashMap, Option, Record, Result, Schema } from 'effect';

import * as Design from '#src/Design';
import type * as Diagnostics from '#src/Diagnostics';
import {
  Arrow,
  EditorDef,
  EditorMessage,
  type EditorModel,
  type Entity,
  activeOf,
  aimedOf,
  diagnosticsOf,
  groupKey,
  groupsOf,
  isOpen,
  isStale,
  placementOf,
  pointerOf,
  rowKey,
  sourceOf,
} from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';
import * as Glyph from '#src/Glyph';
import * as Palette from '#src/Palette';
import { Scheme } from '#src/Scheme';
import { Session } from '#src/Session';
import { type Style, styled } from '#src/Styled';
import * as Typing from '#src/Typing';

// Relative, as StyleX finds variables by the path of the module that defines them.
import { category } from './Category.stylex';
import { layout } from './Layout.stylex';
import { handle } from './Port.stylex';

/** The canvas panel, the view the canvas is panned and zoomed in. Named so that focus is moved to it when the box that held focus is deleted and focus would otherwise be lost to the document, and so that it is measured when a pointer needs a place on the canvas: a pointer event says where the pointer is in the viewport, and the place of the panel in the viewport, with the view, turns that into a place among the boxes. */
export const canvas = Html.ref('canvas', 'section');

/** The field of the search of the palette. Named so that the keys that go to the search move focus to it. */
export const searchField = Html.ref('search', 'input');

/** The highlight of a box as it is placed from the palette: a ring of the accent around it that shrinks into the edge of the box, so that the eye finds where it appeared. */
const appear = stylex.keyframes({
  from: {
    boxShadow: `inset 0 0 0 2px ${stylex.env.color.accent}, 0 0 0 10px color-mix(in oklch, ${stylex.env.color.accent} 45%, transparent)`,
  },
});

/** The styles of the editor. Every length and color comes from `stylex.env`, which the Vite config works out with Falkara Presentation, save the geometry of the canvas, which the view passes in CSS pixels from `Geometry`, as the wires are drawn from the same numbers. */
const styles = stylex.create({
  // The three panels side by side, the palette as wide as the person set it and the canvas taking what the palette and the inspector leave. Below the width at which the canvas would fall under the two panels together, they stack, so that nothing needs scrolling in two directions, as WCAG 2.2 Reflow requires.
  editor: {
    display: 'grid',
    gridTemplateColumns: {
      default: `${layout.paletteWidth} minmax(0, 4fr) minmax(16rem, 1fr)`,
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
  // The width of the palette as the person set it, which the grid of the panels reads.
  paletteWidth: (width: string) => ({
    [layout.paletteWidth]: width,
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
  // The chevron of a group, at the end of its label, which points along the label while the group is closed and down once it opens, turning between, but where the person asks for less motion.
  chevron: {
    marginInlineStart: 'auto',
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
  // The card of a row: what the primitive makes and its ports, beside the palette, at the top of its row, which it is anchored to by CSS anchor positioning, over the canvas rather than the list, which it never covers. Fixed, it is clipped by no panel that scrolls. It takes the pointer nowhere, so that a click or a drag reaches what lies under it. It shows a short while after the pointer comes to rest on the row or the keyboard's focus comes to it, so that a pointer passing over the list shows none, and goes at once; it fades in and out, but where the person asks for less motion.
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
      default: '120ms',
      '@media (prefers-reduced-motion: reduce)': '0s',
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
  // The canvas panel is the view the canvas is panned and zoomed in, which the editor draws itself rather than scroll: what lies beyond its edges is clipped, and a press on it pans the view, a touch too, rather than scroll the page. Clipped rather than hidden, as a box that overflows a hidden panel still lets the browser scroll it, as it did when focus moved within it, which shifted the bars over the canvas and every point a pointer gives against the view. It shows the ground, the lowest level, under the panels on either side, and a ring of the accent inside its edge while it has the keyboard's focus.
  stage: {
    position: 'relative',
    minWidth: 0,
    overflow: 'clip',
    backgroundColor: stylex.env.color.ground,
    cursor: 'grab',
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
  // The status of the canvas floats in a corner of the panel, over the canvas, however it is panned: a raised card with rounded corners, lifted off the canvas by a soft shadow, as the bar of the check is.
  status: {
    position: 'absolute',
    insetBlockStart: stylex.env.space.oneAndHalf,
    insetInlineStart: stylex.env.space.oneAndHalf,
    zIndex: 1,
    maxWidth: '60%',
    margin: 0,
    paddingBlock: stylex.env.space.one,
    paddingInline: stylex.env.space.oneAndHalf,
    borderRadius: stylex.env.space.oneAndHalf,
    backgroundColor: stylex.env.color.raised,
    boxShadow: `inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 35%, transparent), 0 4px 16px color-mix(in oklch, black 18%, transparent)`,
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
  },
  // A wire the editor refuses and what Lean refuses of a design are said in the danger, on the status bar and in the inspector alike, as they name what the design keeps out.
  refusal: {
    color: stylex.env.color.danger,
  },
  // The check of the design and the zoom of the view stay in the other corner of the panel, over the canvas, a raised bar as the status is.
  toolbar: {
    position: 'absolute',
    insetBlockStart: stylex.env.space.oneAndHalf,
    insetInlineEnd: stylex.env.space.oneAndHalf,
    zIndex: 1,
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.one,
    padding: stylex.env.space.half,
    borderRadius: stylex.env.space.oneAndHalf,
    backgroundColor: stylex.env.color.raised,
    boxShadow: `inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 35%, transparent), 0 4px 16px color-mix(in oklch, black 18%, transparent)`,
    cursor: 'default',
  },
  // The buttons of the zoom side by side in a well of the wash, closer to each other than to the check, each flat on the well until the pointer is over it.
  zoom: {
    display: 'flex',
    gap: 2,
    padding: 2,
    borderRadius: stylex.env.space.one,
    backgroundColor: stylex.env.color.wash,
  },
  // A control of the bar is compact, so that the bar stays small over the canvas.
  square: {
    paddingInline: stylex.env.space.one,
  },
  // A button of the zoom, flat on its well, raised to the tint under the pointer.
  flat: {
    backgroundColor: {
      default: 'transparent',
      ':hover': stylex.env.color.tint,
    },
    fontVariantNumeric: 'tabular-nums',
  },
  // A line between the groups of the bar.
  divider: {
    alignSelf: 'stretch',
    width: 1,
    marginBlock: stylex.env.space.half,
    backgroundColor: `color-mix(in oklch, ${stylex.env.color.border} 40%, transparent)`,
  },
  // The square grid boxes are placed on, drawn as the background of the panel itself, so that it runs across the whole panel at every pan and zoom and has no edge, as the canvas has none. A dot marks where two lines of the grid cross, the corners a box is placed at and the points its wires end at: a dot is quiet beside a line across the panel, while its color keeps the contrast of a graphic, so that the grid shows in either scheme. Each dot is the middle of a tile as large as the spacing of the dots on the screen, the tiles laid from half a tile before the origin of the canvas, so that the dots fall on the origin and on every line the spacing takes. A dot keeps its size on the screen at every zoom.
  grid: (spacing: number, x: number, y: number) => ({
    backgroundImage: `radial-gradient(circle, ${stylex.env.color.grid} 1px, transparent 1.5px)`,
    backgroundPosition: `${x - spacing / 2}px ${y - spacing / 2}px`,
    backgroundSize: `${spacing}px ${spacing}px`,
  }),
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
  },
  // The selected wire, in the accent and wider, as a selected box is edged in the accent.
  chosenWire: {
    stroke: stylex.env.color.accent,
    strokeWidth: 4,
  },
  // A wire Lean refuses, in the danger, selected or not, as a box Lean refuses is edged in the danger.
  refusedWire: {
    stroke: stylex.env.color.danger,
  },
  // What the pointer clicks to select a wire: its path, unseen, as wide as a step of the grid, so that a thin wire need not be hit exactly.
  wireTarget: (width: number) => ({
    fill: 'none',
    stroke: 'transparent',
    strokeWidth: width,
    cursor: 'pointer',
  }),
  // The wire a drag is drawing, dashed and in the accent, as it is not yet part of the design.
  drawing: {
    stroke: stylex.env.color.accent,
    strokeDasharray: '6 4',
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
    boxShadow: `inset 0 0 0 1px ${stylex.env.color.border}, 0 1px 2px color-mix(in oklch, black 14%, transparent), 0 6px 16px color-mix(in oklch, black 14%, transparent)`,
    outlineColor: stylex.env.color.accent,
    outlineOffset: 3,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  }),
  // The selected box: edged twice as thick in the accent, with a glow of the accent around it, so that it stands out by more than its color.
  selected: {
    boxShadow: `inset 0 0 0 2px ${stylex.env.color.accent}, 0 0 0 4px color-mix(in oklch, ${stylex.env.color.accent} 30%, transparent), 0 6px 16px color-mix(in oklch, black 14%, transparent)`,
  },
  // A box Lean refuses: edged twice as thick in the danger, so that it stands out by more than its color.
  refusedBox: {
    boxShadow: `inset 0 0 0 2px ${stylex.env.color.danger}, 0 1px 2px color-mix(in oklch, black 14%, transparent), 0 6px 16px color-mix(in oklch, black 14%, transparent)`,
  },
  // A selected box Lean refuses: edged in the danger, with the glow of the accent around it that marks what is selected.
  selectedRefusedBox: {
    boxShadow: `inset 0 0 0 2px ${stylex.env.color.danger}, 0 0 0 4px color-mix(in oklch, ${stylex.env.color.accent} 30%, transparent), 0 6px 16px color-mix(in oklch, black 14%, transparent)`,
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
    fontSize: stylex.env.fontSize.small,
    cursor: 'pointer',
    outlineColor: stylex.env.color.accent,
    outlineOffset: -2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  }),
  input: { flexDirection: 'row' },
  // A touch on an output port drags a wire rather than scrolls the canvas.
  output: { flexDirection: 'row-reverse', touchAction: 'none' },
  // The handle is centred on the edge of the box by a margin of half its size to either side, so that it takes no room in the row, and its centre lies where a line of the grid crosses the edge. It stays a round dot, the one round thing on the canvas, as it marks a point, the end of a wire, rather than an area as the square box does. Its fill, its edge and its glow are the port's to set.
  handle: (size: number) => ({
    flexShrink: 0,
    boxSizing: 'border-box',
    width: size,
    height: size,
    marginInline: size / -2,
    borderRadius: '50%',
    backgroundColor: handle.fill,
    boxShadow: `inset 0 0 0 2px ${handle.ring}, 0 0 0 4px ${handle.halo}`,
  }),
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
  // An input port a click does nothing to: while no wire is being drawn, or while one is drawn from its own box.
  idle: {
    color: stylex.env.color.mutedText,
    cursor: 'default',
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

/** A box of the design with the primitive it is of; a box whose primitive the palette does not offer, as in a design file written for a later theory, is shown by the name of the primitive, with no ports. */
const placedOf = (box: Design.Box) => ({
  box,
  primitive: Option.getOrElse(Palette.find(box.primitive), (): Palette.Primitive => ({
    name: box.primitive,
    declaration: box.primitive,
    title: box.primitive,
    description: '',
    typeParameters: [],
    inputs: [],
    outputs: [],
    parameters: [],
    source: { lean: '', effect: '' },
  })),
});

/** Writes the type of a port of a box as the types of the design solve it: in the type parameters of the box, each as the wires of the design bind it. */
const typeTextOf = (
  substitution: Typing.Substitution,
  box: Design.Box,
  primitive: Palette.Primitive,
  port: Palette.Port,
) => Typing.format(Typing.apply(substitution, Typing.rename(box.id, primitive, port.type)));

/** The name a box goes by where a person reads it, by its id among the boxes of the design: the title of its primitive and the number the editor gave it, as `Series 1`. A box of a design file whose id is no number of the editor's goes by its id after the title, and an id no box has by itself. */
const nameOf = (placed: ReadonlyArray<ReturnType<typeof placedOf>>, id: string): string =>
  Option.match(
    Array.findFirst(placed, ({ box }) => box.id === id),
    {
      onNone: () => id,
      onSome: ({ primitive }) =>
        `${primitive.title} ${id.startsWith('box-') ? id.slice('box-'.length) : id}`,
    },
  );

/** The name a wire goes by where a person reads it: the box it leaves, the box it enters and the input port it enters, as `Series 1 → Map input 2: machine`; and the output port it leaves too, when the box it leaves has more than one. */
const wireNameOf = (placed: ReadonlyArray<ReturnType<typeof placedOf>>, wire: Design.Wire) =>
  `${nameOf(placed, wire.from.box)}${placed.some(({ box, primitive }) => box.id === wire.from.box && primitive.outputs.length > 1) ? `: ${wire.from.port}` : ''} → ${nameOf(placed, wire.to.box)}: ${wire.to.port}`;

/** Says why a wire was refused, by the ports it would join and the two types that do not unify, as the canvas announces it and the inspector shows it. */
const refusalOf = (placed: ReadonlyArray<ReturnType<typeof placedOf>>, mismatch: Typing.Mismatch) =>
  `Refused the wire from ${mismatch.wire.from.port} of ${nameOf(placed, mismatch.wire.from.box)} into ${mismatch.wire.to.port} of ${nameOf(placed, mismatch.wire.to.box)}: the output gives ${Typing.format(mismatch.from)}, and the input takes ${Typing.format(mismatch.to)}.`;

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

/** The canvas: the wires, drawn under the boxes, and every box with its header and its ports. */
const stage = EditorDef.fragment((h, model: EditorModel) => {
  const placed = model.design.boxes.map(placedOf);
  // The place of every box, which every wire goes around: as wide as a box and as high as its header and the rows of the side with more ports, as the boxes are drawn.
  const obstacles = placed.map(({ box, primitive }) => ({
    x: box.position.x,
    y: box.position.y,
    width: Geometry.boxWidth,
    height:
      Geometry.headerHeight +
      Geometry.portHeight * Math.max(primitive.inputs.length, primitive.outputs.length),
  }));
  const source = sourceOf(model);
  const aimed = aimedOf(model);
  // The types of the design as its wires solve them; a design whose types do not unify, as one read from a file may be, solves none, and its ports show their own types.
  const substitution = Result.getOrElse(Typing.solve(model.design, Palette.primitives), () =>
    HashMap.empty<string, Palette.Type>(),
  );
  // What Lean refuses of the design as it stands; none while it was never checked or changed since.
  const refusals = Option.match(diagnosticsOf(model), {
    onNone: () => [],
    onSome: (diagnostics) => diagnostics.refusals,
  });
  // Where the wire a drag draws ends: at the input port the pointer is over, which it would enter, or else at the pointer.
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
  // How far apart the dots of the grid lie on the screen: a step of the grid at the zoom of the view, times the fewest doublings, none at most zooms, that keep them at the closest spacing or farther, so that every dot drawn lies where lines of the grid cross.
  const spacing =
    Geometry.gridStep *
    model.view.zoom *
    2 **
      Math.max(
        Math.ceil(Math.log2(Geometry.minimumDotSpacing / (Geometry.gridStep * model.view.zoom))),
        0,
      );
  // The panel takes focus, so that the arrow keys pan the view, and holds the pointer that presses it where no box lies, so that the pan follows the pointer wherever it goes. The moves and the end of a press send a message only while a press lasts. A primitive dragged from the palette is dropped anywhere on the panel, boxes included, and placed where the pointer lets it go, which the drop gives from the corner of the panel.
  return styled(
    h.section.ref(canvas).attrs({ 'aria-label': 'Canvas', tabindex: '0' }),
    styles.stage,
    styles.grid(spacing, model.view.x, model.view.y),
    model.panning !== null && styles.panning,
    model.placing !== null && model.dragged && styles.accepting,
  )
    .on('click', EditorMessage.ClickedCanvas())
    .on(
      'pointerdown',
      ({ button, pointerId, x, y }) =>
        button === 0 || button === 1
          ? EditorMessage.PressedCanvas({ pointer: pointerId, x, y })
          : undefined,
      { capturePointer: true },
    )
    .on('pointermove', ({ pointerId, x, y }) =>
      model.panning === null ? undefined : EditorMessage.MovedCanvas({ pointer: pointerId, x, y }),
    )
    .on('pointerup', ({ pointerId }) =>
      model.panning === null ? undefined : EditorMessage.ReleasedCanvas({ pointer: pointerId }),
    )
    .on('pointercancel', ({ pointerId }) =>
      model.panning === null ? undefined : EditorMessage.CancelledCanvas({ pointer: pointerId }),
    )
    .on(
      'keydown',
      ({ key }) => (Schema.is(Arrow)(key) ? EditorMessage.PressedCanvasArrow({ key }) : undefined),
      { preventDefault: true },
    )
    .children(
      // The status says what wire is being drawn, else why the last wire was refused, in the danger, else how the last check of the design stands, in the danger where Lean refuses the design or the check failed. With nothing to say, it is read aloud as nothing and not seen, so that no bar lies over the canvas for nothing.
      styled(
        h.p.attr('role', 'status'),
        source === null && model.refused === null && Option.isNone(checkStatusOf(model))
          ? styles.unseen
          : styles.status,
        source === null &&
          (model.refused !== null ||
            (model.check !== null &&
              !isStale(model) &&
              (model.check._tag === 'Failed' ||
                (model.check._tag === 'Checked' && !model.check.diagnostics.accepted)))) &&
          styles.refusal,
      ).children(
        source !== null
          ? `Drawing a wire from ${source.port} of ${nameOf(placed, source.box)}. Choose an input port of another box, or press Escape.`
          : model.refused !== null
            ? refusalOf(placed, model.refused)
            : Option.getOrElse(checkStatusOf(model), () => ''),
      ),
      // The check of the design and the zoom of the view. A press on the bar pans nothing, so that a click reaches its buttons rather than the canvas, which would hold the pointer.
      styled(h.div, styles.toolbar)
        .on('pointerdown', () => undefined)
        .children(
          // The check waits for the one running, and stays in the order of focus meanwhile.
          styled(
            Button(h, {
              props: { disabled: model.check?._tag === 'Checking', focusableWhenDisabled: true },
              onPress: EditorMessage.ClickedCheck(),
            }),
            styles.button,
            styles.square,
          ).children(icon(h, Glyph.controls.check), 'Check'),
          // The run checks the design too, and runs its program where Lean accepts it; it waits for the check running, as the check does. It is what the canvas is for, so it is the primary button.
          styled(
            Button(h, {
              props: { disabled: model.check?._tag === 'Checking', focusableWhenDisabled: true },
              onPress: EditorMessage.ClickedRun(),
            }),
            styles.button,
            styles.square,
            styles.primary,
          ).children(icon(h, Glyph.controls.run), 'Run'),
          styled(h.span.attr('aria-hidden', 'true'), styles.divider),
          // The zoom of the view, which the keys +, - and 0 change too.
          styled(h.div.attrs({ role: 'group', 'aria-label': 'Zoom' }), styles.zoom).children(
            styled(
              Button(h, {
                props: {
                  disabled: model.view.zoom <= Geometry.minimumZoom,
                  focusableWhenDisabled: true,
                },
                onPress: EditorMessage.ClickedZoom({ direction: 'out' }),
              }).attr('aria-label', 'Zoom out'),
              styles.button,
              styles.square,
              styles.flat,
            ).children('−'),
            styled(
              Button(h, { onPress: EditorMessage.ClickedZoom({ direction: 'reset' }) }).attr(
                'aria-label',
                `Zoom ${Math.round(model.view.zoom * 100)}%, reset to 100%`,
              ),
              styles.button,
              styles.square,
              styles.flat,
            ).children(`${Math.round(model.view.zoom * 100)}%`),
            styled(
              Button(h, {
                props: {
                  disabled: model.view.zoom >= Geometry.maximumZoom,
                  focusableWhenDisabled: true,
                },
                onPress: EditorMessage.ClickedZoom({ direction: 'in' }),
              }).attr('aria-label', 'Zoom in'),
              styles.button,
              styles.square,
              styles.flat,
            ).children('+'),
          ),
          styled(h.span.attr('aria-hidden', 'true'), styles.divider),
          // The switch of the color scheme, a component of its own, at the end of the bar, out of the way of the palette.
          Scheme(h, { key: 'scheme', props: {} }),
        ),
      styled(h.div, styles.canvas(model.view.x, model.view.y, model.view.zoom)).children(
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
            // The wire as it is seen, in the accent while it is selected and in the danger while Lean refuses the input it enters; and over it the same path, unseen and as wide as a step of the grid, which is what the pointer clicks to select the wire. SVG's own attribute lets the pointer at that path alone, as the drawing of the wires lets it at nothing. A press on it pans nothing, so that its click reaches it rather than the canvas, which would hold the pointer.
            return [
              styled(
                h.path.key(`${wire.to.box}:${wire.to.port}`),
                styles.wire,
                model.selected?._tag === 'Wire' &&
                  model.selected.to.box === wire.to.box &&
                  model.selected.to.port === wire.to.port &&
                  styles.chosenWire,
                refusals.some(
                  (refusal) => refusal.box === wire.to.box && refusal.port === wire.to.port,
                ) && styles.refusedWire,
              ).attr('d', path),
              styled(
                h.path
                  .key(`${wire.to.box}:${wire.to.port}:target`)
                  .attrs({ d: path, 'pointer-events': 'stroke' }),
                styles.wireTarget(Geometry.gridStep),
              )
                .on('pointerdown', () => undefined)
                .on('click', EditorMessage.ClickedWire({ to: wire.to })),
            ];
          }),
          // The wire a drag draws, from its output port to the pointer, or to the input port the pointer is over, which it would enter.
          placed.flatMap(({ box, primitive }) =>
            end === undefined || source === null || source.box !== box.id
              ? []
              : [
                  styled(h.path.key('drawing'), styles.wire, styles.drawing).attr(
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
          const header = styled(h.div, styles.header(Geometry.headerHeight))
            .on(
              'pointerdown',
              ({ button, x, y }) =>
                button === 0 ? EditorMessage.PressedHeader({ id: box.id, x, y }) : undefined,
              { capturePointer: true },
            )
            .children(
              Option.toArray(
                Option.map(known, (found) => icon(h, Glyph.ofPrimitive(found), styles.inked)),
              ),
              primitive.title,
            );
          // What Lean says of the box, where it refuses something of it.
          const messages = refusals
            .filter((refusal) => refusal.box === box.id)
            .map((refusal) => refusal.message);
          // Whether the inspector shows the box and the canvas highlights it.
          const isSelected = model.selected?._tag === 'Box' && model.selected.id === box.id;
          // A press on the box, where it has no handle of its own, pans nothing: its handler sends no message, and the canvas, which hears only what no element within it hears, neither pans nor holds the pointer, so that a click on a port still reaches the port. A box Lean refuses is edged in the danger and described by what Lean says of it, so that focus on it reads the refusal too.
          return styled(
            h.div.key(box.id).attrs({
              role: 'group',
              tabindex: '0',
              'aria-label': nameOf(placed, box.id),
              'aria-current': isSelected ? 'true' : undefined,
              'aria-description': messages.length === 0 ? undefined : messages.join(' '),
            }),
            Option.match(known, {
              onNone: () => null,
              onSome: (found) => groupColors[Palette.categoryOf(found)],
            }),
            styles.box(box.position.x, box.position.y, Geometry.boxWidth),
            styles.headerTint(Geometry.headerHeight),
            messages.length === 0
              ? isSelected && styles.selected
              : isSelected
                ? styles.selectedRefusedBox
                : styles.refusedBox,
            model.dragging?.box === box.id && styles.carried,
            model.inserted === box.id && styles.fresh,
          )
            .on('pointerdown', () => undefined)
            .on('click', EditorMessage.ClickedBox({ id: box.id }))
            .on('focusin', EditorMessage.FocusedBox({ id: box.id }))
            .on(
              'keydown',
              ({ key }) =>
                Schema.is(Arrow)(key)
                  ? EditorMessage.PressedBoxArrow({ id: box.id, key })
                  : key === 'Delete' || key === 'Backspace'
                    ? EditorMessage.PressedBoxDelete({ id: box.id })
                    : undefined,
              { preventDefault: true },
            )
            .children(
              // The moves and the end of a press are heard only while this box is dragged, as the header holds the pointer from the press on.
              model.dragging?.box === box.id
                ? header
                    .on('pointermove', ({ x, y }) => EditorMessage.MovedPointer({ x, y }))
                    .on('pointerup', EditorMessage.ReleasedPointer())
                    .on('pointercancel', EditorMessage.CancelledPointer())
                : header,
              styled(h.div, styles.ports).children(
                styled(h.div, styles.side).children(
                  primitive.inputs.map((port) => {
                    const wire = model.design.wires.find(
                      (wire) => wire.to.box === box.id && wire.to.port === port.name,
                    );
                    // An input port takes a wire only while one is drawn from another box. It keeps its place in the order of focus meanwhile, so that it can be found before a wire is drawn. Its title is the type it takes, as the types of the design solve it.
                    const isOffered = source !== null && source.box !== box.id;
                    return styled(
                      Button(h, {
                        element: h.button.key(port.name),
                        props: { disabled: !isOffered, focusableWhenDisabled: true },
                        onPress: EditorMessage.ClickedInput({ box: box.id, port: port.name }),
                      }).attrs({
                        'aria-label':
                          wire === undefined
                            ? `Input ${port.name} of ${nameOf(placed, box.id)}`
                            : `Input ${port.name} of ${nameOf(placed, box.id)}, wired from ${wire.from.port} of ${nameOf(placed, wire.from.box)}`,
                        title: typeTextOf(substitution, box, primitive, port),
                      }),
                      styles.port(Geometry.portHeight),
                      styles.input,
                      wire !== undefined && styles.wired,
                      isOffered ? styles.offered : styles.idle,
                      Option.exists(aimed, (to) => to.box === box.id && to.port === port.name) &&
                        styles.aimed,
                    ).children(
                      styled(
                        h.span.attr('aria-hidden', 'true'),
                        styles.handle(Geometry.handleSize),
                      ),
                      styled(h.span, styles.name).children(port.name),
                    );
                  }),
                ),
                styled(h.div, styles.side).children(
                  primitive.outputs.map((port) => {
                    const isDrawn =
                      source !== null && source.box === box.id && source.port === port.name;
                    // A press on the port may become a drag that draws a wire, and holds the pointer from then on. The click that ends a press, or that Enter makes, comes with the kind of pointer that made it, none for the keyboard, which the toggle of the kit would not pass on; so the kit writes the pressed state alone and the click is heard here.
                    const output = h.button
                      .key(port.name)
                      .on(
                        'pointerdown',
                        ({ button, x, y }) =>
                          button === 0
                            ? EditorMessage.PressedOutput({ box: box.id, port: port.name, x, y })
                            : undefined,
                        { capturePointer: true },
                      )
                      .on('click', ({ pointerType }) =>
                        EditorMessage.ClickedOutput({
                          box: box.id,
                          port: port.name,
                          pointer: pointerType !== '',
                        }),
                      );
                    return styled(
                      Toggle(h, {
                        // The moves and the end of the press are heard only while it lasts.
                        element:
                          model.drawing !== null &&
                          model.drawing.from.box === box.id &&
                          model.drawing.from.port === port.name
                            ? output
                                .on('pointermove', ({ x, y }) => EditorMessage.MovedWire({ x, y }))
                                .on('pointerup', ({ x, y }) => EditorMessage.ReleasedWire({ x, y }))
                                .on('pointercancel', EditorMessage.CancelledWire())
                            : output,
                        props: { pressed: isDrawn },
                      }).attrs({
                        'aria-label': `Output ${port.name} of ${nameOf(placed, box.id)}`,
                        title: typeTextOf(substitution, box, primitive, port),
                      }),
                      styles.port(Geometry.portHeight),
                      styles.output,
                      model.design.wires.some(
                        (wire) => wire.from.box === box.id && wire.from.port === port.name,
                      )
                        ? styles.wired
                        : styles.live,
                      isDrawn && styles.drawn,
                    ).children(
                      styled(
                        h.span.attr('aria-hidden', 'true'),
                        styles.handle(Geometry.handleSize),
                      ),
                      styled(h.span, styles.name).children(port.name),
                    );
                  }),
                ),
              ),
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
                  Geometry.headerHeight +
                    Geometry.portHeight *
                      Math.max(primitive.inputs.length, primitive.outputs.length),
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
                          styled(h.span, styles.handle(Geometry.handleSize)),
                          styled(h.span, styles.name).children(port.name),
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

/** The selected box as the inspector shows it: its name, what it is and where, what Lean refuses of the box as a whole, the type of each of its ports as the types of the design solve it, a field for each of its parameters, each with what Lean refuses of the port or the parameter beside it, its texts in Lean and Effect, and its deletion. Its wires are in the list of every wire. */
const inspectedBox = EditorDef.fragment(
  (
    h,
    name: string,
    { box, primitive }: ReturnType<typeof placedOf>,
    substitution: Typing.Substitution,
    refusals: ReadonlyArray<Diagnostics.Refusal>,
    checked: Result.Result<Diagnostics.Term, string>,
    type: Option.Option<string>,
    outputs: Option.Option<ReadonlyArray<string>>,
  ) =>
    h.div.key(box.id).children(
      styled(h.h3, styles.title).children(name),
      styled(h.p, styles.description).children(primitive.description),
      styled(h.p, styles.meta).children(
        `${primitive.name} at ${box.position.x}, ${box.position.y}`,
      ),
      // What Lean refuses of the box that names no port and no parameter of its primitive, such as a type it leaves open or a port the primitive lacks.
      refusals
        .filter(
          (refusal) =>
            !primitive.inputs.some((port) => port.name === refusal.port) &&
            !primitive.parameters.some((parameter) => parameter.name === refusal.parameter),
        )
        .map((refusal, index) =>
          styled(h.p.key(`refusal:${index}`), styles.description, styles.refusal).children(
            refusal.message,
          ),
        ),
      // Every port by its name, and under it its type as the wires solve it, in the type of code; the colon between them is read aloud and not seen.
      primitive.inputs.flatMap((port) => [
        styled(h.p.key(`input:${port.name}`), styles.portType).children(
          styled(h.span, styles.portLabel).children(`Input ${port.name}`),
          styled(h.span, styles.unseen).children(': '),
          styled(h.code, styles.typeText).children(typeTextOf(substitution, box, primitive, port)),
        ),
        ...refusals
          .filter((refusal) => refusal.port === port.name)
          .map((refusal, index) =>
            styled(
              h.p.key(`input:${port.name}:refusal:${index}`),
              styles.description,
              styles.refusal,
            ).children(refusal.message),
          ),
      ]),
      primitive.outputs.map((port) =>
        styled(h.p.key(`output:${port.name}`), styles.portType).children(
          styled(h.span, styles.portLabel).children(`Output ${port.name}`),
          styled(h.span, styles.unseen).children(': '),
          styled(h.code, styles.typeText).children(typeTextOf(substitution, box, primitive, port)),
        ),
      ),
      // A parameter Lean refuses is invalid, its field pointing at what Lean says of it, which the status of the canvas has announced already.
      primitive.parameters.map(({ name }) => {
        // What Lean says of the parameter, where it refuses it.
        const messages = refusals
          .filter((refusal) => refusal.parameter === name)
          .map((refusal) => refusal.message);
        return Field(h, {
          key: `${box.id}:${name}`,
          props: { invalid: messages.length > 0 },
          view: (field) =>
            styled(field.root(h.div), styles.field).children(
              field.label(h.label).children(name),
              styled(
                Input(h, {
                  element: field.control(h.input),
                  props: { value: box.parameters[name] ?? '' },
                  onUpdate: ({ value }) => EditorMessage.UpdatedParameter({ name, value }),
                }),
                styles.control,
              ),
              Option.match(Option.fromNullishOr(field.error(h.p)), {
                onNone: () => [],
                onSome: (error) => [
                  styled(
                    error.attr('role', undefined),
                    styles.description,
                    styles.refusal,
                  ).children(messages.join(' ')),
                ],
              }),
            ),
        });
      }),
      sourcePanel(h, name, primitive, checked, type, outputs),
      styled(
        Button(h, { onPress: EditorMessage.ClickedDelete() }),
        styles.button,
        styles.danger,
        styles.action,
      ).children(`Delete ${name}`),
    ),
);

/** The selected wire as the inspector shows it: its name, the ports it joins and the type it carries in words, and its removal. */
const inspectedWire = EditorDef.fragment(
  (h, name: string, wire: Design.Wire, from: string, to: string, carried: string) =>
    h.div.key(`${wire.to.box}:${wire.to.port}`).children(
      styled(h.h3, styles.title).children(name),
      styled(h.p, styles.description).children(
        `A wire from the output ${wire.from.port} of ${from} into the input ${wire.to.port} of ${to}.`,
      ),
      styled(h.p, styles.description).children(`It carries ${carried}.`),
      styled(
        Button(h, {
          onPress: EditorMessage.ClickedRemoveWire({ box: wire.to.box, port: wire.to.port }),
        }).attr('aria-label', `Remove the wire ${name}`),
        styles.button,
        styles.danger,
        styles.action,
      ).children('Remove'),
    ),
);

/** An item of a list of the inspector: a box or a wire by its name, as a button that selects it and brings it into view, marked while it is selected, as the canvas highlights it. */
const entityItem = EditorDef.fragment(
  (h, key: string, name: string, entity: Entity, isSelected: boolean) =>
    h.li
      .key(key)
      .children(
        styled(
          Button(h, { onPress: EditorMessage.ClickedEntity({ entity }) }).attr(
            'aria-current',
            isSelected ? 'true' : undefined,
          ),
          styles.entity,
          isSelected && styles.currentEntity,
        ).children(name),
      ),
);

/** The inspector: why the last wire was refused and what Lean refuses of the design as a whole; the selected box or wire, or what to do while nothing is selected; every box and every wire of the design, each of which selects it; and the design file as it stands. */
const inspector = EditorDef.fragment((h, model: EditorModel) => {
  const placed = model.design.boxes.map(placedOf);
  const selected = model.selected;
  // The types of the design as its wires solve them, as the canvas shows them.
  const substitution = Result.getOrElse(Typing.solve(model.design, Palette.primitives), () =>
    HashMap.empty<string, Palette.Type>(),
  );
  // The diagnostics of the design as it stands, where its last check is done and nothing Lean reads changed since.
  const diagnostics = diagnosticsOf(model);
  // What Lean refuses of the design as it stands, as the canvas marks it.
  const refusals = Option.match(diagnostics, {
    onNone: () => [],
    onSome: (diagnostics) => diagnostics.refusals,
  });
  return styled(h.aside.attr('aria-label', 'Inspector'), styles.panel).children(
    // Why the last wire was refused, in the danger, above what is selected; the status of the canvas announces it.
    model.refused === null
      ? []
      : [
          styled(h.p.key('refused'), styles.description, styles.refusal).children(
            refusalOf(placed, model.refused),
          ),
        ],
    // What Lean refuses of the design that names no box, as a design whose wires form a cycle, in the danger, above what is selected.
    refusals
      .filter((refusal) => refusal.box === undefined)
      .map((refusal, index) =>
        styled(h.p.key(`design-refusal:${index}`), styles.description, styles.refusal).children(
          refusal.message,
        ),
      ),
    Option.getOrElse(
      Option.orElse(
        Option.flatMap(
          Option.fromNullishOr(selected?._tag === 'Box' ? selected : undefined),
          (selected) =>
            Option.map(
              Array.findFirst(placed, ({ box }) => box.id === selected.id),
              (found) =>
                inspectedBox(
                  h,
                  nameOf(placed, found.box.id),
                  found,
                  substitution,
                  refusals.filter((refusal) => refusal.box === found.box.id),
                  checkedTermOf(model, found.box.id),
                  Option.flatMap(diagnostics, (diagnostics) =>
                    Record.get(diagnostics.types, found.box.id),
                  ),
                  outputsOf(model, found.box.id),
                ),
            ),
        ),
        () =>
          Option.flatMap(
            Option.fromNullishOr(selected?._tag === 'Wire' ? selected : undefined),
            (selected) =>
              Option.map(
                Array.findFirst(
                  model.design.wires,
                  (wire) => wire.to.box === selected.to.box && wire.to.port === selected.to.port,
                ),
                (wire) =>
                  inspectedWire(
                    h,
                    wireNameOf(placed, wire),
                    wire,
                    nameOf(placed, wire.from.box),
                    nameOf(placed, wire.to.box),
                    Option.getOrElse(
                      Option.flatMap(
                        Array.findFirst(placed, ({ box }) => box.id === wire.from.box),
                        ({ box, primitive }) =>
                          Option.map(
                            Array.findFirst(
                              primitive.outputs,
                              (port) => port.name === wire.from.port,
                            ),
                            (port) => typeTextOf(substitution, box, primitive, port),
                          ),
                      ),
                      () => 'a type the palette does not state',
                    ),
                  ),
              ),
          ),
      ),
      () =>
        styled(h.p, styles.description).children(
          'Choose a primitive in the palette, or drag it onto the canvas, to place a box. Select a box or a wire on the canvas or in the lists below to inspect it. Arrow keys move a selected box, and Delete removes what is selected.',
        ),
    ),
    styled(h.h3, styles.subheading).children('Boxes'),
    placed.length === 0
      ? styled(h.p, styles.description).children('No box is placed yet.')
      : styled(h.ul, styles.entities).children(
          placed.map(({ box }) =>
            entityItem(
              h,
              box.id,
              nameOf(placed, box.id),
              { _tag: 'Box', id: box.id },
              selected?._tag === 'Box' && selected.id === box.id,
            ),
          ),
        ),
    styled(h.h3, styles.subheading).children('Wires'),
    model.design.wires.length === 0
      ? styled(h.p, styles.description).children('No wire is drawn yet.')
      : styled(h.ul, styles.entities).children(
          model.design.wires.map((wire) =>
            entityItem(
              h,
              `${wire.to.box}:${wire.to.port}`,
              wireNameOf(placed, wire),
              { _tag: 'Wire', to: wire.to },
              selected?._tag === 'Wire' &&
                selected.to.box === wire.to.box &&
                selected.to.port === wire.to.port,
            ),
          ),
        ),
    styled(h.details, styles.file).children(
      styled(h.summary, styles.fold).children('Design file'),
      Exit.match(Design.toJson(model.design), {
        // The text of the file with a button that opens a design file in place of the design on the canvas and a button that copies the text, and one status of the last of them: how the copy went for as long as the design stays what was copied; else that a file was opened, for as long as the design stays what the file held, or refused, for the reason that follows in the danger. The text is a region of its own that scrolls both ways and takes focus, so that the keyboard scrolls it too.
        onSuccess: (json) => [
          styled(h.div, styles.copy).children(
            styled(Button(h, { onPress: EditorMessage.ClickedOpen() }), styles.button).children(
              'Open',
            ),
            styled(Button(h, { onPress: EditorMessage.ClickedCopy() }), styles.button).children(
              'Copy',
            ),
            h.span
              .attr('role', 'status')
              .children(
                model.copied?.json === json
                  ? model.copied.succeeded
                    ? 'Copied.'
                    : 'Could not copy. Select the text instead.'
                  : model.opened === null
                    ? ''
                    : model.opened._tag === 'Refused'
                      ? `Could not open ${model.opened.name}.`
                      : Schema.toEquivalence(Design.Design)(model.opened.design, model.design)
                        ? `Opened ${model.opened.name}.`
                        : '',
              ),
          ),
          ...(model.copied?.json !== json && model.opened?._tag === 'Refused'
            ? [
                styled(h.p.key('opened'), styles.description, styles.refusal).children(
                  model.opened.reason,
                ),
              ]
            : []),
          styled(
            h.pre.attrs({ role: 'group', tabindex: '0', 'aria-label': 'Design file' }),
            styles.json,
          ).children(json),
        ],
        onFailure: (cause) => [styled(h.pre, styles.json).children(Cause.pretty(cause))],
      }),
    ),
  );
});

/** The editor as it is drawn: the palette, the canvas and the inspector, in the order they are read and reached by keyboard. */
export const view = EditorDef.view((h, model) =>
  styled(
    h.main,
    styles.editor,
    styles.paletteWidth(`${model.rail ? Geometry.railWidth : model.paletteWidth}px`),
  ).children(palette(h, model), stage(h, model), inspector(h, model)),
);

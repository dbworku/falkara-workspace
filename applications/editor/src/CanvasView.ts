import * as stylex from '@stylexjs/stylex';
import { Array, HashMap, Option, Result, Schema } from 'effect';
import { Html } from 'effect/ui/html';
import { Button, Input, Toggle } from 'effect/ui/kit';

import { checkChip, checkStatusOf } from '#src/CheckView';
import type * as Design from '#src/Design';
import {
  Arrow,
  EditorDef,
  EditorMessage,
  type EditorModel,
  aimedOf,
  boundsOfBox,
  isDirty,
  isExpert,
  frameOf,
  isBlank,
  isFlowing,
  isRunOffered,
  isStarting,
  marqueedOf,
  placementOf,
  pointerOf,
  problemsOf,
  rejectedOf,
  selectedBoxesOf,
  sourceOf,
  takes,
} from '#src/EditorDefinition';
import { fileMenuButton } from '#src/FileView';
import * as Geometry from '#src/Geometry';
import * as Glyph from '#src/Glyph';
import { contextMenu, quickSearch } from '#src/MenuView';
import { navigation } from '#src/NavigationView';
import * as Palette from '#src/Palette';
import { styled } from '#src/Styled';
import * as Typing from '#src/Typing';
import { common, groupColors, icon, keysOf, nameOf, placedOf, typeTextOf } from '#src/ViewParts';

// Relative, as StyleX finds variables by the path of the module that defines them.
import { category } from './Category.stylex';
import { layout } from './Layout.stylex';
import { handle, portMarker } from './Port.stylex';

/** The canvas panel, the view the canvas is panned and zoomed in. Named so that focus is moved to it when the box that held focus is deleted and focus would otherwise be lost to the document, and so that it is measured when a pointer needs a place on the canvas: a pointer event says where the pointer is in the viewport, and the place of the panel in the viewport, with the view, turns that into a place among the boxes. */
export const canvas = Html.ref('canvas', 'section');

/** The field a box is renamed in, which focus goes to as it opens. */
export const renameField = Html.ref('rename', 'input');

/** A box on the canvas, by its id, which focus goes to as Tab steps the selection to it. */
export const boxElement = (id: string) => Html.ref(`box:${id}`, 'div');

/** The first port of a box, by the id of the box, which focus goes to as Enter goes into the box. */
export const firstPort = (id: string) => Html.ref(`port:${id}`, 'button');

/** The highlight of a box as it is placed from the palette: a ring of the accent around it that shrinks into the edge of the box, so that the eye finds where it appeared. */
const appear = stylex.keyframes({
  from: {
    boxShadow: `inset 0 0 0 2px ${stylex.env.color.accent}, 0 0 0 10px color-mix(in oklch, ${stylex.env.color.accent} 45%, transparent)`,
  },
});

/** The flow of a signal along a wire: its dashes move by one dash and one gap, from the output it leaves toward the input it enters, the direction its path is drawn in, and start again where they began, so that the motion never jumps. */
const flow = stylex.keyframes({
  from: { strokeDashoffset: 12 },
  to: { strokeDashoffset: 0 },
});

/** What a mode chosen on the start screen brings in, its examples and the line of Start your own: faint at first. */
const fadeIn = stylex.keyframes({
  from: { opacity: 0 },
});

/** The styles of the canvas. Every length and color comes from `stylex.env`, which the Vite config works out with Falkara Presentation, save the geometry of the canvas, which the view passes in CSS pixels from `Geometry`, as the wires are drawn from the same numbers. */
const styles = stylex.create({
  // A glyph in the ink of its category.
  inked: {
    color: category.ink,
  },
  // A glyph drawn larger on the canvas than its sixteen pixels where the view is zoomed out, so that it keeps a size the eye tells it apart at.
  glyphSize: (size: number) => ({
    width: size,
    height: size,
  }),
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
  // The button of what the canvas is for, the run of the design, the one button of solid ink in the editor: filled with the accent, its words in the color of the ground, a white button in the dark scheme and a black one in the light, and lifted by a shadow under the pointer, as its fill keeps the contrast its words are verified at.
  primary: {
    backgroundColor: {
      default: stylex.env.color.accent,
      ':hover': stylex.env.color.accent,
    },
    boxShadow: {
      default: 'none',
      ':hover': '0 2px 10px light-dark(rgb(0 0 0 / 0.25), rgb(0 0 0 / 0.6))',
    },
    color: stylex.env.color.ground,
    fontWeight: 600,
  },
  // The canvas panel is the view the canvas is panned and zoomed in, which the editor draws itself rather than scroll: what lies beyond its edges is clipped, and a press on it drags a marquee, or pans the view by a touch, rather than scroll the page. Clipped rather than hidden, as a box that overflows a hidden panel still lets the browser scroll it, as it did when focus moved within it, which shifted the clusters over the canvas and every point a pointer gives against the view. It fills the window, the ground and its grid running under the panels that float over it, and has a ring of the accent inside its edge while it has the keyboard's focus.
  stage: {
    position: 'absolute',
    inset: 0,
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
  // The two clusters of controls that stay over the canvas, in one row along the bottom of the free canvas, the margin above the bottom of the window: the navigation at its start, and the actions in its middle, as the room after the navigation is as wide as the navigation itself. The row runs from the palette to the inspector, or to the edge of the window where the inspector ends above it, `Geometry.frameOf`, and moves as a panel folds, is resized or changes its height, in 150 milliseconds, at once where the person asks for less motion. Where the free canvas is too narrow for both, the actions wrap to a row above the navigation rather than lie over it. The row takes the pointer nowhere but on its clusters, so that the canvas around them stays the canvas.
  dock: (start: number, end: number, margin: number) => ({
    position: 'absolute',
    insetInlineStart: start,
    insetInlineEnd: end,
    insetBlockEnd: margin,
    zIndex: 2,
    display: 'flex',
    flexWrap: 'wrap-reverse',
    alignItems: 'flex-end',
    gap: margin,
    pointerEvents: 'none',
    transitionDuration: {
      default: '180ms, 180ms, 150ms, 150ms',
      '@media (prefers-reduced-motion: reduce)': '0s',
    },
    transitionProperty: 'opacity, transform, inset-inline-start, inset-inline-end',
    transitionTimingFunction: 'ease-out',
  }),
  // While the start screen shows the row is away, as nothing in it does anything there: faded out a little below its place, and inert, so that neither the pointer, the order of focus nor assistive technology finds it.
  dockAway: {
    opacity: 0,
    transform: 'translateY(8px)',
  },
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
  // The cluster of the actions sets its controls apart by its padding, so that the space between the check and Run is the space around them.
  designCluster: {
    gap: stylex.env.space.half,
  },
  // Run while it cannot run: the same shape, in the film of the text with its words in the quieter color, clearly unavailable rather than pressed, refusing the pointer, its title saying why; it keeps its place in the order of focus, so that the title is found.
  unavailable: {
    backgroundColor: {
      default: `color-mix(in oklch, ${stylex.env.color.text} 8%, transparent)`,
      ':hover': `color-mix(in oklch, ${stylex.env.color.text} 8%, transparent)`,
    },
    boxShadow: { default: 'none', ':hover': 'none' },
    color: stylex.env.color.mutedText,
    cursor: 'not-allowed',
  },
  // The notifications at the top of the free canvas, at its end, the newest first, the margin off the top and off the inspector, under the chip of the file where it lies there, never lower than the clusters at its bottom leave room for, in two rows, and never wider than the free canvas; they take the pointer nowhere but on themselves.
  toasts: (top: number, end: number, room: number, clearance: number) => ({
    position: 'absolute',
    insetBlockStart: top,
    insetInlineEnd: end,
    zIndex: 3,
    display: 'flex',
    flexDirection: 'column',
    gap: stylex.env.space.one,
    width: `min(22rem, ${room}px)`,
    maxHeight: `calc(100% - ${top + clearance}px)`,
    overflow: 'hidden',
    pointerEvents: 'none',
    transitionDuration: { default: '150ms', '@media (prefers-reduced-motion: reduce)': '0s' },
    transitionProperty: 'inset-inline-end',
    transitionTimingFunction: 'ease-out',
  }),
  // The chip of the design file at the top of the free canvas, at its end beside the rail of the inspector, while the inspector is folded: its name, the dot of unsaved changes and the menu of the file, in the shell of a cluster.
  fileChip: (top: number, end: number, room: number) => ({
    position: 'absolute',
    insetBlockStart: top,
    insetInlineEnd: end,
    zIndex: 3,
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.one,
    maxWidth: room,
    paddingBlock: stylex.env.space.half,
    paddingInlineStart: stylex.env.space.oneAndHalf,
    paddingInlineEnd: stylex.env.space.half,
    borderRadius: 14,
    backgroundColor: stylex.env.color.raised,
    boxShadow: `inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 30%, transparent), 0 10px 30px -12px light-dark(rgb(0 0 0 / 0.2), rgb(0 0 0 / 0.5)), 0 1px 3px light-dark(rgb(0 0 0 / 0.06), rgb(0 0 0 / 0.3)), inset 0 1px 0 light-dark(transparent, rgb(255 255 255 / 0.07))`,
    fontSize: stylex.env.fontSize.small,
    fontWeight: 600,
  }),
  // The name of the design on its chip, in the serif of names.
  chipName: {
    fontFamily: stylex.env.font.serif,
    fontSize: stylex.env.fontSize.body,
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
  // The hints of the blank canvas as they come in, faint at first, at once where the person asks for less motion.
  fading: {
    animationDuration: { default: '150ms', '@media (prefers-reduced-motion: reduce)': '0s' },
    animationName: fadeIn,
    animationTimingFunction: 'ease-out',
  },
  // The hints of the blank canvas: one quiet line in the middle of the free canvas, its hints apart by space alone, wrapped on a narrow canvas; they take no pointer, so that a double click on them adds a box as anywhere on the canvas.
  hintsAt: (start: number, end: number) => ({
    insetInlineStart: start,
    insetInlineEnd: end,
  }),
  hints: {
    position: 'absolute',
    insetBlockStart: '50%',
    display: 'flex',
    flexWrap: 'wrap',
    justifyContent: 'center',
    columnGap: stylex.env.space.two,
    rowGap: stylex.env.space.half,
    margin: 0,
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
    pointerEvents: 'none',
    transform: 'translateY(-50%)',
  },
  // A key of a hint, drawn as a key: a hairline and a lower edge, in the face of code.
  keycap: {
    marginInlineEnd: stylex.env.space.half,
    paddingInline: stylex.env.space.half,
    borderRadius: stylex.env.space.half,
    backgroundColor: stylex.env.color.raised,
    boxShadow: `inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 35%, transparent), inset 0 -1px 0 color-mix(in oklch, ${stylex.env.color.border} 60%, transparent)`,
    color: stylex.env.color.text,
    fontFamily: stylex.env.font.mono,
    fontVariantNumeric: 'tabular-nums',
    fontSize: stylex.env.fontSize.small,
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
  // A wire at rest, a step quieter than ink, in the quieter color of text, so that the ink of a wire under the pointer or selected stands out by more than its weight.
  wire: {
    fill: 'none',
    stroke: stylex.env.color.mutedText,
    strokeWidth: 2,
    transitionDuration: {
      default: '120ms',
      '@media (prefers-reduced-motion: reduce)': '0s',
    },
    transitionProperty: 'stroke, stroke-width',
  },
  // A band of the ground under every wire, wider than the wire, so that where two wires cross, the one drawn over parts the one under, and each reads on through the crossing.
  wireHalo: {
    fill: 'none',
    stroke: stylex.env.color.ground,
    strokeWidth: 6,
  },
  // The wire the pointer is over, in ink and thicker, as its ends are highlighted.
  hoveredWire: {
    stroke: stylex.env.color.text,
    strokeWidth: 3,
  },
  // The selected wire, in full ink, thicker still, and with a glow of ink along it, so that it stands out by its weight and its glow and not by its color alone, as a selected box is ringed.
  chosenWire: {
    stroke: stylex.env.color.accent,
    strokeWidth: 3.5,
    filter: `drop-shadow(0 0 3px color-mix(in oklch, ${stylex.env.color.accent} 60%, transparent))`,
  },
  // A wire whose signal flows, while the design runs and while what its run gave stands, and the wire under the pointer or selected, which shows the way its signal goes: dashed, its dashes moving toward the input it enters. It stays whole and still where the person asks for less motion, as the motion is what tells the way.
  flowingWire: {
    strokeDasharray: {
      default: '6 6',
      '@media (prefers-reduced-motion: reduce)': 'none',
    },
    animationName: {
      default: flow,
      '@media (prefers-reduced-motion: reduce)': 'none',
    },
    animationDuration: '600ms',
    animationTimingFunction: 'linear',
    animationIterationCount: 'infinite',
  },
  // A wire Lean refuses, in the danger and dashed, selected or not, still as no signal flows along it, as a box Lean refuses is edged in the danger.
  refusedWire: {
    stroke: stylex.env.color.danger,
    strokeDasharray: '8 3',
    animationName: 'none',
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
  // A port with a wire: its handle is filled, as the end of the wire, and glows under the pointer and under focus, as its fill is ink already.
  wired: {
    [handle.fill]: stylex.env.color.text,
    [handle.ring]: stylex.env.color.text,
    [handle.halo]: {
      default: 'transparent',
      ':hover': `color-mix(in oklch, ${stylex.env.color.accent} 30%, transparent)`,
      ':focus-visible': `color-mix(in oklch, ${stylex.env.color.accent} 30%, transparent)`,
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
});

/** Says why a wire was refused, by the ports it would join of the boxes of a design, as the design places them by whether the checker elaborates the texts of Lean, and the two types that do not unify or the loop through no delay it would close, as the canvas announces it, a notification shows it and the inspector says it. */
export const refusalOf = (design: Design.Design, expert: boolean, refusal: Typing.Refusal) =>
  `Refused the wire from ${refusal.wire.from.port} of ${nameOf(design.boxes.map(placedOf(design, expert)), refusal.wire.from.box)} into ${refusal.wire.to.port} of ${nameOf(design.boxes.map(placedOf(design, expert)), refusal.wire.to.box)}: ${refusal._tag === 'Mismatch' ? `the output gives ${Typing.format(refusal.from)}, and the input takes ${Typing.format(refusal.to)}.` : 'it closes a loop through no delay, where a value would wait on itself.'}`;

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
  styled(h.span, labelled ? styles.name : common.unseen).children(name),
]);

/** The hints of the blank canvas, one quiet line in its middle until the first box: how to add a box, search and open a file, their keys drawn as keys. */
const hints = EditorDef.fragment((h, frame: Geometry.Frame) =>
  styled(
    h.p.key('hints'),
    styles.hints,
    styles.hintsAt(frame.start + 16, frame.end + 16),
    styles.fading,
  ).children(
    [
      ['Double-click', 'to add a box'],
      ['Tab', 'to search'],
      ['Drop a file', 'to open'],
    ].map(([key, rest]) =>
      h.span.children(styled(h.kbd, styles.keycap).children(key ?? ''), rest ?? ''),
    ),
  ),
);

/**
 * The canvas: the wires, drawn under the boxes, every box with its header and its ports, and over them the guides of a drag, the marquee, what the canvas says while it holds no box, the quick search and the context menu where they were opened, the notifications in its top right corner, and the two clusters of controls along its bottom, the navigation and the actions.
 *
 * The panel takes focus, so that the arrow keys pan the view and Tab steps through the boxes, and holds the pointer that presses it where no box lies, so that a marquee or a pan follows the pointer wherever it goes; a double click there opens the quick search, and a right click the context menu. Every cluster and every card over the canvas hears its own presses, clicks and keys, so that none of them reaches the canvas.
 */
export const stage = EditorDef.fragment((h, model: EditorModel) => {
  // Whether the canvas shows the start screen, and whether it is blank, an empty design the person chose to draw on.
  const starting = isStarting(model);
  const blank = isBlank(model);
  // The free canvas between the floating panels, which the hints, the notifications and the clusters lie in.
  const frame = frameOf(model);
  const free = (model.panel?.width ?? Number.POSITIVE_INFINITY) - frame.start - frame.end;
  const placed = model.design.boxes.map(placedOf(model.design, isExpert(model)));
  // The place of every box, which every wire goes around.
  const obstacles = model.design.boxes.map(boundsOfBox);
  const source = sourceOf(model);
  const aimed = aimedOf(model);
  const rejected = rejectedOf(model);
  // The types of the design as its wires solve them; a design whose types do not unify, as one read from a file may be, solves none, and its ports show their own types.
  const substitution = Result.getOrElse(Typing.solve(model.design, isExpert(model)), () =>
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
            .filter((port) =>
              takes(model.design, isExpert(model), source, { box: box.id, port: port.name }),
            )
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
  // How far apart the dots of the grid lie on the screen, `Geometry.dotSpacingOf`; and how much of each dot is drawn, less the further the view zooms out.
  const spacing = Geometry.dotSpacingOf(model.view.zoom);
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
  // Whether the signals of the design flow along every wire.
  const flowing = isFlowing(model);
  // The wire the pointer rests on, on the canvas or on its row of the outline, which thickens and whose ends glow.
  const hovered =
    model.hoveredWire ?? (model.highlighted?._tag === 'Wire' ? model.highlighted.to : null);
  return (
    styled(
      h.section
        .ref(canvas)
        .attrs({ 'aria-label': 'Canvas', tabindex: '0', inert: starting ? '' : undefined }),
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
      .on('pointerleave', EditorMessage.LeftCanvas())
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
        styled(h.p.attr('role', 'status'), common.unseen).children(
          source !== null
            ? `Drawing a wire from ${source.port} of ${nameOf(placed, source.box)}. Choose an input port of another box, or press Escape.`
            : model.refused !== null
              ? refusalOf(model.design, isExpert(model), model.refused)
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
                  (flowing ||
                    (hovered?.box === wire.to.box && hovered.port === wire.to.port) ||
                    (model.selected?._tag === 'Wire' &&
                      model.selected.to.box === wire.to.box &&
                      model.selected.to.port === wire.to.port)) &&
                    styles.flowingWire,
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
                  // A mouse or a pen rests on a wire; a touch taps it, which selects it rather than hovers.
                  .on('pointerenter', ({ pointerType }) =>
                    pointerType === 'touch'
                      ? undefined
                      : EditorMessage.EnteredWire({ to: wire.to }),
                  )
                  .on('pointerleave', EditorMessage.LeftWire()),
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
                    model.view.zoom < Geometry.labelZooms.titles && common.unseen,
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
        // The hints of the blank canvas.
        blank ? [hints(h, frame)] : [],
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
        // While the inspector is folded, the design file stays named at the top of the free canvas beside its rail, with its menu.
        model.inspectorFolded
          ? [
              styled(
                h.div.key('file').attrs({ role: 'group', 'aria-label': 'Design file' }),
                styles.fileChip(
                  Geometry.floatMargin,
                  frame.end,
                  Math.max(free - Geometry.floatMargin * 2, 0),
                ),
              )
                .on('pointerdown', () => undefined)
                .on('click', () => undefined)
                .on('dblclick', () => undefined)
                .on('keydown', () => undefined)
                .children(
                  styled(h.span, common.cut, styles.chipName).children(
                    model.file?.name ?? 'Untitled design',
                  ),
                  isDirty(model)
                    ? [
                        styled(
                          h.span.key('dirty').attrs({
                            role: 'img',
                            'aria-label': 'Unsaved changes',
                            title: 'Unsaved changes',
                          }),
                          common.dirty,
                        ),
                      ]
                    : [],
                  fileMenuButton(h, model),
                ),
            ]
          : [],
        // The notifications, the newest first, three at most, at the top of the free canvas at its end, under the chip of the file where it lies there.
        styled(
          h.div.attrs({ role: 'region', 'aria-label': 'Notifications' }),
          styles.toasts(
            model.inspectorFolded
              ? Geometry.floatMargin * 2 + Geometry.clusterHeight
              : Geometry.floatMargin,
            frame.end,
            Math.max(free - Geometry.floatMargin * 2, 0),
            Geometry.fitInsets.bottom,
          ),
        ).children(
          Array.reverse(model.toasts.slice(-3)).map((toast) =>
            styled(
              h.div.key(`toast:${toast.id}`),
              common.toast,
              toast.kind === 'error' && styles.toastError,
            )
              // A mouse or a pen resting on the notification holds it; a touch only taps it.
              .on('pointerenter', ({ pointerType }) =>
                pointerType === 'touch'
                  ? undefined
                  : EditorMessage.HoveredToast({ id: toast.id, paused: true }),
              )
              .on('pointerleave', EditorMessage.HoveredToast({ id: toast.id, paused: false }))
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
                        common.button,
                        styles.toastButton,
                      ).children(toast.action === 'undo' ? 'Undo' : 'Show'),
                    ],
                styled(
                  Button(h, {
                    element: h.button.key('dismiss'),
                    onPress: EditorMessage.DismissedToast({ id: toast.id }),
                  }).attrs({ 'aria-label': 'Dismiss', title: 'Dismiss' }),
                  common.button,
                  styles.toastButton,
                ).children(icon(h, Glyph.controls.clear)),
              ),
          ),
        ),
        // The two clusters along the bottom of the canvas, the only controls that stay on it; the actions only where a checker of the image of the palette answers, as nothing else checks a design. While the start screen shows they are away, and come in as it is left; their keys work as ever.
        styled(
          h.div.attrs(starting ? { inert: '', 'data-away': '' } : {}),
          styles.dock(frame.start, frame.barsEnd, Geometry.floatMargin),
          starting && styles.dockAway,
        ).children(
          styled(h.div, styles.dockSide).children(navigation(h, model)),
          model.capabilities?.check !== true
            ? []
            : styled(
                h.div.attrs({ role: 'group', 'aria-label': 'Design' }),
                common.cluster,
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
                          common.button,
                          common.square,
                          styles.primary,
                          common.snug,
                        ).children(
                          styled(h.span.attr('aria-hidden', 'true'), common.spinner),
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
                          common.button,
                          common.square,
                          styles.primary,
                          common.snug,
                          (checking || model.design.boxes.length === 0) && styles.unavailable,
                        ).children(icon(h, Glyph.controls.run), 'Run'),
                ),
          styled(h.div, styles.dockSide, styles.dockEnd),
        ),
      )
  );
});

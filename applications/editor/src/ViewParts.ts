import * as stylex from '@stylexjs/stylex';
import { Array, Option } from 'effect';

import type * as Design from '#src/Design';
import { EditorDef, boxName } from '#src/EditorDefinition';
import * as Glyph from '#src/Glyph';
import * as Palette from '#src/Palette';
import { type Style, styled } from '#src/Styled';
import * as Typing from '#src/Typing';

// Relative, as StyleX finds variables by the path of the module that defines them.
import { category } from './Category.stylex';

/** A full turn, which the ring of work going on takes over and over. */
const spin = stylex.keyframes({
  to: { transform: 'rotate(1turn)' },
});

/** A notification coming in from the side it lies on, faint at first. */
const slideIn = stylex.keyframes({
  from: { opacity: 0, transform: 'translateX(12px)' },
});

/** The styles more than one panel of the editor draws with. Every length and color comes from `stylex.env`, which the Vite config works out with Falkara Presentation. */
export const common = stylex.create({
  panel: {
    minWidth: 0,
    padding: stylex.env.space.two,
    overflow: 'auto',
    backgroundColor: stylex.env.color.panel,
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
  // What is read aloud and not seen, as the label of the search, which its glyph and its placeholder show.
  unseen: {
    position: 'absolute',
    width: 1,
    height: 1,
    overflow: 'hidden',
    clipPath: 'inset(50%)',
    whiteSpace: 'nowrap',
  },
  chevronOpen: {
    transform: 'rotate(90deg)',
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
  // A glyph, drawn in the color of the text around it.
  icon: {
    flexShrink: 0,
    fill: 'none',
    stroke: 'currentColor',
    strokeLinecap: 'round',
    strokeLinejoin: 'round',
    strokeWidth: 1.5,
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
  // The key of an item or of a control, quiet, in the type of code.
  keys: {
    color: stylex.env.color.mutedText,
    fontFamily: 'ui-monospace, monospace',
    fontSize: stylex.env.fontSize.small,
  },
  hintText: {
    margin: 0,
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
  // A view comes in from the side it lies on, faint at first, in 150 milliseconds, at once where the person asks for less motion; a hidden view keeps its place, unseen and out of reach.
  shownView: {
    animationName: slideIn,
    animationDuration: {
      default: '150ms',
      '@media (prefers-reduced-motion: reduce)': '0s',
    },
    animationTimingFunction: 'cubic-bezier(0.2, 0, 0, 1)',
  },
  // What Lean refuses, in full, in the danger, edged at its start by a bar of it, so that it is told by a shape too.
  problem: {
    marginBlock: stylex.env.space.one,
    paddingInlineStart: stylex.env.space.one,
    boxShadow: `inset 2px 0 0 ${stylex.env.color.danger}`,
    color: stylex.env.color.danger,
    fontSize: stylex.env.fontSize.small,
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
});

/** The colors of every group of the palette, set on its card, on a tile and on a box of its category for what lies in them to read: the neutral colors of the editor for the pinned group, whose tiles each take the colors of their own category, and the three colors of its hue for every category. */
export const groupColors = stylex.create({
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
  field: {
    [category.surface]: stylex.env.color.fieldSurface,
    [category.tint]: stylex.env.color.fieldTint,
    [category.ink]: stylex.env.color.fieldInk,
  },
  order: {
    [category.surface]: stylex.env.color.orderSurface,
    [category.tint]: stylex.env.color.orderTint,
    [category.ink]: stylex.env.color.orderInk,
  },
  booleanAlgebra: {
    [category.surface]: stylex.env.color.booleanAlgebraSurface,
    [category.tint]: stylex.env.color.booleanAlgebraTint,
    [category.ink]: stylex.env.color.booleanAlgebraInk,
  },
  conditional: {
    [category.surface]: stylex.env.color.conditionalSurface,
    [category.tint]: stylex.env.color.conditionalTint,
    [category.ink]: stylex.env.color.conditionalInk,
  },
  signals: {
    [category.surface]: stylex.env.color.signalsSurface,
    [category.tint]: stylex.env.color.signalsTint,
    [category.ink]: stylex.env.color.signalsInk,
  },
});

/** A glyph of `src/Glyph.ts`, drawn on a square of sixteen, for the eye alone, as the words beside it or the label of its control say the same. */
export const icon = EditorDef.fragment((h, paths: ReadonlyArray<string>, style?: Style) =>
  styled(
    h.svg.attrs({ viewBox: '0 0 16 16', width: '16', height: '16', 'aria-hidden': 'true' }),
    common.icon,
    style,
  ).children(paths.map((path, index) => h.path.key(`${index}`).attr('d', path))),
);

/** The keys the list of the palette hears, besides a letter or a digit, which goes to a row by its title. */
export const listKeys = ['ArrowDown', 'ArrowUp', 'ArrowLeft', 'ArrowRight', 'Home', 'End'];

/** A title with the part of it a search matches marked, the first one, in any case; the title as it is where the search is empty or matches no part of it. */
export const marked = EditorDef.fragment((h, title: string, search: string) => {
  const query = search.trim().toLowerCase();
  const start = query === '' ? -1 : title.toLowerCase().indexOf(query);
  return start < 0
    ? [title]
    : [
        title.slice(0, start),
        styled(h.mark, common.match).children(title.slice(start, start + query.length)),
        title.slice(start + query.length),
      ];
});

/** A box of a design with the primitive it is of. */
export type Placed = { readonly box: Design.Box; readonly primitive: Palette.Primitive };

/** A box of a design with the primitive it is of, with the ports and the parameters the design places it with by whether the checker elaborates the texts of Lean, `Palette.ofBox`; a box whose primitive the palette does not offer, as in a design file written for a later theory, is shown by the name of the primitive, with no ports. */
export const placedOf =
  (design: Design.Design, expert: boolean) =>
  (box: Design.Box): Placed => ({
    box,
    primitive: Option.getOrElse(
      Palette.ofBox(expert, design.boxes, box.primitive),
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
        delay: false,
        source: { lean: '', effect: '' },
      }),
    ),
  });

/** Writes the type of a port of a box as the types of the design solve it: in the type parameters of the box, each as the wires of the design bind it. */
export const typeTextOf = (
  substitution: Typing.Substitution,
  box: Design.Box,
  primitive: Palette.Primitive,
  port: Palette.Port,
) => Typing.format(Typing.apply(substitution, Typing.rename(box.id, primitive, port.type)));

/** The name a box of an id goes by among the boxes of the design, as `boxName` gives it; an id no box has goes by itself. */
export const nameOf = (placed: ReadonlyArray<Placed>, id: string): string =>
  Option.match(
    Array.findFirst(placed, ({ box }) => box.id === id),
    { onNone: () => id, onSome: ({ box }) => boxName(box) },
  );

/** The name a wire goes by where a person reads it: the box it leaves, the box it enters and the input port it enters, as `Series 1 → Map input 2: machine`; and the output port it leaves too, when the box it leaves has more than one. */
export const wireNameOf = (placed: ReadonlyArray<Placed>, wire: Design.Wire) =>
  `${nameOf(placed, wire.from.box)}${placed.some(({ box, primitive }) => box.id === wire.from.box && primitive.outputs.length > 1) ? `: ${wire.from.port}` : ''} → ${nameOf(placed, wire.to.box)}: ${wire.to.port}`;

/** The keys of the controls of the canvas, written as macOS writes them, which the titles of the controls and the items of the menus show beside what they do. */
export const keysOf = {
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

/** The chip of a box: the glyph of its primitive in the ink of its category on its tint, as a row of the palette and the header of the box show it; neutral for a primitive the palette does not offer. */
export const chip = EditorDef.fragment((h, box: Design.Box) =>
  Option.match(Palette.find(box.primitive), {
    onNone: () => styled(h.span.attr('aria-hidden', 'true'), common.badge),
    onSome: (primitive) =>
      styled(
        h.span.attr('aria-hidden', 'true'),
        groupColors[Palette.categoryOf(primitive)],
        common.badge,
      ).children(icon(h, Glyph.ofPrimitive(primitive))),
  }),
);

/** A connection of a port to a port of another box, written as `port → Box: port`, the names of the ports quieter than the name of the box, which is cut short in the middle of the line, between the ports, rather than wrapped, so that both ports stay read. */
export const connection = EditorDef.fragment(
  (h, port: string, arrow: '→' | '←', other: string, otherPort: string) => [
    styled(h.span, common.quiet, common.keep).children(port),
    styled(h.span, common.quiet, common.keep).children(` ${arrow} `),
    styled(h.span, common.cut).children(other),
    styled(h.span, common.quiet, common.keep).children(`: ${otherPort}`),
  ],
);

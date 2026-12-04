import * as Color from '@falkara/presentation/Color';
import * as Fluid from '@falkara/presentation/Fluid';
import * as Space from '@falkara/presentation/Space';
import * as Typography from '@falkara/presentation/Typography';
import { Array, Data, Effect, Rational, Record } from 'effect';

/** The intent of the type scale of the editor: a ratio of a minor third between consecutive steps at every viewport width, and body text that stays at the default font size, as the editor is a tool whose panels and boxes hold one size from the narrowest window to the widest. */
const scaleOptions = {
  minimumFactor: Rational.makeUnsafe(6n, 5n),
  maximumFactor: Rational.makeUnsafe(6n, 5n),
  maximumBodyFontSize: Typography.defaultFontSize,
};

/**
 * The colors of the editor, the one decision of the design language that Falkara Presentation leaves to a project, each in the light scheme and in the dark, written in oklch() as the library reads it. The language is ink, paper and proof: the interface itself is monochrome, and color is kept for the mathematics, the hues of the categories, and for what Lean says, the green of what it proved and the red of what it refused.
 *
 * The neutrals are warm and nearly without chroma, of a hue between 75 and 85 at a chroma of 0.008 at most: in the dark scheme ink, the ground a warm near-black, the panel a step lighter and the raised surface a step lighter again, and the lifted surface of a card under the pointer once more; in the light scheme paper, the ground a warm off-white, the panel lighter and the raised and lifted surfaces white, as a shadow lifts them. The text is a slightly warm near-black on paper and near-white on ink, and the quieter text keeps its role. The accent is ink, the color of text at full strength: what is selected, focused or primary is drawn in ink, Run alone filled with it, its words in the color of the ground, a black button on paper and a white one on ink. As the accent is no hue, nothing tells it from text by color alone: a wire at rest is drawn in the quieter text and one under the pointer or selected in ink and thicker, a selected box is ringed, and a wired port glows under the pointer. The tint, which a tile being dragged or a button under the pointer takes, is a film of ink about ten percent over the panel, and the wash of an item under the pointer a step off the panel toward the ground in the light scheme and toward the raised surface in the dark. The proved green is for what Lean accepted alone, No problems of the chip of the check, and the danger red for a deletion and for what the editor or Lean refuses.
 *
 * Every category of the palette has three colors of a hue of its own, a surface a step off the panel, a tint a step further and an ink as dark as text in the light scheme and as light in the dark, and they are the only hues of the editor at rest. Their hues lie about thirty degrees apart around the circle, with the danger and the proved green among them: the rose of the field, the danger, the orange of the conditional, the amber of runs, the olive of the Boolean algebra, the proved green, the green of signals, the teal of transformations, the sky of the order, the blue of machines and the violet of compositions. Each is as saturated as sRGB holds at its lightness, so that it sings against the neutral chrome, its surfaces in the light scheme held back by the gamut more than its inks.
 *
 * The start screen lies on a living background that drifts between the ground and three colors close to it, the drift colors: a warm paper and two hues of the categories the chosen mode offers, the rose of the field and the sky of the order for Signals, and the olive of the Boolean algebra and the green of signals for Circuits, each at a low chroma and a few points of lightness off the ground, so that the field stays within a narrow band around it. The text of a design file in View JSON is in ink, its keys in weight 600 and its punctuation in the quieter text. The dots of the grid are the one color drawn for the eye alone, as a box placed anywhere rests on the grid whether it shows or not: barely off the ground, so that the grid is felt rather than seen and never competes with the wires, and held to no contrast.
 */
const colors = {
  ground: { light: 'oklch(96.5% 0.007 85)', dark: 'oklch(15% 0.004 75)' },
  panel: { light: 'oklch(99% 0.003 85)', dark: 'oklch(19.5% 0.005 75)' },
  raised: { light: 'oklch(100% 0 0)', dark: 'oklch(24.5% 0.006 75)' },
  // The solid track of the slider of the mode and the keycaps on the start screen, a small step lighter than the ground, so that no dot of the grid and nothing of the living background shows through them, and a step under the raised surface of the thumb.
  track: { light: 'oklch(98.2% 0.005 85)', dark: 'oklch(18.5% 0.005 75)' },
  lifted: { light: 'oklch(100% 0 0)', dark: 'oklch(28.5% 0.007 75)' },
  driftPaper: { light: 'oklch(94% 0.008 80)', dark: 'oklch(19% 0.008 75)' },
  driftField: { light: 'oklch(95% 0.02 355)', dark: 'oklch(18% 0.03 355)' },
  driftOrder: { light: 'oklch(97% 0.012 235)', dark: 'oklch(13.5% 0.02 235)' },
  driftBooleanAlgebra: { light: 'oklch(95% 0.025 115)', dark: 'oklch(18% 0.03 115)' },
  driftSignals: { light: 'oklch(97% 0.016 175)', dark: 'oklch(13.5% 0.02 175)' },
  text: { light: 'oklch(20% 0.006 75)', dark: 'oklch(95% 0.006 85)' },
  mutedText: { light: 'oklch(42% 0.008 75)', dark: 'oklch(78% 0.008 80)' },
  // A step quieter than the quieter text where the contrast allows it, in the dark scheme; in the light one the quieter text is already at the least contrast WCAG 2.2 Contrast (Enhanced) allows on the wash and the paper, so the two are one.
  faintText: { light: 'oklch(42% 0.008 75)', dark: 'oklch(75.5% 0.008 80)' },
  border: { light: 'oklch(56% 0.008 75)', dark: 'oklch(60% 0.008 80)' },
  grid: { light: 'oklch(85% 0.007 80)', dark: 'oklch(27.5% 0.006 75)' },
  accent: { light: 'oklch(20% 0.006 75)', dark: 'oklch(95% 0.006 85)' },
  danger: { light: 'oklch(43% 0.17 27)', dark: 'oklch(77% 0.13 27)' },
  proved: { light: 'oklch(40% 0.108 150)', dark: 'oklch(81% 0.15 150)' },
  wash: { light: 'oklch(95% 0.006 80)', dark: 'oklch(26% 0.006 75)' },
  tint: { light: 'oklch(90.5% 0.007 75)', dark: 'oklch(29.5% 0.006 80)' },
  fieldSurface: { light: 'oklch(97.5% 0.012 355)', dark: 'oklch(24% 0.028 355)' },
  fieldTint: { light: 'oklch(92% 0.043 355)', dark: 'oklch(33% 0.065 355)' },
  fieldInk: { light: 'oklch(45% 0.16 355)', dark: 'oklch(82% 0.1 355)' },
  conditionalSurface: { light: 'oklch(97.5% 0.013 55)', dark: 'oklch(24% 0.026 55)' },
  conditionalTint: { light: 'oklch(92% 0.046 55)', dark: 'oklch(33% 0.06 55)' },
  conditionalInk: { light: 'oklch(45% 0.108 55)', dark: 'oklch(82% 0.1 55)' },
  runsSurface: { light: 'oklch(97.5% 0.02 85)', dark: 'oklch(24% 0.026 85)' },
  runsTint: { light: 'oklch(92% 0.06 85)', dark: 'oklch(33% 0.06 85)' },
  runsInk: { light: 'oklch(45% 0.09 85)', dark: 'oklch(82% 0.11 85)' },
  booleanAlgebraSurface: { light: 'oklch(97.5% 0.02 115)', dark: 'oklch(24% 0.026 115)' },
  booleanAlgebraTint: { light: 'oklch(92% 0.06 115)', dark: 'oklch(33% 0.06 115)' },
  booleanAlgebraInk: { light: 'oklch(45% 0.095 115)', dark: 'oklch(82% 0.11 115)' },
  signalsSurface: { light: 'oklch(97.5% 0.02 175)', dark: 'oklch(24% 0.026 175)' },
  signalsTint: { light: 'oklch(92% 0.06 175)', dark: 'oklch(33% 0.055 175)' },
  signalsInk: { light: 'oklch(45% 0.082 175)', dark: 'oklch(82% 0.1 175)' },
  transformationsSurface: { light: 'oklch(97.5% 0.018 205)', dark: 'oklch(24% 0.026 205)' },
  transformationsTint: { light: 'oklch(92% 0.05 205)', dark: 'oklch(33% 0.05 205)' },
  transformationsInk: { light: 'oklch(45% 0.074 205)', dark: 'oklch(82% 0.09 205)' },
  orderSurface: { light: 'oklch(97.5% 0.012 235)', dark: 'oklch(24% 0.026 235)' },
  orderTint: { light: 'oklch(92% 0.043 235)', dark: 'oklch(33% 0.055 235)' },
  orderInk: { light: 'oklch(45% 0.093 235)', dark: 'oklch(82% 0.09 235)' },
  machinesSurface: { light: 'oklch(97.5% 0.01 265)', dark: 'oklch(24% 0.028 265)' },
  machinesTint: { light: 'oklch(92% 0.036 265)', dark: 'oklch(33% 0.065 265)' },
  machinesInk: { light: 'oklch(45% 0.15 265)', dark: 'oklch(82% 0.087 265)' },
  compositionsSurface: { light: 'oklch(97.5% 0.016 315)', dark: 'oklch(24% 0.028 315)' },
  compositionsTint: { light: 'oklch(92% 0.055 315)', dark: 'oklch(33% 0.065 315)' },
  compositionsInk: { light: 'oklch(45% 0.16 315)', dark: 'oklch(82% 0.1 315)' },
};

/** The categories of the palette, each with three colors of its own hue, so that a person tells the categories apart, in the palette and on the canvas, by more than their glyphs: the surface of its group in the palette, the tint its glyph and the header of a box of it sit on, and the ink of its glyph. */
const categories = [
  'field',
  'order',
  'booleanAlgebra',
  'conditional',
  'machines',
  'transformations',
  'compositions',
  'runs',
  'signals',
] as const;

/** Every color of text against every background it is set on, by the names of the colors: text, quieter text, the faint text a step quieter still of the second line of a mode not chosen on the start screen, on the ground, the wash, every color the living background drifts through and the solid track of the slider, which the text and the quieter text are set on too, the accent of a selected item or port, and the danger of a deletion and of what the editor or Lean refuses, on the ground, a panel and a raised surface; the proved green of No problems on the raised surface of its cluster and on the wash of its chip under the pointer; the text and the quieter text of a surface of the start screen under the pointer, lifted; the text of the chosen mode on the tint; the text and the quieter text of the start screen on every color its living background drifts through, the lightest and the darkest among them, as the background blends between them and the ground; and the text and the quieter text of a tile of the palette or a button on its wash, and the text of a tile being dragged or a button under the pointer on its tint; the color of the ground as the text of Run, which is filled with the accent; the danger of a deletion on the wash of its button under the pointer; and of every category, the text and the quieter text on the surface of its group, and the text of the header of a box of it on its tint. */
const pairs: ReadonlyArray<{
  readonly text: keyof typeof colors;
  readonly background: keyof typeof colors;
}> = [
  { text: 'text', background: 'ground' },
  { text: 'text', background: 'panel' },
  { text: 'text', background: 'raised' },
  { text: 'mutedText', background: 'ground' },
  { text: 'mutedText', background: 'panel' },
  { text: 'mutedText', background: 'raised' },
  { text: 'text', background: 'lifted' },
  { text: 'mutedText', background: 'lifted' },
  { text: 'text', background: 'driftPaper' },
  { text: 'mutedText', background: 'driftPaper' },
  { text: 'text', background: 'driftField' },
  { text: 'mutedText', background: 'driftField' },
  { text: 'text', background: 'driftOrder' },
  { text: 'mutedText', background: 'driftOrder' },
  { text: 'text', background: 'driftBooleanAlgebra' },
  { text: 'mutedText', background: 'driftBooleanAlgebra' },
  { text: 'text', background: 'driftSignals' },
  { text: 'mutedText', background: 'driftSignals' },
  { text: 'text', background: 'track' },
  { text: 'mutedText', background: 'track' },
  { text: 'faintText', background: 'track' },
  { text: 'faintText', background: 'ground' },
  { text: 'faintText', background: 'wash' },
  { text: 'faintText', background: 'driftPaper' },
  { text: 'faintText', background: 'driftField' },
  { text: 'faintText', background: 'driftOrder' },
  { text: 'faintText', background: 'driftBooleanAlgebra' },
  { text: 'faintText', background: 'driftSignals' },
  { text: 'accent', background: 'panel' },
  { text: 'accent', background: 'raised' },
  { text: 'danger', background: 'panel' },
  { text: 'danger', background: 'raised' },
  { text: 'proved', background: 'raised' },
  { text: 'proved', background: 'wash' },
  { text: 'text', background: 'wash' },
  { text: 'mutedText', background: 'wash' },
  { text: 'text', background: 'tint' },
  { text: 'ground', background: 'accent' },
  { text: 'danger', background: 'wash' },
  ...categories.flatMap((category) => [
    { text: 'text', background: `${category}Surface` } as const,
    { text: 'mutedText', background: `${category}Surface` } as const,
    { text: 'text', background: `${category}Tint` } as const,
  ]),
];

/** The contrast ratio WCAG 2.2 Non-text Contrast requires of a component's boundary or state and of a graphic that tells something, against what lies next to it. */
const nonTextContrastRatio = Rational.fromBigInt(3n);

/** Every color drawn as a boundary, a state or a graphic against every background it lies on, by the names of the colors: the border of a box, a button, a field and a port on each level; the accent of a selected box on its surface, of a selected wire on the ground and of focus on a panel; a wire under the pointer, drawn in the color of text, and a wire at rest, drawn in the quieter text, on the ground; and the danger of the outline of a box Lean refuses on its surface and of a wire Lean refuses on the ground; and the accent of a glyph of the palette and of the chosen mode on the tint, of a pin on the wash of its tile, and of the edge of a surface of the start screen under the pointer, lifted; the danger of the edge of a deletion on its panel; and of every category, the ink of its glyph on its tint and on the surface of its group, and the accent of focus on that surface. */
const boundaries: ReadonlyArray<{
  readonly element: keyof typeof colors;
  readonly background: keyof typeof colors;
}> = [
  { element: 'border', background: 'ground' },
  { element: 'border', background: 'panel' },
  { element: 'border', background: 'raised' },
  { element: 'accent', background: 'raised' },
  { element: 'accent', background: 'ground' },
  { element: 'accent', background: 'panel' },
  { element: 'text', background: 'ground' },
  { element: 'mutedText', background: 'ground' },
  { element: 'danger', background: 'raised' },
  { element: 'danger', background: 'ground' },
  { element: 'accent', background: 'tint' },
  { element: 'accent', background: 'wash' },
  { element: 'accent', background: 'lifted' },
  { element: 'danger', background: 'panel' },
  ...categories.flatMap((category) => [
    { element: `${category}Ink`, background: `${category}Tint` } as const,
    { element: `${category}Ink`, background: `${category}Surface` } as const,
    { element: 'accent', background: `${category}Surface` } as const,
  ]),
];

/** The failure of a color drawn as a boundary, a state or a graphic whose contrast against its background falls short of what WCAG 2.2 Non-text Contrast requires. */
export class NonTextContrastShortfall extends Data.TaggedError('NonTextContrastShortfall')<{
  /** Why the pair falls short, naming the colors and the scheme. */
  readonly message: string;
}> {}

/**
 * What StyleX hands to the styles of the editor as `stylex.env`: the type scale and the space scale of Falkara Presentation written as CSS lengths, its line height, and the colors of the editor, each as the CSS `light-dark()` of its two schemes, which the `color-scheme` of the document chooses between. It fails when the library refuses the intent of the scales, when a color of text falls short of the contrast WCAG 2.2 Contrast (Enhanced) requires against a background it is set on, or when a color drawn as a boundary, a state or a graphic falls short of what WCAG 2.2 Non-text Contrast requires, in either scheme, so that the build that reads it stops with the reason.
 */
export const environment = Effect.gen(function* () {
  const steps = yield* Typography.scale(scaleOptions);
  const small = yield* Effect.fromOption(Array.findFirst(steps, (step) => step.position === -1));
  const body = yield* Effect.fromOption(Array.findFirst(steps, (step) => step.position === 0));
  const heading = yield* Effect.fromOption(Array.findFirst(steps, (step) => step.position === 1));
  const display = yield* Effect.fromOption(Array.findFirst(steps, (step) => step.position === 2));
  const space = yield* Effect.forEach(
    yield* Space.scale({ maximumBodyFontSize: scaleOptions.maximumBodyFontSize }),
    Fluid.clamp,
  );
  // Every pair in both schemes, at the smallest step and the regular weight, where the contrast it needs is the highest.
  yield* Effect.forEach(['light', 'dark'] as const, (scheme) =>
    Effect.forEach(pairs, (pair) =>
      Color.verify({
        text: colors[pair.text][scheme],
        background: colors[pair.background][scheme],
        step: { minimumSize: small.minimumSize, maximumSize: small.maximumSize },
        fontWeight: 400,
      }),
    ),
  );
  // Every boundary in both schemes, decided on the exact colors as `Color.verify` decides.
  yield* Effect.forEach(['light', 'dark'] as const, (scheme) =>
    Effect.forEach(boundaries, (pair) =>
      Color.reaches(
        { text: colors[pair.element][scheme], background: colors[pair.background][scheme] },
        nonTextContrastRatio,
      ).pipe(
        Effect.flatMap((reached) =>
          reached
            ? Effect.void
            : Effect.fail(
                new NonTextContrastShortfall({
                  message: `Expected ${pair.element} on ${pair.background} in the ${scheme} scheme at a contrast of 3:1 at least, the ratio WCAG 2.2 Non-text Contrast requires`,
                }),
              ),
        ),
      ),
    ),
  );
  return {
    /** The steps of the type scale the editor sets text in: the small text of descriptions and ports, body text, the headings of the panels, and the titles of display, a step above them. */
    fontSize: {
      small: yield* Fluid.clamp(small),
      body: yield* Fluid.clamp(body),
      heading: yield* Fluid.clamp(heading),
      display: yield* Fluid.clamp(display),
    },
    /** The three voices of the type, each with one job: the serif, STIX Two Text, of the names of things, a panel, a design, a box, a dialog and the titles of the start screen; the sans, the face of the system, of everything operated or read as running text; and the mono, JetBrains Mono, of everything measured, typed or pressed, a type, a coordinate, a count, a key, the code of Lean and Effect. Beside them the one exception, the face of the wordmark, OpenMono, which sets the name Falkara Workspace on the start screen and nothing else, as it is the mark of the brand rather than the name of anything in a design. The faces the editor serves itself are declared in `src/Styles.css`, each after a fallback of the system that stands in until it arrives. */
    font: {
      serif: "'STIX Two Text', 'STIX Two', Georgia, serif",
      sans: 'system-ui, sans-serif',
      mono: "'JetBrains Mono', ui-monospace, monospace",
      wordmark: "'OpenMono', 'JetBrains Mono', ui-monospace, monospace",
    },
    /** The line height of text as a factor of its font size, written as the division it is, which CSS computes to the number. */
    lineHeight: `calc(${Rational.format(Typography.lineHeightFactor)})`,
    /** The steps of the space scale the editor spaces its layout with, named by the count of the spacing unit each is: a half, one, one and a half, two and three. */
    space: {
      half: yield* Effect.fromOption(Array.get(space, 0)),
      one: yield* Effect.fromOption(Array.get(space, 1)),
      oneAndHalf: yield* Effect.fromOption(Array.get(space, 2)),
      two: yield* Effect.fromOption(Array.get(space, 3)),
      three: yield* Effect.fromOption(Array.get(space, 5)),
    },
    /** The colors of the editor, verified above, each the color of its light scheme or of its dark as the `color-scheme` of the element it is used on says, which `src/Styles.css` sets on the document. */
    color: Record.map(colors, (color) => `light-dark(${color.light}, ${color.dark})`),
  };
});

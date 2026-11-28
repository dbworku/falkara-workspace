import * as Palette from '#src/Palette';

// The glyphs of the editor, each the paths of a drawing on a square of sixteen, stroked in the color of the text around it with round ends, so that a path of no length is a dot. A glyph is for the eye alone: the words beside it, or the label of its control, say the same.

/** The glyphs of the controls of the editor: the pin of a primitive, filled once it is pinned; the lens of the search and the cross that clears it; the chevron of a group; the panel with its side of the fold of the palette; and the tick of the check and the triangle of the run. */
export const controls = {
  pin: ['M6 2h4', 'M7 2v4l-2 3h6l-2-3V2z', 'M8 9v5'],
  sidebar: ['M2.5 2.5h11v11h-11z', 'M6.5 2.5v11'],
  search: ['M7 2.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9', 'M10.5 10.5l3 3'],
  clear: ['M4.5 4.5l7 7', 'M11.5 4.5l-7 7'],
  chevron: ['M6 4l4 4-4 4'],
  check: ['M3 8.5l3 3 7-7'],
  run: ['M5 3.5v9l7.5-4.5z'],
} satisfies Record<string, ReadonlyArray<string>>;

/** The glyph of every category, which a primitive with no glyph of its own takes: a square that holds its state, the arrow that maps a value to another, two squares joined, and values that flow on. */
const categories: Record<Palette.Category, ReadonlyArray<string>> = {
  machines: ['M2.5 2.5h11v11h-11z', 'M8 7v2', 'M7 8h2'],
  transformations: ['M2.5 5v6', 'M2.5 8h10', 'M10 5.5l2.5 2.5-2.5 2.5'],
  compositions: ['M1.5 5h5v6h-5z', 'M9.5 5h5v6h-5z', 'M6.5 8h3'],
  runs: ['M2 8h.01', 'M5.5 8h.01', 'M9 8h4.5', 'M11.5 6l2 2-2 2'],
};

/**
 * The glyph of every primitive, by its name, each drawing what it does, so that no two primitives are told apart by their titles alone. This is the one place of the editor that names primitives, for their glyphs only.
 */
const primitives: Record<string, ReadonlyArray<string>> = {
  // A Mealy machine: a box whose state turns around within it.
  'MealyMachine.make': ['M2.5 3.5h11v9h-11z', 'M6 8a2 2 0 1 0 2-2', 'M8 4.5V6h1.5'],
  // Its behavior: a machine that gives a stream of outputs.
  'MealyMachine.behavior': ['M1.5 5.5h5v5h-5z', 'M9 8h.01', 'M11.5 8h.01', 'M14 8h.01'],
  // Its steps: a machine that gives a stream of pairs, an output above the next state.
  'MealyMachine.steps': [
    'M1.5 5.5h5v5h-5z',
    'M9 6.5h.01',
    'M9 9.5h.01',
    'M11.5 6.5h.01',
    'M11.5 9.5h.01',
    'M14 6.5h.01',
    'M14 9.5h.01',
  ],
  // The machine that maps its outputs: a box with the arrow on its exit side.
  'MealyMachine.mapOutput': ['M1.5 4.5h7v7h-7z', 'M8.5 8h5', 'M11.5 6l2 2-2 2'],
  // The machine that maps its inputs: a box with the arrow on its entry side.
  'MealyMachine.mapInput': ['M1.5 8h5', 'M4.5 6l2 2-2 2', 'M7.5 4.5h7v7h-7z'],
  // Two machines in series: two boxes side by side, the one feeding the other.
  'MealyMachine.series': ['M1.5 5h5v6h-5z', 'M9.5 5h5v6h-5z', 'M6.5 8h3'],
  // Two machines in parallel: two boxes stacked, each with an input and an output of its own.
  'MealyMachine.parallel': [
    'M4.5 2h7v5h-7z',
    'M4.5 9h7v5h-7z',
    'M1.5 4.5h3',
    'M1.5 11.5h3',
    'M11.5 4.5h3',
    'M11.5 11.5h3',
  ],
};

/** The glyph of a primitive: its own, or, for a primitive with none, as from a later theory, that of its category, which the types of its ports give it. */
export const ofPrimitive = (primitive: Palette.Primitive): ReadonlyArray<string> =>
  primitives[primitive.name] ?? categories[Palette.categoryOf(primitive)];

import * as Palette from '#src/Palette';

// The glyphs of the editor, each the paths of a drawing on a square of sixteen, stroked in the color of the text around it with round ends, so that a path of no length is a dot. A glyph is for the eye alone: the words beside it, or the label of its control, say the same.

/** The glyphs of the controls of the editor: the pin of a primitive, filled once it is pinned; the lens of the search and the cross that clears it and dismisses a notification; the chevron of a group; the panel with the side the palette folds, the left, and its mirror for the inspector, which folds the right; the tick of the check and of a design Lean accepts, the triangle of the run and the square that stops it; the warning of a problem; the arrows of undo and redo; the bin that clears the canvas; the minus and the plus of the zoom and the corners of a fitted view; and the arrow back to the outline and the three dots of the menu of the design file; and on the start screen the document of Open a file, the box and the wire that count an example, the arrow that opens it, and the plus of Start your own. */
export const controls = {
  pin: ['M6 2h4', 'M7 2v4l-2 3h6l-2-3V2z', 'M8 9v5'],
  sidebar: ['M2.5 2.5h11v11h-11z', 'M6.5 2.5v11'],
  sidebarRight: ['M2.5 2.5h11v11h-11z', 'M9.5 2.5v11'],
  search: ['M7 2.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9', 'M10.5 10.5l3 3'],
  clear: ['M4.5 4.5l7 7', 'M11.5 4.5l-7 7'],
  chevron: ['M6 4l4 4-4 4'],
  check: ['M3 8.5l3 3 7-7'],
  run: ['M5 3.5v9l7.5-4.5z'],
  stop: ['M4.5 4.5h7v7h-7z'],
  warning: ['M8 2l6.5 11.5h-13z', 'M8 6.5v3', 'M8 11.5h.01'],
  undo: ['M5.5 3.5l-3 3 3 3', 'M2.5 6.5h7a4 4 0 0 1 0 8h-3'],
  redo: ['M10.5 3.5l3 3-3 3', 'M13.5 6.5h-7a4 4 0 0 0 0 8h3'],
  back: ['M10 3.5L5.5 8l4.5 4.5'],
  more: ['M3.5 8h.01', 'M8 8h.01', 'M12.5 8h.01'],
  zoomOut: ['M3.5 8h9'],
  zoomIn: ['M3.5 8h9', 'M8 3.5v9'],
  clearCanvas: ['M2.5 4.5h11', 'M6.5 4.5V2.5h3v2', 'M4 4.5l.5 9h7l.5-9', 'M6.75 7v4', 'M9.25 7v4'],
  fit: ['M2.5 6V2.5H6', 'M10 2.5h3.5V6', 'M13.5 10v3.5H10', 'M6 13.5H2.5V10', 'M5.5 5.5h5v5h-5z'],
  document: ['M4 2.5h5l3 3v8H4z', 'M9 2.5v3h3'],
  box: ['M2.5 4.5h11v7h-11z', 'M2.5 7h11'],
  wire: ['M2 11.5h3c2 0 2-7 4-7h5'],
  open: ['M3 8h10', 'M9 4l4 4-4 4'],
  plus: ['M8 3.5v9', 'M3.5 8h9'],
} satisfies Record<string, ReadonlyArray<string>>;

/** The glyph of every category, which a primitive with no glyph of its own takes: of the operations, each in the circle of an operation, the dot of a value of the field, the angle of the order, the wedge of the Boolean algebra and the fork of the conditional; a square of three boxes in one for a derived form; a square that holds its state, the arrow that maps a value to another, two squares joined, values that flow on, two wires that join into one for the product, and two wires that cross. */
const categories: Record<Palette.Category, ReadonlyArray<string>> = {
  field: ['M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9', 'M8 8h.01'],
  order: ['M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9', 'M9.5 6l-3 2 3 2'],
  booleanAlgebra: ['M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9', 'M6 10l2-4 2 4'],
  conditional: [
    'M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9',
    'M5.5 8h2',
    'M7.5 8l2.5-2',
    'M7.5 8l2.5 2',
  ],
  derived: ['M2.5 2.5h11v11h-11z', 'M4.5 6h3v4h-3z', 'M9.5 5h2v2h-2z', 'M9.5 9h2v2h-2z'],
  machines: ['M2.5 2.5h11v11h-11z', 'M8 7v2', 'M7 8h2'],
  transformations: ['M2.5 5v6', 'M2.5 8h10', 'M10 5.5l2.5 2.5-2.5 2.5'],
  compositions: ['M1.5 5h5v6h-5z', 'M9.5 5h5v6h-5z', 'M6.5 8h3'],
  runs: ['M2 8h.01', 'M5.5 8h.01', 'M9 8h4.5', 'M11.5 6l2 2-2 2'],
  product: ['M1.5 4.5h4l3 3.5', 'M1.5 11.5h4l3-3.5', 'M8.5 8h6'],
  signals: ['M1.5 4.5h3l7 7h3', 'M1.5 11.5h3l7-7h3'],
};

/**
 * The glyph of every primitive and of every box of the plumbing, by its name, each drawing what it does, so that no two primitives are told apart by their titles alone. This is the one place of the editor that names primitives, for their glyphs only.
 */
const primitives: Record<string, ReadonlyArray<string>> = {
  // A Mealy machine: a box whose state turns around within it.
  'MealyMachine.make': ['M2.5 3.5h11v9h-11z', 'M6 8a2 2 0 1 0 2-2', 'M8 4.5V6h1.5'],
  // Its behavior: one continuous line of outputs flowing on, a wave across the whole square.
  'MealyMachine.behavior': ['M1.5 8c2-4.5 4.5-4.5 6.5 0s4.5 4.5 6.5 0'],
  // Its steps: a short row of discrete steps, three separate blocks.
  'MealyMachine.steps': ['M1.5 5h3.5v6h-3.5z', 'M6.25 5h3.5v6h-3.5z', 'M11 5h3.5v6H11z'],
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
  // The addition: the plus in a circle, as the sum of two signals is drawn.
  'Operation.add': ['M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9', 'M8 6v4', 'M6 8h4'],
  // The subtraction: the minus in a circle, beside the plus of the addition.
  'Operation.subtract': ['M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9', 'M6 8h4'],
  // The multiplication: the cross in a circle, as a product of signals is drawn.
  'Operation.multiply': [
    'M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9',
    'M6.5 6.5l3 3',
    'M9.5 6.5l-3 3',
  ],
  // The division: the slash in a circle, as a quotient of signals is drawn.
  'Operation.divide': ['M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9', 'M9.75 6.25l-3.5 3.5'],
  // The minimum: the meet in a circle, as Mathlib writes the minimum of an order, `⊓`.
  'Operation.minimum': ['M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9', 'M6 10V6.25h4V10'],
  // The maximum: the join in a circle, as Mathlib writes the maximum of an order, `⊔`.
  'Operation.maximum': ['M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9', 'M6 6v3.75h4V6'],
  // Less than: the less-than sign in a circle, as the order of two signals is written, `<`.
  'Operation.lessThan': ['M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9', 'M9.5 6l-3 2 3 2'],
  // At most: the less-than sign over a bar in a circle, as Mathlib writes the order, `≤`.
  'Operation.atMost': [
    'M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9',
    'M9.5 5.5l-3 1.75 3 1.75',
    'M6.5 10.5h3',
  ],
  // Equal: the two bars of the equality in a circle, `=`.
  'Operation.equal': ['M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9', 'M6 7h4', 'M6 9h4'],
  // And: the wedge of the conjunction in a circle, as logic writes it, `∧`.
  'Operation.and': ['M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9', 'M6 10l2-4 2 4'],
  // Or: the vee of the disjunction in a circle, as logic writes it, `∨`.
  'Operation.or': ['M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9', 'M6 6l2 4 2-4'],
  // Not: the hook of the negation in a circle, as logic writes it, `¬`.
  'Operation.not': ['M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9', 'M6 7h4v2'],
  // Accumulator: the sigma of a sum in a square of a derived form, `Σ`.
  'Derived.accumulator': ['M2.5 2.5h11v11h-11z', 'M10.5 5h-5l3 3-3 3h5'],
  // Implies: the arrow of the material implication in a circle, as logic writes it, `→`.
  'Operation.implies': ['M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9', 'M5.5 8h5', 'M8.5 6l2 2-2 2'],
  // Exclusive or: the vee of the disjunction over a bar in a circle, as logic writes the exclusive or, `⊻`.
  'Operation.exclusiveOr': [
    'M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9',
    'M6 5.75l2 3.5 2-3.5',
    'M6 10.5h4',
  ],
  // Equivalent: the double arrow of the equivalence in a circle, as logic writes it, `↔`.
  'Operation.equivalent': [
    'M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9',
    'M5.5 8h5',
    'M7 6.5l-1.5 1.5 1.5 1.5',
    'M9 6.5l1.5 1.5-1.5 1.5',
  ],
  // Difference: the backslash of the difference in a circle, as Mathlib writes it, `\`.
  'Operation.difference': ['M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9', 'M6.25 5.5l3.5 5'],
  // If: a fork in a circle, one line splitting in two, as the condition chooses one of two values.
  'Operation.if': [
    'M8 3.5a4.5 4.5 0 1 0 0 9a4.5 4.5 0 1 0 0-9',
    'M5.5 8h2',
    'M7.5 8l2.5-2',
    'M7.5 8l2.5 2',
  ],
  // An input of a diagram: a source, a ring the signal leaves to the right.
  'Wiring.input': ['M4 6a2 2 0 1 0 0 4a2 2 0 1 0 0-4', 'M6 8h7.5', 'M11.5 6l2 2-2 2'],
  // A constant: a level line, one value held at every step, leaving to the right.
  'Wiring.constant': ['M2.5 5.5h4v5h-4z', 'M6.5 8h7', 'M11.5 6l2 2-2 2'],
  // An output of a diagram: a sink, the signal arriving at a filled ring.
  'Wiring.output': ['M1.5 8h7', 'M6.5 6l2 2-2 2', 'M12 6a2 2 0 1 0 0 4a2 2 0 1 0 0-4', 'M12 8h.01'],
  // A delay: a box that holds an hourglass, a value kept for a step.
  'Wiring.delay': ['M2.5 3.5h11v9h-11z', 'M6 5.5h4L6 10.5h4z'],
  // The pair of two signals: two wires that merge into one.
  'Wiring.pair': ['M1.5 4.5h4l3 3.5', 'M1.5 11.5h4l3-3.5', 'M8.5 8h6'],
  // The first component of a pair: one wire that forks, the upper branch kept, the lower cut short.
  'Wiring.first': ['M1.5 8h5', 'M6.5 8l3-3.5h5', 'M9.5 11.5h.01'],
  // The second component of a pair: one wire that forks, the lower branch kept, the upper cut short.
  'Wiring.second': ['M1.5 8h5', 'M6.5 8l3 3.5h5', 'M9.5 4.5h.01'],
};

/** The glyph of a primitive: its own, or, for a primitive with none, as from a later theory, that of its category, which the types of its ports give it. */
export const ofPrimitive = (primitive: Palette.Primitive): ReadonlyArray<string> =>
  primitives[primitive.name] ?? categories[Palette.categoryOf(primitive)];

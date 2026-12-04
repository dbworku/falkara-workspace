/** A rational number of a design file, by its numerator and its denominator as strings of decimal digits. */
interface Rational {
  readonly numerator: string;
  readonly denominator: string;
}

/** A box of a design file, as the editor writes it. */
interface Box {
  readonly id: string;
  readonly primitive: string;
  readonly name: string;
  readonly position: { readonly x: number; readonly y: number };
  readonly parameters: Record<string, never>;
  readonly values?: Record<string, unknown>;
}

/** A wire of a design file, from an output port of a box to an input port of another. */
interface Wire {
  readonly from: { readonly box: string; readonly port: string };
  readonly to: { readonly box: string; readonly port: string };
}

/** A design file of a diagram of signals, as the editor posts it to the checker. */
export interface Design {
  readonly boxes: ReadonlyArray<Box>;
  readonly wires: ReadonlyArray<Wire>;
}

/** A case of the benchmark: the name the checker reads the design under, what it measures, and the design. */
export interface Case {
  readonly name: string;
  readonly measures: string;
  readonly design: Design;
}

/** The rational number of a fraction. */
const rational = (numerator: number, denominator = 1): Rational => ({
  numerator: String(numerator),
  denominator: String(denominator),
});

/** A box at a column and a row of the grid of the editor. */
const box = (
  id: string,
  primitive: string,
  column: number,
  row: number,
  values?: Record<string, unknown>,
): Box => ({
  id,
  primitive,
  name: id,
  position: { x: 32 + column * 288, y: 32 + row * 192 },
  parameters: {},
  ...(values === undefined ? {} : { values }),
});

/** A wire from a port of a box to a port of another. */
const wire = (from: string, output: string, to: string, input: string): Wire => ({
  from: { box: from, port: output },
  to: { box: to, port: input },
});

/** The input box, whose stream opens with 1 and goes on with 2 forever. */
const input = box('input', 'Wiring.input', 0, 0, {
  inputs: { opening: [rational(1)], rest: rational(2) },
});

/** The input passed to the output: the cost of a request with the least the kernel can do. */
const pass: Design = {
  boxes: [input, box('output', 'Wiring.output', 1, 0)],
  wires: [wire('input', 'signal', 'output', 'signal')],
};

/** Accumulators in series, each the sum of its input and its own previous sum through a delay: a state that grows by one delay, and outputs that grow as binomial coefficients, per accumulator. */
const accumulators = (count: number): Design => {
  const stages = Array.from({ length: count }, (_, index) => index + 1);
  return {
    boxes: [
      input,
      ...stages.flatMap((stage) => [
        box(`sum-${stage}`, 'Operation.add', stage, 0),
        box(`previous-${stage}`, 'Wiring.delay', stage, 1, { initial: rational(0) }),
      ]),
      box('output', 'Wiring.output', count + 1, 0),
    ],
    wires: [
      ...stages.flatMap((stage) => [
        wire(
          stage === 1 ? 'input' : `sum-${stage - 1}`,
          stage === 1 ? 'signal' : 'output',
          `sum-${stage}`,
          'first',
        ),
        wire(`previous-${stage}`, 'output', `sum-${stage}`, 'second'),
        wire(`sum-${stage}`, 'output', `previous-${stage}`, 'input'),
      ]),
      wire(`sum-${count}`, 'output', 'output', 'signal'),
    ],
  };
};

/** Multiplications in series by one constant fraction without a state: numerators and denominators that grow as its powers, so the arithmetic of the kernel on large natural numbers. */
const scale = (count: number, factor: Rational): Design => {
  const stages = Array.from({ length: count }, (_, index) => index + 1);
  return {
    boxes: [
      input,
      box('factor', 'Wiring.constant', 0, 1, { value: factor }),
      ...stages.map((stage) => box(`scaled-${stage}`, 'Operation.multiply', stage, 0)),
      box('output', 'Wiring.output', count + 1, 0),
    ],
    wires: [
      ...stages.flatMap((stage) => [
        wire(
          stage === 1 ? 'input' : `scaled-${stage - 1}`,
          stage === 1 ? 'signal' : 'output',
          `scaled-${stage}`,
          'first',
        ),
        wire('factor', 'output', `scaled-${stage}`, 'second'),
      ]),
      wire(`scaled-${count}`, 'output', 'output', 'signal'),
    ],
  };
};

/** The generated cases of the benchmark, from the least the kernel can do to diagrams far larger than the samples of the editor. */
export const generated: ReadonlyArray<Case> = [
  { name: 'Pass', measures: 'the cost of a request alone', design: pass },
  { name: 'Accumulators4', measures: '4 accumulators, 4 delays', design: accumulators(4) },
  { name: 'Accumulators16', measures: '16 accumulators, 16 delays', design: accumulators(16) },
  { name: 'Scale8', measures: '8 multiplications by 7/3', design: scale(8, rational(7, 3)) },
  {
    name: 'Scale32',
    measures: '32 multiplications by 7/3, large numbers',
    design: scale(32, rational(7, 3)),
  },
];

/** The sample diagrams of the editor, read from `applications/editor/designs`, beside the generated cases. */
export const samples: ReadonlyArray<{ readonly name: string; readonly measures: string }> = [
  { name: 'Accumulator', measures: 'sample of the editor: 1 delay' },
  { name: 'Twice', measures: 'sample of the editor: 2 delays, 3 operations' },
  { name: 'Threshold', measures: 'sample of the editor: booleans and a choice' },
];

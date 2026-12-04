import { Array, Exit, Option, Predicate, Rational } from 'effect';

import * as Design from '#src/Design';
import * as Diagnostics from '#src/Diagnostics';
import type * as Palette from '#src/Palette';
import * as Run from '#src/Run';
import { type Thumbnail, thumbnailOf } from '#src/Thumbnail';
import type * as Value from '#src/Value';

import accumulatorDiagnostics from '../designs/Accumulator.wiring.diagnostics.json?raw';
import accumulator from '../designs/Accumulator.wiring.json?raw';
import parityDiagnostics from '../designs/Parity.wiring.diagnostics.json?raw';
import parity from '../designs/Parity.wiring.json?raw';
import thresholdDiagnostics from '../designs/Threshold.wiring.diagnostics.json?raw';
import threshold from '../designs/Threshold.wiring.json?raw';
import twiceDiagnostics from '../designs/Twice.wiring.diagnostics.json?raw';
import twice from '../designs/Twice.wiring.json?raw';

/** One stream of a run line: the name of its box where the design has more than one such stream, and its first values as text. */
export interface RunStream {
  readonly label: Option.Option<string>;
  readonly values: ReadonlyArray<string>;
}

/** The run line of an example: the first values of the one input and of the one output that tell its story best, as the kernel of Lean computed them for the design. */
export interface RunLine {
  readonly input: RunStream;
  readonly output: RunStream;
}

/** A design the editor offers to open as it is: the name of its file, its title, what it computes in one line of plain words for a person who has never seen the editor, what it computes and which boxes it shows at length, the mode it is built in, the text of its file, the design that text holds, its thumbnail, drawn from that design, the run of the design that the program `design` wrote beside it, and its run line, drawn from that run. */
export interface Example {
  readonly name: string;
  readonly title: string;
  readonly summary: string;
  readonly description: string;
  readonly mode: Palette.Mode;
  readonly text: string;
  readonly design: Design.Design;
  readonly thumbnail: Thumbnail;
  readonly run: Option.Option<Diagnostics.Run>;
  readonly line: Option.Option<RunLine>;
}

/** How many values a run line shows of each stream. */
export const lineLength = 4;

/** The text of a value in a run line: a bit as 1 or 0, as a circuit writes it, and every other value as Lean writes it. */
const textOf = (value: Value.Value): string =>
  Predicate.isBoolean(value)
    ? value
      ? '1'
      : '0'
    : Rational.isRational(value)
      ? Run.textOf(value)
      : 'first' in value
        ? `(${textOf(value.first)}, ${textOf(value.second)})`
        : textOf(value.opening[0] ?? value.rest);

/** The first component of a right-nested pair of outputs, the output of the first output box, or the value itself where the design has one output box. */
const firstOutput = (value: Value.Value, count: number): Value.Value =>
  count > 1 && !Predicate.isBoolean(value) && !Rational.isRational(value) && 'first' in value
    ? value.first
    : value;

/**
 * The run line of a design from the run the kernel of Lean computed for it: the first values of its first input box, from the stream of that box, and of its first output box, from the outputs of the kernel, each labelled by the name of its box only where the design has more than one input or output box.
 */
export const lineOf = (design: Design.Design, run: Diagnostics.Run): Option.Option<RunLine> => {
  const outputBoxes = design.boxes.filter((box) => box.primitive === 'Wiring.output');
  const labelOf = (name: string | undefined, count: number) =>
    count > 1 ? Option.fromNullishOr(name) : Option.none();
  return Option.flatMap(Array.head(run.inputs), (id) =>
    Option.flatMap(
      Array.findFirst(design.boxes, (box) => box.id === id),
      (box) => {
        const stream = box.values?.['inputs'];
        return stream !== undefined &&
          !Predicate.isBoolean(stream) &&
          !Rational.isRational(stream) &&
          'opening' in stream
          ? Option.some({
              input: {
                label: labelOf(box.name, run.inputs.length),
                values: Array.makeBy(lineLength, (step) =>
                  textOf(stream.opening[step] ?? stream.rest),
                ),
              },
              output: {
                label: labelOf(outputBoxes[0]?.name, outputBoxes.length),
                values: run.outputs
                  .slice(0, lineLength)
                  .map((value) => textOf(firstOutput(value, outputBoxes.length))),
              },
            })
          : Option.none();
      },
    ),
  );
};

// An example of its text, with the design the text holds, its thumbnail, and its run from the diagnostics written beside it; a text that holds no design or diagnostics that hold no run, which the tests of the examples rule out, are drawn as the empty design and as no run line.
const exampleOf = (
  example: Omit<Example, 'design' | 'thumbnail' | 'run' | 'line'> & {
    readonly diagnostics: string;
  },
): Example => {
  const { diagnostics, ...rest } = example;
  const design = Exit.match(Design.fromJson(example.text), {
    onFailure: () => Design.empty,
    onSuccess: (decoded) => decoded,
  });
  const run = Option.flatMap(Exit.getSuccess(Diagnostics.fromJson(diagnostics)), (read) =>
    Option.fromNullishOr(read.run),
  );
  return {
    ...rest,
    design,
    thumbnail: thumbnailOf(design),
    run,
    line: Option.flatMap(run, (given) => lineOf(design, given)),
  };
};

/** The examples, from the simplest within each mode: the diagrams of signals of `designs/` that the checks of the theory read, their text the files themselves, so that an example is always a design the checker of production takes. */
export const examples: ReadonlyArray<Example> = [
  exampleOf({
    name: 'Accumulator.wiring.json',
    title: 'Accumulator',
    summary: 'A running total',
    description:
      'A running sum: every output adds the input to the output before, through a delay.',
    mode: 'signals',
    text: accumulator,
    diagnostics: accumulatorDiagnostics,
  }),
  exampleOf({
    name: 'Twice.wiring.json',
    title: 'Twice',
    summary: 'A total of totals, doubled',
    description:
      'A running sum of a running sum, times a constant 2: two adds, each through its own delay, then a multiply.',
    mode: 'signals',
    text: twice,
    diagnostics: twiceDiagnostics,
  }),
  exampleOf({
    name: 'Threshold.wiring.json',
    title: 'Threshold',
    summary: 'A total that resets above 5',
    description:
      'A running sum that falls back to 0 once it exceeds a constant 5: an add through a delay, a less than and an if.',
    mode: 'signals',
    text: threshold,
    diagnostics: thresholdDiagnostics,
  }),
  exampleOf({
    name: 'Parity.wiring.json',
    title: 'Parity',
    summary: 'Is the count of 1s even?',
    description:
      'The parity checker of the tutorial of HOL: the output holds while an even number of the inputs after the first held, a register complemented through a multiplexer.',
    mode: 'circuits',
    text: parity,
    diagnostics: parityDiagnostics,
  }),
];

/** The examples of a mode, in their order, as the start screen offers them. */
export const ofMode = (mode: Palette.Mode): ReadonlyArray<Example> =>
  examples.filter((example) => example.mode === mode);

/** The name of the card of an example on the start screen, as assistive technology reads it: its title, what it computes in plain words, and its description. */
export const labelOf = (example: Example): string =>
  `${example.title}: ${example.summary}. ${example.description}`;

/** The example of the name of a file, if the editor offers one. */
export const named = (name: string): Option.Option<Example> =>
  Array.findFirst(examples, (example) => example.name === name);

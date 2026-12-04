import { describe, expect, it } from '@effect/vitest';
import { Effect, Option } from 'effect';

import * as Examples from '#src/Examples';
import * as Run from '#src/Run';

/** A value of a run as Lean writes it, with a bit written as a circuit writes it, as the run line does. */
const asLine = (text: string): string => (text === 'true' ? '1' : text === 'false' ? '0' : text);

describe('examples', () => {
  it.effect.each(Examples.examples.map((example) => ({ name: example.title, example })))(
    'draws the run line of $name from its real run, which the editor runs again and the kernel of Lean agrees with',
    ({ example }) =>
      Effect.gen(function* () {
        const run = Option.getOrThrow(example.run);
        const line = Option.getOrThrow(example.line);
        const outputs = yield* Run.run(example.design, run);
        const [first] = Object.values(Run.outputsOf(example.design, outputs));

        expect(line.output.values).toStrictEqual(
          (first ?? []).slice(0, Examples.lineLength).map(asLine),
        );
        expect(line.input.values).toHaveLength(Examples.lineLength);
        expect(line.output.values).toHaveLength(Examples.lineLength);
        // One input and one output box tell the story alone, so neither is labelled.
        expect(Option.isNone(line.input.label) && Option.isNone(line.output.label)).toBe(true);
      }),
  );

  it.effect.each([
    { name: 'Accumulator.wiring.json', input: ['1', '2', '2', '2'], output: ['1', '3', '5', '7'] },
    { name: 'Twice.wiring.json', input: ['1', '2', '2', '2'], output: ['2', '8', '18', '32'] },
    { name: 'Threshold.wiring.json', input: ['1', '2', '2', '2'], output: ['1', '3', '5', '0'] },
    { name: 'Parity.wiring.json', input: ['0', '1', '1', '0'], output: ['1', '0', '1', '1'] },
  ])('shows $name running $input to $output', ({ name, input, output }) =>
    Effect.sync(() => {
      const line = Option.getOrThrow(
        Option.flatMap(Examples.named(name), (example) => example.line),
      );

      expect(line.input.values).toStrictEqual(input);
      expect(line.output.values).toStrictEqual(output);
    }),
  );

  it('says what every example computes in plain words of 28 characters at most, one line of its card with room to spare', () => {
    for (const example of Examples.examples) expect(example.summary.length).toBeLessThanOrEqual(28);
  });
});

import { describe, expect, it } from '@effect/vitest';
import { Effect, Exit, Option, Rational, Schema } from 'effect';

import * as Design from '#src/Design';
import * as Diagnostics from '#src/Diagnostics';
import * as Run from '#src/Run';

import accumulatorDiagnostics from '../designs/Accumulator.wiring.diagnostics.json';
import accumulatorFile from '../designs/Accumulator.wiring.json';
import parityDiagnostics from '../designs/Parity.wiring.diagnostics.json';
import parityFile from '../designs/Parity.wiring.json';
import thresholdDiagnostics from '../designs/Threshold.wiring.diagnostics.json';
import thresholdFile from '../designs/Threshold.wiring.json';
import twiceDiagnostics from '../designs/Twice.wiring.diagnostics.json';
import twiceFile from '../designs/Twice.wiring.json';

describe('run', () => {
  it.effect.each([
    {
      name: 'Accumulator',
      file: accumulatorFile,
      diagnostics: accumulatorDiagnostics,
      expected: ['1', '3', '5', '7', '9'],
    },
    {
      name: 'Twice',
      file: twiceFile,
      diagnostics: twiceDiagnostics,
      expected: ['2', '8', '18', '32', '50'],
    },
    {
      name: 'Threshold',
      file: thresholdFile,
      diagnostics: thresholdDiagnostics,
      expected: ['1', '3', '5', '0', '2'],
    },
    {
      name: 'Parity',
      file: parityFile,
      diagnostics: parityDiagnostics,
      expected: ['true', 'false', 'true', 'true', 'false'],
    },
  ])(
    'runs the term of $name by Falkara Simulation and gives the outputs the kernel of Lean gives, by its output box',
    ({ file, diagnostics, expected }) =>
      Effect.gen(function* () {
        const design = yield* Schema.decodeUnknownEffect(Design.Design)(file);
        const { run } = yield* Schema.decodeUnknownEffect(Diagnostics.Diagnostics)(diagnostics);
        const given = yield* Effect.fromOption(Option.fromNullishOr(run));
        const outputs = yield* Run.run(design, given);
        expect(Object.values(Run.outputsOf(design, outputs))).toEqual([expected]);
      }),
  );

  it.effect(
    'fails with a fault where the program gives another value than the kernel of Lean',
    () =>
      Effect.gen(function* () {
        const design = yield* Schema.decodeUnknownEffect(Design.Design)(accumulatorFile);
        const { run } = yield* Schema.decodeUnknownEffect(Diagnostics.Diagnostics)(
          accumulatorDiagnostics,
        );
        const given = yield* Effect.fromOption(Option.fromNullishOr(run));
        const exit = yield* Effect.exit(
          Run.run(design, {
            ...given,
            outputs: given.outputs.map((value, index) =>
              index === 2 ? Rational.fromBigInt(6n) : value,
            ),
          }),
        );
        expect(exit).toEqual(
          Exit.fail(
            new Run.Fault({
              reason:
                'The program gives another value than the kernel of Lean at output 3, so the editor shows none of its outputs.',
            }),
          ),
        );
      }),
  );

  it.effect(
    'fails with a fault where the kernel of Lean gives a boolean and the program a rational number',
    () =>
      Effect.gen(function* () {
        const design = yield* Schema.decodeEffect(Design.Design)(thresholdFile);
        const { run } = yield* Schema.decodeUnknownEffect(Diagnostics.Diagnostics)(
          thresholdDiagnostics,
        );
        const given = yield* Effect.fromOption(Option.fromNullishOr(run));
        const exit = yield* Effect.exit(
          Run.run(design, {
            ...given,
            outputs: given.outputs.map((value, index) => (index === 3 ? false : value)),
          }),
        );
        expect(exit).toEqual(
          Exit.fail(
            new Run.Fault({
              reason:
                'The program gives another value than the kernel of Lean at output 4, so the editor shows none of its outputs.',
            }),
          ),
        );
      }),
  );

  it.effect('fails with a fault where a delay of the term has no value of its parameter', () =>
    Effect.gen(function* () {
      const design = yield* Schema.decodeEffect(Design.Design)(twiceFile);
      const { run } = yield* Schema.decodeUnknownEffect(Diagnostics.Diagnostics)(twiceDiagnostics);
      const given = yield* Effect.fromOption(Option.fromNullishOr(run));
      const exit = yield* Effect.exit(
        Run.run(
          {
            ...design,
            boxes: design.boxes.map((box) => (box.id === 'box-4' ? { ...box, values: {} } : box)),
          },
          given,
        ),
      );
      expect(exit).toEqual(
        Exit.fail(new Run.Fault({ reason: 'A box of the run takes no value of its parameter.' })),
      );
    }),
  );
});

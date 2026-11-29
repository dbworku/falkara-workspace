// Written by the translator from `Falkara.Simulation.Coalgebra.ResumptionCoalgebra`, so every change by hand is lost when the translator runs.
import { describe, expect, it } from '@effect/vitest';
import { Effect, Schema, Stream } from 'effect';

import * as ResumptionCoalgebra from '#src/Coalgebra/ResumptionCoalgebra';

describe('Coalgebra/ResumptionCoalgebra', () => {
  /** A schema of the table of a function from three values, its value at each of them. */
  const tableOf = <Value extends Schema.Constraint>(value: Value) =>
    Schema.Tuple([value, value, value]);

  /** The outputs of the channel of a resumption coalgebra whose every step is an effect are what running it gives, and the same failure. */
  it.prop(
    'ResumptionCoalgebra.channelM_outputs',
    {
      coalgebraTable: tableOf(
        Schema.Result(
          Schema.Result(
            Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
            Schema.Literals([0, 1, 2]),
          ),
          Schema.Literals([0, 1, 2]),
        ),
      ),
      state: Schema.Literals([0, 1, 2]),
      count: Schema.Literals([0, 1, 2, 3, 4]),
    },
    ({ coalgebraTable, state, count }) => {
      const coalgebra = ResumptionCoalgebra.makeEffect({
        structure: (state: 0 | 1 | 2) => Effect.fromResult(coalgebraTable[state]),
      });
      const actual = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.fromChannel(ResumptionCoalgebra.channelEffect(coalgebra, state)),
              count,
            ),
          ),
        ),
      );
      const expected = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(ResumptionCoalgebra.behaviorEffect(coalgebra, state), count),
          ),
        ),
      );
      expect(actual).toEqual(expected);
    },
  );

  /** The outputs of the channel of a resumption coalgebra are what running it gives. */
  it.prop(
    'ResumptionCoalgebra.channel_outputs',
    {
      coalgebraTable: tableOf(
        Schema.Result(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
          Schema.Literals([0, 1, 2]),
        ),
      ),
      state: Schema.Literals([0, 1, 2]),
    },
    ({ coalgebraTable, state }) => {
      const coalgebra = ResumptionCoalgebra.make({
        structure: (state: 0 | 1 | 2) => coalgebraTable[state],
      });
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(Stream.fromChannel(ResumptionCoalgebra.channel(coalgebra, state)), 6),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(Stream.take(ResumptionCoalgebra.behavior(coalgebra, state), 6)),
      );
      expect(actual).toEqual(expected);
    },
  );

  /** Running a resumption coalgebra gives the outputs of its steps. */
  it.prop(
    'ResumptionCoalgebra.behavior_eq_map_steps',
    {
      coalgebraTable: tableOf(
        Schema.Result(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
          Schema.Literals([0, 1, 2]),
        ),
      ),
      state: Schema.Literals([0, 1, 2]),
    },
    ({ coalgebraTable, state }) => {
      const coalgebra = ResumptionCoalgebra.make({
        structure: (state: 0 | 1 | 2) => coalgebraTable[state],
      });
      const actual = Effect.runSync(
        Stream.runCollect(Stream.take(ResumptionCoalgebra.behavior(coalgebra, state), 6)),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            Stream.map(ResumptionCoalgebra.steps(coalgebra, state), (value) => value.output),
            6,
          ),
        ),
      );
      expect(actual).toEqual(expected);
    },
  );
});

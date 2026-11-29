// Written by the translator from `Falkara.Simulation.Coalgebra.SequenceCoalgebra`, so every change by hand is lost when the translator runs.
import { describe, expect, it } from '@effect/vitest';
import { Effect, Function, Option, Schema, Stream } from 'effect';

import * as SequenceCoalgebra from '#src/Coalgebra/SequenceCoalgebra';

describe('Coalgebra/SequenceCoalgebra', () => {
  /** A schema of the table of a function from three values, its value at each of them. */
  const tableOf = <Value extends Schema.Constraint>(value: Value) =>
    Schema.Tuple([value, value, value]);

  /** Running a sequence coalgebra whose every step is an effect gives the outputs of its steps, and the same failure. */
  it.prop(
    'SequenceCoalgebra.behaviorM_eq_map_stepsM',
    {
      coalgebraTable: tableOf(
        Schema.Result(
          Schema.Option(
            Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
          ),
          Schema.Literals([0, 1, 2]),
        ),
      ),
      state: Schema.Literals([0, 1, 2]),
      count: Schema.Literals([0, 1, 2, 3, 4]),
    },
    ({ coalgebraTable, state, count }) => {
      const coalgebra = SequenceCoalgebra.makeEffect({
        structure: (state: 0 | 1 | 2) => Effect.fromResult(coalgebraTable[state]),
      });
      const actual = Effect.runSync(
        Effect.result(
          Stream.runCollect(Stream.take(SequenceCoalgebra.behaviorEffect(coalgebra, state), count)),
        ),
      );
      const expected = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.map(SequenceCoalgebra.stepsEffect(coalgebra, state), (step) => step.output),
              count,
            ),
          ),
        ),
      );
      expect(actual).toEqual(expected);
    },
  );

  /** Running a sequence coalgebra whose every step is an effect with mapped outputs gives the outputs of running it, mapped, and the same failure. */
  it.prop(
    'SequenceCoalgebra.behaviorM_mapOutput',
    {
      coalgebraTable: tableOf(
        Schema.Result(
          Schema.Option(
            Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
          ),
          Schema.Literals([0, 1, 2]),
        ),
      ),
      f: tableOf(Schema.Literals([0, 1, 2])),
      state: Schema.Literals([0, 1, 2]),
      count: Schema.Literals([0, 1, 2, 3, 4]),
    },
    ({ coalgebraTable, f, state, count }) => {
      const coalgebra = SequenceCoalgebra.makeEffect({
        structure: (state: 0 | 1 | 2) => Effect.fromResult(coalgebraTable[state]),
      });
      const actual = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              SequenceCoalgebra.behaviorEffect(
                SequenceCoalgebra.mapOutputEffect(coalgebra, (output: 0 | 1 | 2) => f[output]),
                state,
              ),
              count,
            ),
          ),
        ),
      );
      const expected = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.map(
                SequenceCoalgebra.behaviorEffect(coalgebra, state),
                (output: 0 | 1 | 2) => f[output],
              ),
              count,
            ),
          ),
        ),
      );
      expect(actual).toEqual(expected);
    },
  );

  /** Running a sequence coalgebra gives nothing where its structure gives nothing, and otherwise the output of its structure and then what running it from the next state gives. */
  it.prop(
    'SequenceCoalgebra.behavior_eq',
    {
      coalgebraTable: tableOf(
        Schema.Option(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      state: Schema.Literals([0, 1, 2]),
    },
    ({ coalgebraTable, state }) => {
      const coalgebra = SequenceCoalgebra.make({
        structure: (state: 0 | 1 | 2) => coalgebraTable[state],
      });
      const step = coalgebra.structure(state);
      const actual = Effect.runSync(
        Stream.runCollect(Stream.take(SequenceCoalgebra.behavior(coalgebra, state), 6)),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            Option.getOrElse(
              Option.map(step, (step) =>
                Stream.prepend(SequenceCoalgebra.behavior(coalgebra, step.next), [step.output]),
              ),
              Function.constant(Stream.empty),
            ),
            6,
          ),
        ),
      );
      expect(actual).toEqual(expected);
    },
  );

  /** Running the steps of a sequence coalgebra gives nothing where its structure gives nothing, and otherwise the step of its structure and then what running them from the next state gives. */
  it.prop(
    'SequenceCoalgebra.steps_eq',
    {
      coalgebraTable: tableOf(
        Schema.Option(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      state: Schema.Literals([0, 1, 2]),
    },
    ({ coalgebraTable, state }) => {
      const coalgebra = SequenceCoalgebra.make({
        structure: (state: 0 | 1 | 2) => coalgebraTable[state],
      });
      const step = coalgebra.structure(state);
      const actual = Effect.runSync(
        Stream.runCollect(Stream.take(SequenceCoalgebra.steps(coalgebra, state), 6)),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            Option.getOrElse(
              Option.map(step, (step) =>
                Stream.prepend(SequenceCoalgebra.steps(coalgebra, step.next), [step]),
              ),
              Function.constant(Stream.empty),
            ),
            6,
          ),
        ),
      );
      expect(actual).toEqual(expected);
    },
  );

  /** Running a sequence coalgebra gives the outputs of its steps. */
  it.prop(
    'SequenceCoalgebra.behavior_eq_map_steps',
    {
      coalgebraTable: tableOf(
        Schema.Option(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      state: Schema.Literals([0, 1, 2]),
    },
    ({ coalgebraTable, state }) => {
      const coalgebra = SequenceCoalgebra.make({
        structure: (state: 0 | 1 | 2) => coalgebraTable[state],
      });
      const actual = Effect.runSync(
        Stream.runCollect(Stream.take(SequenceCoalgebra.behavior(coalgebra, state), 6)),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            Stream.map(SequenceCoalgebra.steps(coalgebra, state), (value) => value.output),
            6,
          ),
        ),
      );
      expect(actual).toEqual(expected);
    },
  );

  /** Running a sequence coalgebra with mapped outputs gives the outputs of running it, mapped. */
  it.prop(
    'SequenceCoalgebra.behavior_mapOutput',
    {
      coalgebraTable: tableOf(
        Schema.Option(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      f: tableOf(Schema.Literals([0, 1, 2])),
      state: Schema.Literals([0, 1, 2]),
    },
    ({ coalgebraTable, f, state }) => {
      const coalgebra = SequenceCoalgebra.make({
        structure: (state: 0 | 1 | 2) => coalgebraTable[state],
      });
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            SequenceCoalgebra.behavior(
              SequenceCoalgebra.mapOutput(coalgebra, (output: 0 | 1 | 2) => f[output]),
              state,
            ),
            6,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            Stream.map(
              SequenceCoalgebra.behavior(coalgebra, state),
              (output: 0 | 1 | 2) => f[output],
            ),
            6,
          ),
        ),
      );
      expect(actual).toEqual(expected);
    },
  );
});

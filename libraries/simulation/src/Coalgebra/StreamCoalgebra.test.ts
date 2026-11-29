// Written by the translator from `Falkara.Simulation.Coalgebra.StreamCoalgebra`, so every change by hand is lost when the translator runs.
import { describe, expect, it } from '@effect/vitest';
import { Effect, Result, Schema, Stream } from 'effect';

import * as MealyMachine from '#src/Coalgebra/MealyMachine';
import * as StreamCoalgebra from '#src/Coalgebra/StreamCoalgebra';

describe('Coalgebra/StreamCoalgebra', () => {
  /** A schema of the table of a function from three values, its value at each of them. */
  const tableOf = <Value extends Schema.Constraint>(value: Value) =>
    Schema.Tuple([value, value, value]);

  /** Running a stream coalgebra whose every step is an effect gives the outputs of its steps, and the same failure. */
  it.prop(
    'StreamCoalgebra.behaviorM_eq_map_stepsM',
    {
      coalgebraTable: tableOf(
        Schema.Result(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
          Schema.Literals([0, 1, 2]),
        ),
      ),
      state: Schema.Literals([0, 1, 2]),
      count: Schema.Literals([0, 1, 2, 3, 4]),
    },
    ({ coalgebraTable, state, count }) => {
      const coalgebra = StreamCoalgebra.makeEffect({
        structure: (state: 0 | 1 | 2) =>
          Result.match(coalgebraTable[state], {
            onFailure: Effect.fail,
            onSuccess: Effect.succeed,
          }),
      });
      const actual = Effect.runSync(
        Effect.result(
          Stream.runCollect(Stream.take(StreamCoalgebra.behaviorEffect(coalgebra, state), count)),
        ),
      );
      const expected = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.map(StreamCoalgebra.stepsEffect(coalgebra, state), (step) => step.output),
              count,
            ),
          ),
        ),
      );
      expect(actual).toEqual(expected);
    },
  );

  /** Running a stream coalgebra whose every step is an effect with mapped outputs gives the outputs of running it, mapped, and the same failure. */
  it.prop(
    'StreamCoalgebra.behaviorM_mapOutput',
    {
      coalgebraTable: tableOf(
        Schema.Result(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
          Schema.Literals([0, 1, 2]),
        ),
      ),
      f: tableOf(Schema.Literals([0, 1, 2])),
      state: Schema.Literals([0, 1, 2]),
      count: Schema.Literals([0, 1, 2, 3, 4]),
    },
    ({ coalgebraTable, f, state, count }) => {
      const coalgebra = StreamCoalgebra.makeEffect({
        structure: (state: 0 | 1 | 2) =>
          Result.match(coalgebraTable[state], {
            onFailure: Effect.fail,
            onSuccess: Effect.succeed,
          }),
      });
      const actual = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              StreamCoalgebra.behaviorEffect(
                StreamCoalgebra.mapOutputEffect(coalgebra, (output: 0 | 1 | 2) => f[output]),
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
                StreamCoalgebra.behaviorEffect(coalgebra, state),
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

  /** Running the Mealy machine of a stream coalgebra whose every step is an effect upon any inputs gives what running the coalgebra gives, and the same failure. */
  it.prop(
    'StreamCoalgebra.behaviorM_toMealyMachine',
    {
      coalgebraTable: tableOf(
        Schema.Result(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
          Schema.Literals([0, 1, 2]),
        ),
      ),
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Void),
      count: Schema.Literals([0, 1, 2, 3, 4]),
    },
    ({ coalgebraTable, state, inputs, count }) => {
      const coalgebra = StreamCoalgebra.makeEffect({
        structure: (state: 0 | 1 | 2) =>
          Result.match(coalgebraTable[state], {
            onFailure: Effect.fail,
            onSuccess: Effect.succeed,
          }),
      });
      const actual = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.take(
                MealyMachine.behaviorEffect(
                  StreamCoalgebra.toMealyMachine(coalgebra),
                  state,
                  Stream.fromIterable(inputs),
                ),
                count,
              ),
              inputs.length,
            ),
          ),
        ),
      );
      const expected = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.take(StreamCoalgebra.behaviorEffect(coalgebra, state), count),
              inputs.length,
            ),
          ),
        ),
      );
      expect(actual).toEqual(expected);
    },
  );

  /** Running a stream coalgebra from a state gives first the output of the state and then what running it from the next state gives. */
  it.prop(
    'StreamCoalgebra.behavior_eq',
    {
      coalgebraTable: tableOf(
        Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
      ),
      state: Schema.Literals([0, 1, 2]),
    },
    ({ coalgebraTable, state }) => {
      const coalgebra = StreamCoalgebra.make({
        structure: (state: 0 | 1 | 2) => coalgebraTable[state],
      });
      const actual = Effect.runSync(
        Stream.runCollect(Stream.take(StreamCoalgebra.behavior(coalgebra, state), 6)),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            Stream.prepend(StreamCoalgebra.behavior(coalgebra, coalgebra.structure(state).next), [
              coalgebra.structure(state).output,
            ]),
            6,
          ),
        ),
      );
      expect(actual).toHaveLength(6);
      expect(actual).toEqual(expected);
    },
  );

  /** Running the steps of a stream coalgebra from a state gives first the step from the state and then what running them from the next state gives. */
  it.prop(
    'StreamCoalgebra.steps_eq',
    {
      coalgebraTable: tableOf(
        Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
      ),
      state: Schema.Literals([0, 1, 2]),
    },
    ({ coalgebraTable, state }) => {
      const coalgebra = StreamCoalgebra.make({
        structure: (state: 0 | 1 | 2) => coalgebraTable[state],
      });
      const actual = Effect.runSync(
        Stream.runCollect(Stream.take(StreamCoalgebra.steps(coalgebra, state), 6)),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            Stream.prepend(StreamCoalgebra.steps(coalgebra, coalgebra.structure(state).next), [
              coalgebra.structure(state),
            ]),
            6,
          ),
        ),
      );
      expect(actual).toHaveLength(6);
      expect(actual).toEqual(expected);
    },
  );

  /** Running a stream coalgebra gives the outputs of its steps. */
  it.prop(
    'StreamCoalgebra.behavior_eq_map_steps',
    {
      coalgebraTable: tableOf(
        Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
      ),
      state: Schema.Literals([0, 1, 2]),
    },
    ({ coalgebraTable, state }) => {
      const coalgebra = StreamCoalgebra.make({
        structure: (state: 0 | 1 | 2) => coalgebraTable[state],
      });
      const actual = Effect.runSync(
        Stream.runCollect(Stream.take(StreamCoalgebra.behavior(coalgebra, state), 6)),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            Stream.map(StreamCoalgebra.steps(coalgebra, state), (value) => value.output),
            6,
          ),
        ),
      );
      expect(actual).toHaveLength(6);
      expect(actual).toEqual(expected);
    },
  );

  /** Running a stream coalgebra with mapped outputs gives the outputs of running it, mapped. */
  it.prop(
    'StreamCoalgebra.behavior_mapOutput',
    {
      coalgebraTable: tableOf(
        Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
      ),
      f: tableOf(Schema.Literals([0, 1, 2])),
      state: Schema.Literals([0, 1, 2]),
    },
    ({ coalgebraTable, f, state }) => {
      const coalgebra = StreamCoalgebra.make({
        structure: (state: 0 | 1 | 2) => coalgebraTable[state],
      });
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            StreamCoalgebra.behavior(
              StreamCoalgebra.mapOutput(coalgebra, (output: 0 | 1 | 2) => f[output]),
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
              StreamCoalgebra.behavior(coalgebra, state),
              (output: 0 | 1 | 2) => f[output],
            ),
            6,
          ),
        ),
      );
      expect(actual).toHaveLength(6);
      expect(actual).toEqual(expected);
    },
  );

  /** Running the Mealy machine of a stream coalgebra upon any inputs gives what running the coalgebra gives. */
  it.prop(
    'StreamCoalgebra.behavior_toMealyMachine',
    {
      coalgebraTable: tableOf(
        Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
      ),
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Void),
    },
    ({ coalgebraTable, state, inputs }) => {
      const coalgebra = StreamCoalgebra.make({
        structure: (state: 0 | 1 | 2) => coalgebraTable[state],
      });
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(
              StreamCoalgebra.toMealyMachine(coalgebra),
              state,
              Stream.fromIterable(inputs),
            ),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(Stream.take(StreamCoalgebra.behavior(coalgebra, state), inputs.length)),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );
});

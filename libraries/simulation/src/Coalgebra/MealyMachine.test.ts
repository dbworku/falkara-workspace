// Written by the translator from `Falkara.Simulation.Coalgebra.MealyMachine`, so every change by hand is lost when the translator runs.
import { describe, expect, it } from '@effect/vitest';
import { Effect, Function, Option, Rational, Result, Schema, Stream } from 'effect';

import * as MealyMachine from '#src/Coalgebra/MealyMachine';

describe('Coalgebra/MealyMachine', () => {
  /** A schema of the table of a function from three values, its value at each of them. */
  const tableOf = <Value extends Schema.Constraint>(value: Value) =>
    Schema.Tuple([value, value, value]);

  /** Running a Mealy machine whose every step is an effect gives the outputs of its steps, and the same failure. */
  it.prop(
    'MealyMachine.behaviorM_eq_map_stepsM',
    {
      machineTable: tableOf(
        tableOf(
          Schema.Result(
            Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
            Schema.Literals([0, 1, 2]),
          ),
        ),
      ),
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
      count: Schema.Literals([0, 1, 2, 3, 4]),
    },
    ({ machineTable, state, inputs, count }) => {
      const machine = MealyMachine.makeEffect({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) =>
          Effect.fromResult(machineTable[state][input]),
      });
      const actual = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.take(
                MealyMachine.behaviorEffect(machine, state, Stream.fromIterable(inputs)),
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
              Stream.take(
                Stream.map(
                  MealyMachine.stepsEffect(machine, state, Stream.fromIterable(inputs)),
                  (step) => step.output,
                ),
                count,
              ),
              inputs.length,
            ),
          ),
        ),
      );
      expect(actual).toEqual(expected);
    },
  );

  /** Running a Mealy machine whose every step is an effect with mapped outputs gives the outputs of running it, mapped, and the same failure. */
  it.prop(
    'MealyMachine.behaviorM_mapOutput',
    {
      machineTable: tableOf(
        tableOf(
          Schema.Result(
            Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
            Schema.Literals([0, 1, 2]),
          ),
        ),
      ),
      f: tableOf(Schema.Literals([0, 1, 2])),
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
      count: Schema.Literals([0, 1, 2, 3, 4]),
    },
    ({ machineTable, f, state, inputs, count }) => {
      const machine = MealyMachine.makeEffect({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) =>
          Effect.fromResult(machineTable[state][input]),
      });
      const actual = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.take(
                MealyMachine.behaviorEffect(
                  MealyMachine.mapOutputEffect(machine, (output: 0 | 1 | 2) => f[output]),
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
              Stream.take(
                Stream.map(
                  MealyMachine.behaviorEffect(machine, state, Stream.fromIterable(inputs)),
                  (output: 0 | 1 | 2) => f[output],
                ),
                count,
              ),
              inputs.length,
            ),
          ),
        ),
      );
      expect(actual).toEqual(expected);
    },
  );

  /** Running a Mealy machine whose every step is an effect with mapped inputs gives what running it upon the mapped inputs gives, and the same failure. */
  it.prop(
    'MealyMachine.behaviorM_mapInput',
    {
      machineTable: tableOf(
        tableOf(
          Schema.Result(
            Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
            Schema.Literals([0, 1, 2]),
          ),
        ),
      ),
      f: tableOf(Schema.Literals([0, 1, 2])),
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
      count: Schema.Literals([0, 1, 2, 3, 4]),
    },
    ({ machineTable, f, state, inputs, count }) => {
      const machine = MealyMachine.makeEffect({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) =>
          Effect.fromResult(machineTable[state][input]),
      });
      const actual = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.take(
                MealyMachine.behaviorEffect(
                  MealyMachine.mapInput(machine, (input: 0 | 1 | 2) => f[input]),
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
              Stream.take(
                MealyMachine.behaviorEffect(
                  machine,
                  state,
                  Stream.map(Stream.fromIterable(inputs), (input: 0 | 1 | 2) => f[input]),
                ),
                count,
              ),
              inputs.length,
            ),
          ),
        ),
      );
      expect(actual).toEqual(expected);
    },
  );

  /** Running the machine of a function in series with a Mealy machine whose every step is an effect gives what running the machine with inputs mapped by the function gives, and the same failure. */
  it.prop(
    'MealyMachine.behaviorM_ofFunction_series',
    {
      machineTable: tableOf(
        tableOf(
          Schema.Result(
            Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
            Schema.Literals([0, 1, 2]),
          ),
        ),
      ),
      f: tableOf(Schema.Literals([0, 1, 2])),
      functionState: Schema.Void,
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
      count: Schema.Literals([0, 1, 2, 3, 4]),
    },
    ({ machineTable, f, functionState, state, inputs, count }) => {
      const machine = MealyMachine.makeEffect({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) =>
          Effect.fromResult(machineTable[state][input]),
      });
      const actual = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.take(
                MealyMachine.behaviorEffect(
                  MealyMachine.seriesEffect(
                    MealyMachine.ofFunctionEffect((input: 0 | 1 | 2) => f[input]),
                    machine,
                  ),
                  [functionState, state] as const,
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
              Stream.take(
                MealyMachine.behaviorEffect(
                  MealyMachine.mapInput(machine, (input: 0 | 1 | 2) => f[input]),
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
      expect(actual).toEqual(expected);
    },
  );

  /** Running a Mealy machine whose every step is an effect in series with the machine of a function gives what running the machine with outputs mapped by the function gives, and the same failure. */
  it.prop(
    'MealyMachine.behaviorM_series_ofFunction',
    {
      machineTable: tableOf(
        tableOf(
          Schema.Result(
            Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
            Schema.Literals([0, 1, 2]),
          ),
        ),
      ),
      f: tableOf(Schema.Literals([0, 1, 2])),
      state: Schema.Literals([0, 1, 2]),
      functionState: Schema.Void,
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
      count: Schema.Literals([0, 1, 2, 3, 4]),
    },
    ({ machineTable, f, state, functionState, inputs, count }) => {
      const machine = MealyMachine.makeEffect({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) =>
          Effect.fromResult(machineTable[state][input]),
      });
      const actual = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.take(
                MealyMachine.behaviorEffect(
                  MealyMachine.seriesEffect(
                    machine,
                    MealyMachine.ofFunctionEffect((output: 0 | 1 | 2) => f[output]),
                  ),
                  [state, functionState] as const,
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
              Stream.take(
                MealyMachine.behaviorEffect(
                  MealyMachine.mapOutputEffect(machine, (output: 0 | 1 | 2) => f[output]),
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
      expect(actual).toEqual(expected);
    },
  );

  /** Running the identity machine in series with a Mealy machine whose every step is an effect gives what running the machine gives, and the same failure. */
  it.prop(
    'MealyMachine.behaviorM_identity_series',
    {
      machineTable: tableOf(
        tableOf(
          Schema.Result(
            Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
            Schema.Literals([0, 1, 2]),
          ),
        ),
      ),
      identityState: Schema.Void,
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
      count: Schema.Literals([0, 1, 2, 3, 4]),
    },
    ({ machineTable, identityState, state, inputs, count }) => {
      const machine = MealyMachine.makeEffect({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) =>
          Effect.fromResult(machineTable[state][input]),
      });
      const actual = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.take(
                MealyMachine.behaviorEffect(
                  MealyMachine.seriesEffect(MealyMachine.identityEffect(), machine),
                  [identityState, state] as const,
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
              Stream.take(
                MealyMachine.behaviorEffect(machine, state, Stream.fromIterable(inputs)),
                count,
              ),
              inputs.length,
            ),
          ),
        ),
      );
      expect(actual).toEqual(expected);
    },
  );

  /** Running a Mealy machine whose every step is an effect in series with the identity machine gives what running the machine gives, and the same failure. */
  it.prop(
    'MealyMachine.behaviorM_series_identity',
    {
      machineTable: tableOf(
        tableOf(
          Schema.Result(
            Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
            Schema.Literals([0, 1, 2]),
          ),
        ),
      ),
      state: Schema.Literals([0, 1, 2]),
      identityState: Schema.Void,
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
      count: Schema.Literals([0, 1, 2, 3, 4]),
    },
    ({ machineTable, state, identityState, inputs, count }) => {
      const machine = MealyMachine.makeEffect({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) =>
          Effect.fromResult(machineTable[state][input]),
      });
      const actual = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.take(
                MealyMachine.behaviorEffect(
                  MealyMachine.seriesEffect(machine, MealyMachine.identityEffect()),
                  [state, identityState] as const,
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
              Stream.take(
                MealyMachine.behaviorEffect(machine, state, Stream.fromIterable(inputs)),
                count,
              ),
              inputs.length,
            ),
          ),
        ),
      );
      expect(actual).toEqual(expected);
    },
  );

  /** Running three Mealy machines whose every step is an effect in series gives the same outputs and the same failure whichever two of them are put in series first. */
  it.prop(
    'MealyMachine.behaviorM_series_assoc',
    {
      firstTable: tableOf(
        tableOf(
          Schema.Result(
            Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
            Schema.Literals([0, 1, 2]),
          ),
        ),
      ),
      secondTable: tableOf(
        tableOf(
          Schema.Result(
            Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
            Schema.Literals([0, 1, 2]),
          ),
        ),
      ),
      thirdTable: tableOf(
        tableOf(
          Schema.Result(
            Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
            Schema.Literals([0, 1, 2]),
          ),
        ),
      ),
      firstState: Schema.Literals([0, 1, 2]),
      secondState: Schema.Literals([0, 1, 2]),
      thirdState: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
      count: Schema.Literals([0, 1, 2, 3, 4]),
    },
    ({
      firstTable,
      secondTable,
      thirdTable,
      firstState,
      secondState,
      thirdState,
      inputs,
      count,
    }) => {
      const first = MealyMachine.makeEffect({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) =>
          Effect.fromResult(firstTable[state][input]),
      });
      const second = MealyMachine.makeEffect({
        structure: (state: 0 | 1 | 2) => (firstMiddle: 0 | 1 | 2) =>
          Effect.fromResult(secondTable[state][firstMiddle]),
      });
      const third = MealyMachine.makeEffect({
        structure: (state: 0 | 1 | 2) => (secondMiddle: 0 | 1 | 2) =>
          Effect.fromResult(thirdTable[state][secondMiddle]),
      });
      const actual = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.take(
                MealyMachine.behaviorEffect(
                  MealyMachine.seriesEffect(MealyMachine.seriesEffect(first, second), third),
                  [[firstState, secondState] as const, thirdState] as const,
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
              Stream.take(
                MealyMachine.behaviorEffect(
                  MealyMachine.seriesEffect(first, MealyMachine.seriesEffect(second, third)),
                  [firstState, [secondState, thirdState] as const] as const,
                  Stream.fromIterable(inputs),
                ),
                count,
              ),
              inputs.length,
            ),
          ),
        ),
      );
      expect(actual).toEqual(expected);
    },
  );

  /**
   * Running a Mealy machine upon inputs gives first its output upon the first input and then what running it from the next state gives upon the rest of the inputs.
   *
   * @see https://doi.org/10.1017/CBO9781316823187 Exercise 2.3.2.3
   */
  it.prop(
    'MealyMachine.behavior_eq',
    {
      machineTable: tableOf(
        tableOf(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.NonEmptyArray(Schema.Literals([0, 1, 2])),
    },
    ({ machineTable, state, inputs }) => {
      const machine = MealyMachine.make({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) => machineTable[state][input],
      });
      const step = machine.structure(state);
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(machine, state, Stream.fromIterable(inputs)),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            Stream.prepend(
              MealyMachine.behavior(
                machine,
                step(inputs[0]).next,
                Stream.drop(Stream.fromIterable(inputs), 1),
              ),
              [step(inputs[0]).output],
            ),
            inputs.length,
          ),
        ),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /** Running the steps of a Mealy machine upon inputs gives first its step upon the first input and then what running them from the next state gives upon the rest of the inputs. */
  it.prop(
    'MealyMachine.steps_eq',
    {
      machineTable: tableOf(
        tableOf(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.NonEmptyArray(Schema.Literals([0, 1, 2])),
    },
    ({ machineTable, state, inputs }) => {
      const machine = MealyMachine.make({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) => machineTable[state][input],
      });
      const step = machine.structure(state);
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.steps(machine, state, Stream.fromIterable(inputs)),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            Stream.prepend(
              MealyMachine.steps(
                machine,
                step(inputs[0]).next,
                Stream.drop(Stream.fromIterable(inputs), 1),
              ),
              [step(inputs[0])],
            ),
            inputs.length,
          ),
        ),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /** Running a Mealy machine gives the outputs of its steps. */
  it.prop(
    'MealyMachine.behavior_eq_map_steps',
    {
      machineTable: tableOf(
        tableOf(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
    },
    ({ machineTable, state, inputs }) => {
      const machine = MealyMachine.make({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) => machineTable[state][input],
      });
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(machine, state, Stream.fromIterable(inputs)),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            Stream.map(
              MealyMachine.steps(machine, state, Stream.fromIterable(inputs)),
              (value) => value.output,
            ),
            inputs.length,
          ),
        ),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /** Running a Mealy machine with mapped outputs gives the outputs of running it, mapped. */
  it.prop(
    'MealyMachine.behavior_mapOutput',
    {
      machineTable: tableOf(
        tableOf(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      f: tableOf(Schema.Literals([0, 1, 2])),
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
    },
    ({ machineTable, f, state, inputs }) => {
      const machine = MealyMachine.make({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) => machineTable[state][input],
      });
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(
              MealyMachine.mapOutput(machine, (output: 0 | 1 | 2) => f[output]),
              state,
              Stream.fromIterable(inputs),
            ),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            Stream.map(
              MealyMachine.behavior(machine, state, Stream.fromIterable(inputs)),
              (output: 0 | 1 | 2) => f[output],
            ),
            inputs.length,
          ),
        ),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /** Running a Mealy machine with mapped inputs gives what running it upon the mapped inputs gives. */
  it.prop(
    'MealyMachine.behavior_mapInput',
    {
      machineTable: tableOf(
        tableOf(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      f: tableOf(Schema.Literals([0, 1, 2])),
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
    },
    ({ machineTable, f, state, inputs }) => {
      const machine = MealyMachine.make({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) => machineTable[state][input],
      });
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(
              MealyMachine.mapInput(machine, (input: 0 | 1 | 2) => f[input]),
              state,
              Stream.fromIterable(inputs),
            ),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(
              machine,
              state,
              Stream.map(Stream.fromIterable(inputs), (input: 0 | 1 | 2) => f[input]),
            ),
            inputs.length,
          ),
        ),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /** Running two Mealy machines in series gives what running the second upon the outputs of the first gives. */
  it.prop(
    'MealyMachine.behavior_series',
    {
      firstTable: tableOf(
        tableOf(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      secondTable: tableOf(
        tableOf(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      firstState: Schema.Literals([0, 1, 2]),
      secondState: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
    },
    ({ firstTable, secondTable, firstState, secondState, inputs }) => {
      const first = MealyMachine.make({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) => firstTable[state][input],
      });
      const second = MealyMachine.make({
        structure: (state: 0 | 1 | 2) => (middle: 0 | 1 | 2) => secondTable[state][middle],
      });
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(
              MealyMachine.series(first, second),
              [firstState, secondState] as const,
              Stream.fromIterable(inputs),
            ),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(
              second,
              secondState,
              MealyMachine.behavior(first, firstState, Stream.fromIterable(inputs)),
            ),
            inputs.length,
          ),
        ),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /** Running two Mealy machines side by side gives the pairs of what each gives upon its part of the inputs. */
  it.prop(
    'MealyMachine.behavior_parallel',
    {
      firstTable: tableOf(
        tableOf(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      secondTable: tableOf(
        tableOf(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      firstState: Schema.Literals([0, 1, 2]),
      secondState: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Tuple([Schema.Literals([0, 1, 2]), Schema.Literals([0, 1, 2])])),
    },
    ({ firstTable, secondTable, firstState, secondState, inputs }) => {
      const first = MealyMachine.make({
        structure: (state: 0 | 1 | 2) => (firstInput: 0 | 1 | 2) => firstTable[state][firstInput],
      });
      const second = MealyMachine.make({
        structure: (state: 0 | 1 | 2) => (secondInput: 0 | 1 | 2) =>
          secondTable[state][secondInput],
      });
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(
              MealyMachine.parallel(first, second),
              [firstState, secondState] as const,
              Stream.fromIterable(inputs),
            ),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            Stream.zip(
              MealyMachine.behavior(
                first,
                firstState,
                Stream.map(Stream.fromIterable(inputs), (value) => value[0]),
              ),
              MealyMachine.behavior(
                second,
                secondState,
                Stream.map(Stream.fromIterable(inputs), (value) => value[1]),
              ),
            ),
            inputs.length,
          ),
        ),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /** Running the machine of a function gives the value of the function at every input. */
  it.prop(
    'MealyMachine.behavior_ofFunction',
    {
      f: tableOf(Schema.Literals([0, 1, 2])),
      state: Schema.Void,
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
    },
    ({ f, state, inputs }) => {
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(
              MealyMachine.ofFunction((input: 0 | 1 | 2) => f[input]),
              state,
              Stream.fromIterable(inputs),
            ),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            Stream.map(Stream.fromIterable(inputs), (input: 0 | 1 | 2) => f[input]),
            inputs.length,
          ),
        ),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /** Running the identity machine gives the inputs as they are. */
  it.prop(
    'MealyMachine.behavior_identity',
    { state: Schema.Void, inputs: Schema.Array(Schema.Literals([0, 1, 2])) },
    ({ state, inputs }) => {
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(MealyMachine.identity(), state, Stream.fromIterable(inputs)),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(Stream.take(Stream.fromIterable(inputs), inputs.length)),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /** Running the machine of the sum gives the sum of the two components of every input. */
  it.prop(
    'MealyMachine.behavior_add',
    { state: Schema.Void, inputs: Schema.Array(Schema.Tuple([Schema.Rational, Schema.Rational])) },
    ({ state, inputs }) => {
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(MealyMachine.add(), state, Stream.fromIterable(inputs)),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            Stream.map(Stream.fromIterable(inputs), (pair) => Rational.sum(pair[0], pair[1])),
            inputs.length,
          ),
        ),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /** Running the machine of the product with a factor gives every input times the factor. */
  it.prop(
    'MealyMachine.behavior_scale',
    { factor: Schema.Rational, state: Schema.Void, inputs: Schema.Array(Schema.Rational) },
    ({ factor, state, inputs }) => {
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(MealyMachine.scale(factor), state, Stream.fromIterable(inputs)),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            Stream.map(Stream.fromIterable(inputs), (value) => Rational.multiply(value, factor)),
            inputs.length,
          ),
        ),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /**
   * Running the identity machine in series with a Mealy machine gives what running the machine gives.
   *
   * @see https://doi.org/10.1051/ita:2002009 Definition 2.4 for behaviors rather than up to an isomorphism of the state spaces
   */
  it.prop(
    'MealyMachine.behavior_identity_series',
    {
      machineTable: tableOf(
        tableOf(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      identityState: Schema.Void,
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
    },
    ({ machineTable, identityState, state, inputs }) => {
      const machine = MealyMachine.make({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) => machineTable[state][input],
      });
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(
              MealyMachine.series(MealyMachine.identity(), machine),
              [identityState, state] as const,
              Stream.fromIterable(inputs),
            ),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(machine, state, Stream.fromIterable(inputs)),
            inputs.length,
          ),
        ),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /**
   * Running a Mealy machine in series with the identity machine gives what running the machine gives.
   *
   * @see https://doi.org/10.1051/ita:2002009 Definition 2.4 for behaviors rather than up to an isomorphism of the state spaces
   */
  it.prop(
    'MealyMachine.behavior_series_identity',
    {
      machineTable: tableOf(
        tableOf(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      state: Schema.Literals([0, 1, 2]),
      identityState: Schema.Void,
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
    },
    ({ machineTable, state, identityState, inputs }) => {
      const machine = MealyMachine.make({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) => machineTable[state][input],
      });
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(
              MealyMachine.series(machine, MealyMachine.identity()),
              [state, identityState] as const,
              Stream.fromIterable(inputs),
            ),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(machine, state, Stream.fromIterable(inputs)),
            inputs.length,
          ),
        ),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /** Running the machine of a function in series with a Mealy machine gives what running the machine with inputs mapped by the function gives. */
  it.prop(
    'MealyMachine.behavior_ofFunction_series',
    {
      machineTable: tableOf(
        tableOf(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      f: tableOf(Schema.Literals([0, 1, 2])),
      functionState: Schema.Void,
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
    },
    ({ machineTable, f, functionState, state, inputs }) => {
      const machine = MealyMachine.make({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) => machineTable[state][input],
      });
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(
              MealyMachine.series(
                MealyMachine.ofFunction((input: 0 | 1 | 2) => f[input]),
                machine,
              ),
              [functionState, state] as const,
              Stream.fromIterable(inputs),
            ),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(
              MealyMachine.mapInput(machine, (input: 0 | 1 | 2) => f[input]),
              state,
              Stream.fromIterable(inputs),
            ),
            inputs.length,
          ),
        ),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /** Running a Mealy machine in series with the machine of a function gives what running the machine with outputs mapped by the function gives. */
  it.prop(
    'MealyMachine.behavior_series_ofFunction',
    {
      machineTable: tableOf(
        tableOf(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      f: tableOf(Schema.Literals([0, 1, 2])),
      state: Schema.Literals([0, 1, 2]),
      functionState: Schema.Void,
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
    },
    ({ machineTable, f, state, functionState, inputs }) => {
      const machine = MealyMachine.make({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) => machineTable[state][input],
      });
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(
              MealyMachine.series(
                machine,
                MealyMachine.ofFunction((output: 0 | 1 | 2) => f[output]),
              ),
              [state, functionState] as const,
              Stream.fromIterable(inputs),
            ),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(
              MealyMachine.mapOutput(machine, (output: 0 | 1 | 2) => f[output]),
              state,
              Stream.fromIterable(inputs),
            ),
            inputs.length,
          ),
        ),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /**
   * Running three Mealy machines in series gives the same outputs whichever two of them are put in series first.
   *
   * @see https://doi.org/10.48550/arXiv.2010.10069 Proposition 3.10 for behaviors rather than up to an isomorphism of the state spaces
   */
  it.prop(
    'MealyMachine.behavior_series_assoc',
    {
      firstTable: tableOf(
        tableOf(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      secondTable: tableOf(
        tableOf(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      thirdTable: tableOf(
        tableOf(
          Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
        ),
      ),
      firstState: Schema.Literals([0, 1, 2]),
      secondState: Schema.Literals([0, 1, 2]),
      thirdState: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
    },
    ({ firstTable, secondTable, thirdTable, firstState, secondState, thirdState, inputs }) => {
      const first = MealyMachine.make({
        structure: (state: 0 | 1 | 2) => (input: 0 | 1 | 2) => firstTable[state][input],
      });
      const second = MealyMachine.make({
        structure: (state: 0 | 1 | 2) => (firstMiddle: 0 | 1 | 2) =>
          secondTable[state][firstMiddle],
      });
      const third = MealyMachine.make({
        structure: (state: 0 | 1 | 2) => (secondMiddle: 0 | 1 | 2) =>
          thirdTable[state][secondMiddle],
      });
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(
              MealyMachine.series(MealyMachine.series(first, second), third),
              [[firstState, secondState] as const, thirdState] as const,
              Stream.fromIterable(inputs),
            ),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(
              MealyMachine.series(first, MealyMachine.series(second, third)),
              [firstState, [secondState, thirdState] as const] as const,
              Stream.fromIterable(inputs),
            ),
            inputs.length,
          ),
        ),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /** Checks the value that the kernel of Lean computes for the outputs of the machine of differences upon 1, 2, and then 3 without end. */
  it('behavior', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          MealyMachine.behavior(
            MealyMachine.make({
              structure: (state: Rational.Rational) => (input: Rational.Rational) => ({
                output: Rational.subtract(state, input),
                next: Rational.sum(state, Rational.multiply(Rational.fromBigInt(2n), input)),
              }),
            }),
            Rational.fromBigInt(0n),
            Stream.prepend(
              Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                Rational.fromBigInt(2n),
              ]),
              [Rational.fromBigInt(1n)],
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(-1n), Rational.fromBigInt(0n), Rational.fromBigInt(3n)];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the steps of the machine of differences upon 1, 2, and then 3 without end. */
  it('steps', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.map(
            MealyMachine.steps(
              MealyMachine.make({
                structure: (state: Rational.Rational) => (input: Rational.Rational) => ({
                  output: Rational.subtract(state, input),
                  next: Rational.sum(state, Rational.multiply(Rational.fromBigInt(2n), input)),
                }),
              }),
              Rational.fromBigInt(0n),
              Stream.prepend(
                Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                  Rational.fromBigInt(2n),
                ]),
                [Rational.fromBigInt(1n)],
              ),
            ),
            (step: { readonly output: Rational.Rational; readonly next: Rational.Rational }) =>
              [step.output, step.next] as const,
          ),
          3,
        ),
      ),
    );
    const expected = [
      [Rational.fromBigInt(-1n), Rational.fromBigInt(2n)],
      [Rational.fromBigInt(0n), Rational.fromBigInt(6n)],
      [Rational.fromBigInt(3n), Rational.fromBigInt(12n)],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the machine of differences, each tripled, upon 1, 2, and then 3 without end. */
  it('mapOutput', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          MealyMachine.behavior(
            MealyMachine.mapOutput(
              MealyMachine.make({
                structure: (state: Rational.Rational) => (input: Rational.Rational) => ({
                  output: Rational.subtract(state, input),
                  next: Rational.sum(state, Rational.multiply(Rational.fromBigInt(2n), input)),
                }),
              }),
              (output: Rational.Rational) => Rational.multiply(output, Rational.fromBigInt(3n)),
            ),
            Rational.fromBigInt(0n),
            Stream.prepend(
              Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                Rational.fromBigInt(2n),
              ]),
              [Rational.fromBigInt(1n)],
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(-3n), Rational.fromBigInt(0n), Rational.fromBigInt(9n)];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the machine of differences whose every step is a computation, each tripled, upon 1, 2, and then none. */
  it('mapOutputEffect', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              MealyMachine.behaviorEffect(
                MealyMachine.mapOutputEffect(
                  MealyMachine.makeEffect({
                    structure:
                      (state: Rational.Rational) => (input: Option.Option<Rational.Rational>) =>
                        Effect.map(
                          Option.getOrElse(
                            Option.map(input, (number: Rational.Rational) =>
                              Effect.succeed(number),
                            ),
                            Function.constant(Effect.fail(state)),
                          ),
                          (number: Rational.Rational) => ({
                            output: Rational.subtract(state, number),
                            next: Rational.sum(
                              state,
                              Rational.multiply(Rational.fromBigInt(2n), number),
                            ),
                          }),
                        ),
                  }),
                  (output: Rational.Rational) => Rational.multiply(output, Rational.fromBigInt(3n)),
                ),
                Rational.fromBigInt(0n),
                Stream.prepend(
                  Stream.prepend(Stream.forever(Stream.succeed(Option.none())), [
                    Option.some(Rational.fromBigInt(2n)),
                  ]),
                  [Option.some(Rational.fromBigInt(1n))],
                ),
              ),
              count,
            ),
          ),
        ),
      ),
    );
    const expected = [
      Result.succeed([]),
      Result.succeed([Rational.fromBigInt(-3n)]),
      Result.succeed([Rational.fromBigInt(-3n), Rational.fromBigInt(0n)]),
      Result.fail(Rational.fromBigInt(6n)),
      Result.fail(Rational.fromBigInt(6n)),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the machine of differences upon 1, 2, and then 3 without end, each increased by 10 before the machine takes it. */
  it('mapInput', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          MealyMachine.behavior(
            MealyMachine.mapInput(
              MealyMachine.make({
                structure: (state: Rational.Rational) => (input: Rational.Rational) => ({
                  output: Rational.subtract(state, input),
                  next: Rational.sum(state, Rational.multiply(Rational.fromBigInt(2n), input)),
                }),
              }),
              (input: Rational.Rational) => Rational.sum(input, Rational.fromBigInt(10n)),
            ),
            Rational.fromBigInt(0n),
            Stream.prepend(
              Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                Rational.fromBigInt(2n),
              ]),
              [Rational.fromBigInt(1n)],
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [
      Rational.fromBigInt(-11n),
      Rational.fromBigInt(10n),
      Rational.fromBigInt(33n),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the machine of differences fed into an accumulator, upon 1, 2, and then 3 without end. */
  it('series', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          MealyMachine.behavior(
            MealyMachine.series(
              MealyMachine.make({
                structure: (state: Rational.Rational) => (input: Rational.Rational) => ({
                  output: Rational.subtract(state, input),
                  next: Rational.sum(state, Rational.multiply(Rational.fromBigInt(2n), input)),
                }),
              }),
              MealyMachine.make({
                structure: (state: Rational.Rational) => (input: Rational.Rational) => ({
                  output: Rational.sum(state, input),
                  next: Rational.sum(state, input),
                }),
              }),
            ),
            [Rational.fromBigInt(0n), Rational.fromBigInt(5n)] as const,
            Stream.prepend(
              Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                Rational.fromBigInt(2n),
              ]),
              [Rational.fromBigInt(1n)],
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(4n), Rational.fromBigInt(4n), Rational.fromBigInt(7n)];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the machine of differences whose every step is a computation fed into an accumulator, upon 1, 2, and then none. */
  it('seriesEffect', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              MealyMachine.behaviorEffect(
                MealyMachine.seriesEffect(
                  MealyMachine.makeEffect({
                    structure:
                      (state: Rational.Rational) => (input: Option.Option<Rational.Rational>) =>
                        Effect.map(
                          Option.getOrElse(
                            Option.map(input, (number: Rational.Rational) =>
                              Effect.succeed(number),
                            ),
                            Function.constant(Effect.fail(state)),
                          ),
                          (number: Rational.Rational) => ({
                            output: Rational.subtract(state, number),
                            next: Rational.sum(
                              state,
                              Rational.multiply(Rational.fromBigInt(2n), number),
                            ),
                          }),
                        ),
                  }),
                  MealyMachine.makeEffect({
                    structure: (state: Rational.Rational) => (input: Rational.Rational) =>
                      Effect.succeed({
                        output: Rational.sum(state, input),
                        next: Rational.sum(state, input),
                      }),
                  }),
                ),
                [Rational.fromBigInt(0n), Rational.fromBigInt(5n)] as const,
                Stream.prepend(
                  Stream.prepend(Stream.forever(Stream.succeed(Option.none())), [
                    Option.some(Rational.fromBigInt(2n)),
                  ]),
                  [Option.some(Rational.fromBigInt(1n))],
                ),
              ),
              count,
            ),
          ),
        ),
      ),
    );
    const expected = [
      Result.succeed([]),
      Result.succeed([Rational.fromBigInt(4n)]),
      Result.succeed([Rational.fromBigInt(4n), Rational.fromBigInt(4n)]),
      Result.fail(Rational.fromBigInt(6n)),
      Result.fail(Rational.fromBigInt(6n)),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the machine of differences beside an accumulator, upon the pairs of 1, 2, and then 3 without end, and of 5. */
  it('parallel', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          MealyMachine.behavior(
            MealyMachine.parallel(
              MealyMachine.make({
                structure: (state: Rational.Rational) => (input: Rational.Rational) => ({
                  output: Rational.subtract(state, input),
                  next: Rational.sum(state, Rational.multiply(Rational.fromBigInt(2n), input)),
                }),
              }),
              MealyMachine.make({
                structure: (state: Rational.Rational) => (input: Rational.Rational) => ({
                  output: Rational.sum(state, input),
                  next: Rational.sum(state, input),
                }),
              }),
            ),
            [Rational.fromBigInt(0n), Rational.fromBigInt(5n)] as const,
            Stream.zip(
              Stream.prepend(
                Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                  Rational.fromBigInt(2n),
                ]),
                [Rational.fromBigInt(1n)],
              ),
              Stream.forever(Stream.succeed(Rational.fromBigInt(5n))),
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [
      [Rational.fromBigInt(-1n), Rational.fromBigInt(10n)],
      [Rational.fromBigInt(0n), Rational.fromBigInt(15n)],
      [Rational.fromBigInt(3n), Rational.fromBigInt(20n)],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of two machines whose every step is a computation side by side upon the pairs of 1, 2, and then none, the first of which fails with its state and the second with its state increased by 100 upon none, so the binary map fails with the failure of the first. */
  it('parallelEffect', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              MealyMachine.behaviorEffect(
                MealyMachine.parallelEffect(
                  MealyMachine.makeEffect({
                    structure:
                      (state: Rational.Rational) => (input: Option.Option<Rational.Rational>) =>
                        Effect.map(
                          Option.getOrElse(
                            Option.map(input, (number: Rational.Rational) =>
                              Effect.succeed(number),
                            ),
                            Function.constant(Effect.fail(state)),
                          ),
                          (number: Rational.Rational) => ({
                            output: Rational.subtract(state, number),
                            next: Rational.sum(
                              state,
                              Rational.multiply(Rational.fromBigInt(2n), number),
                            ),
                          }),
                        ),
                  }),
                  MealyMachine.makeEffect({
                    structure:
                      (state: Rational.Rational) => (input: Option.Option<Rational.Rational>) =>
                        Effect.map(
                          Option.getOrElse(
                            Option.map(input, (number: Rational.Rational) =>
                              Effect.succeed(number),
                            ),
                            Function.constant(
                              Effect.fail(Rational.sum(state, Rational.fromBigInt(100n))),
                            ),
                          ),
                          (number: Rational.Rational) => ({
                            output: Rational.sum(state, number),
                            next: Rational.sum(state, number),
                          }),
                        ),
                  }),
                ),
                [Rational.fromBigInt(0n), Rational.fromBigInt(5n)] as const,
                Stream.zip(
                  Stream.prepend(
                    Stream.prepend(Stream.forever(Stream.succeed(Option.none())), [
                      Option.some(Rational.fromBigInt(2n)),
                    ]),
                    [Option.some(Rational.fromBigInt(1n))],
                  ),
                  Stream.prepend(
                    Stream.prepend(Stream.forever(Stream.succeed(Option.none())), [
                      Option.some(Rational.fromBigInt(2n)),
                    ]),
                    [Option.some(Rational.fromBigInt(1n))],
                  ),
                ),
              ),
              count,
            ),
          ),
        ),
      ),
    );
    const expected = [
      Result.succeed([]),
      Result.succeed([[Rational.fromBigInt(-1n), Rational.fromBigInt(6n)]]),
      Result.succeed([
        [Rational.fromBigInt(-1n), Rational.fromBigInt(6n)],
        [Rational.fromBigInt(0n), Rational.fromBigInt(8n)],
      ]),
      Result.fail(Rational.fromBigInt(6n)),
      Result.fail(Rational.fromBigInt(6n)),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the machine of the square upon 1, 2, and then 3 without end. */
  it('ofFunction', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          MealyMachine.behavior(
            MealyMachine.ofFunction((input: Rational.Rational) => Rational.multiply(input, input)),
            undefined,
            Stream.prepend(
              Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                Rational.fromBigInt(2n),
              ]),
              [Rational.fromBigInt(1n)],
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(1n), Rational.fromBigInt(4n), Rational.fromBigInt(9n)];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the machine of the square whose every step is a computation upon 1, 2, and then 3 without end. */
  it('ofFunctionEffect', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              MealyMachine.behaviorEffect(
                MealyMachine.ofFunctionEffect((input: Rational.Rational) =>
                  Rational.multiply(input, input),
                ),
                undefined,
                Stream.prepend(
                  Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                    Rational.fromBigInt(2n),
                  ]),
                  [Rational.fromBigInt(1n)],
                ),
              ),
              count,
            ),
          ),
        ),
      ),
    );
    const expected = [
      Result.succeed([]),
      Result.succeed([Rational.fromBigInt(1n)]),
      Result.succeed([Rational.fromBigInt(1n), Rational.fromBigInt(4n)]),
      Result.succeed([Rational.fromBigInt(1n), Rational.fromBigInt(4n), Rational.fromBigInt(9n)]),
      Result.succeed([
        Rational.fromBigInt(1n),
        Rational.fromBigInt(4n),
        Rational.fromBigInt(9n),
        Rational.fromBigInt(9n),
      ]),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the identity machine upon 1, 2, and then 3 without end. */
  it('identity', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          MealyMachine.behavior(
            MealyMachine.identity(),
            undefined,
            Stream.prepend(
              Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                Rational.fromBigInt(2n),
              ]),
              [Rational.fromBigInt(1n)],
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(1n), Rational.fromBigInt(2n), Rational.fromBigInt(3n)];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the identity machine whose every step is a computation upon 1, 2, and then 3 without end. */
  it('identityEffect', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              MealyMachine.behaviorEffect(
                MealyMachine.identityEffect(),
                undefined,
                Stream.prepend(
                  Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                    Rational.fromBigInt(2n),
                  ]),
                  [Rational.fromBigInt(1n)],
                ),
              ),
              count,
            ),
          ),
        ),
      ),
    );
    const expected = [
      Result.succeed([]),
      Result.succeed([Rational.fromBigInt(1n)]),
      Result.succeed([Rational.fromBigInt(1n), Rational.fromBigInt(2n)]),
      Result.succeed([Rational.fromBigInt(1n), Rational.fromBigInt(2n), Rational.fromBigInt(3n)]),
      Result.succeed([
        Rational.fromBigInt(1n),
        Rational.fromBigInt(2n),
        Rational.fromBigInt(3n),
        Rational.fromBigInt(3n),
      ]),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the machine of the sum upon the pairs of 1, 2, and then 3 without end, and of 5. */
  it('add', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          MealyMachine.behavior(
            MealyMachine.add(),
            undefined,
            Stream.zip(
              Stream.prepend(
                Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                  Rational.fromBigInt(2n),
                ]),
                [Rational.fromBigInt(1n)],
              ),
              Stream.forever(Stream.succeed(Rational.fromBigInt(5n))),
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(6n), Rational.fromBigInt(7n), Rational.fromBigInt(8n)];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the machine of the sum whose every step is a computation upon the pairs of 1, 2, and then 3 without end, and of 5. */
  it('addEffect', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              MealyMachine.behaviorEffect(
                MealyMachine.addEffect(),
                undefined,
                Stream.zip(
                  Stream.prepend(
                    Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                      Rational.fromBigInt(2n),
                    ]),
                    [Rational.fromBigInt(1n)],
                  ),
                  Stream.forever(Stream.succeed(Rational.fromBigInt(5n))),
                ),
              ),
              count,
            ),
          ),
        ),
      ),
    );
    const expected = [
      Result.succeed([]),
      Result.succeed([Rational.fromBigInt(6n)]),
      Result.succeed([Rational.fromBigInt(6n), Rational.fromBigInt(7n)]),
      Result.succeed([Rational.fromBigInt(6n), Rational.fromBigInt(7n), Rational.fromBigInt(8n)]),
      Result.succeed([
        Rational.fromBigInt(6n),
        Rational.fromBigInt(7n),
        Rational.fromBigInt(8n),
        Rational.fromBigInt(8n),
      ]),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the machine of the product with -3 upon 1, 2, and then 3 without end. */
  it('scale', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          MealyMachine.behavior(
            MealyMachine.scale(Rational.negate(Rational.fromBigInt(3n))),
            undefined,
            Stream.prepend(
              Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                Rational.fromBigInt(2n),
              ]),
              [Rational.fromBigInt(1n)],
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(-3n), Rational.fromBigInt(-6n), Rational.fromBigInt(-9n)];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the machine of the product with -3 whose every step is a computation upon 1, 2, and then 3 without end. */
  it('scaleEffect', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              MealyMachine.behaviorEffect(
                MealyMachine.scaleEffect(Rational.negate(Rational.fromBigInt(3n))),
                undefined,
                Stream.prepend(
                  Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                    Rational.fromBigInt(2n),
                  ]),
                  [Rational.fromBigInt(1n)],
                ),
              ),
              count,
            ),
          ),
        ),
      ),
    );
    const expected = [
      Result.succeed([]),
      Result.succeed([Rational.fromBigInt(-3n)]),
      Result.succeed([Rational.fromBigInt(-3n), Rational.fromBigInt(-6n)]),
      Result.succeed([
        Rational.fromBigInt(-3n),
        Rational.fromBigInt(-6n),
        Rational.fromBigInt(-9n),
      ]),
      Result.succeed([
        Rational.fromBigInt(-3n),
        Rational.fromBigInt(-6n),
        Rational.fromBigInt(-9n),
        Rational.fromBigInt(-9n),
      ]),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the machine that feeds back the sum of its state and its input, starting from 0 with 1 fed back, upon 1, 2, and then 3 without end. */
  it('feedback', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          MealyMachine.behavior(
            MealyMachine.feedback(
              MealyMachine.make({
                structure:
                  (state: Rational.Rational) =>
                  (pair: readonly [Rational.Rational, Rational.Rational]) => ({
                    output: [
                      Rational.subtract(pair[0], pair[1]),
                      Rational.sum(state, pair[0]),
                    ] as const,
                    next: Rational.sum(state, Rational.fromBigInt(1n)),
                  }),
              }),
            ),
            [Rational.fromBigInt(0n), Rational.fromBigInt(1n)] as const,
            Stream.prepend(
              Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                Rational.fromBigInt(2n),
              ]),
              [Rational.fromBigInt(1n)],
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(0n), Rational.fromBigInt(1n), Rational.fromBigInt(0n)];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the machine whose every step is a computation that feeds back the sum of its state and its input, starting from 0 with 1 fed back, upon 1, 2, and then none, which fails with its state upon none. */
  it('feedbackEffect', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              MealyMachine.behaviorEffect(
                MealyMachine.feedbackEffect(
                  MealyMachine.makeEffect({
                    structure:
                      (state: Rational.Rational) =>
                      (pair: readonly [Option.Option<Rational.Rational>, Rational.Rational]) =>
                        Effect.map(
                          Option.getOrElse(
                            Option.map(pair[0], (number: Rational.Rational) =>
                              Effect.succeed(number),
                            ),
                            Function.constant(Effect.fail(state)),
                          ),
                          (number: Rational.Rational) => ({
                            output: [
                              Rational.subtract(number, pair[1]),
                              Rational.sum(state, number),
                            ] as const,
                            next: Rational.sum(state, Rational.fromBigInt(1n)),
                          }),
                        ),
                  }),
                ),
                [Rational.fromBigInt(0n), Rational.fromBigInt(1n)] as const,
                Stream.prepend(
                  Stream.prepend(Stream.forever(Stream.succeed(Option.none())), [
                    Option.some(Rational.fromBigInt(2n)),
                  ]),
                  [Option.some(Rational.fromBigInt(1n))],
                ),
              ),
              count,
            ),
          ),
        ),
      ),
    );
    const expected = [
      Result.succeed([]),
      Result.succeed([Rational.fromBigInt(0n)]),
      Result.succeed([Rational.fromBigInt(0n), Rational.fromBigInt(1n)]),
      Result.fail(Rational.fromBigInt(2n)),
      Result.fail(Rational.fromBigInt(2n)),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the machine of differences whose every step is a computation upon 1, 2, and then none, which fails with its state upon none. */
  it('behaviorM', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              MealyMachine.behaviorEffect(
                MealyMachine.makeEffect({
                  structure:
                    (state: Rational.Rational) => (input: Option.Option<Rational.Rational>) =>
                      Effect.map(
                        Option.getOrElse(
                          Option.map(input, (number: Rational.Rational) => Effect.succeed(number)),
                          Function.constant(Effect.fail(state)),
                        ),
                        (number: Rational.Rational) => ({
                          output: Rational.subtract(state, number),
                          next: Rational.sum(
                            state,
                            Rational.multiply(Rational.fromBigInt(2n), number),
                          ),
                        }),
                      ),
                }),
                Rational.fromBigInt(0n),
                Stream.prepend(
                  Stream.prepend(Stream.forever(Stream.succeed(Option.none())), [
                    Option.some(Rational.fromBigInt(2n)),
                  ]),
                  [Option.some(Rational.fromBigInt(1n))],
                ),
              ),
              count,
            ),
          ),
        ),
      ),
    );
    const expected = [
      Result.succeed([]),
      Result.succeed([Rational.fromBigInt(-1n)]),
      Result.succeed([Rational.fromBigInt(-1n), Rational.fromBigInt(0n)]),
      Result.fail(Rational.fromBigInt(6n)),
      Result.fail(Rational.fromBigInt(6n)),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the steps of the machine of differences whose every step is a computation upon 1, 2, and then none, which fails with its state upon none. */
  it('stepsM', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.map(
                MealyMachine.stepsEffect(
                  MealyMachine.makeEffect({
                    structure:
                      (state: Rational.Rational) => (input: Option.Option<Rational.Rational>) =>
                        Effect.map(
                          Option.getOrElse(
                            Option.map(input, (number: Rational.Rational) =>
                              Effect.succeed(number),
                            ),
                            Function.constant(Effect.fail(state)),
                          ),
                          (number: Rational.Rational) => ({
                            output: Rational.subtract(state, number),
                            next: Rational.sum(
                              state,
                              Rational.multiply(Rational.fromBigInt(2n), number),
                            ),
                          }),
                        ),
                  }),
                  Rational.fromBigInt(0n),
                  Stream.prepend(
                    Stream.prepend(Stream.forever(Stream.succeed(Option.none())), [
                      Option.some(Rational.fromBigInt(2n)),
                    ]),
                    [Option.some(Rational.fromBigInt(1n))],
                  ),
                ),
                (step) => [step.output, step.next] as const,
              ),
              count,
            ),
          ),
        ),
      ),
    );
    const expected = [
      Result.succeed([]),
      Result.succeed([[Rational.fromBigInt(-1n), Rational.fromBigInt(2n)]]),
      Result.succeed([
        [Rational.fromBigInt(-1n), Rational.fromBigInt(2n)],
        [Rational.fromBigInt(0n), Rational.fromBigInt(6n)],
      ]),
      Result.fail(Rational.fromBigInt(6n)),
      Result.fail(Rational.fromBigInt(6n)),
    ];
    expect(actual).toEqual(expected);
  });
});

// Written by the translator from `Falkara.Simulation.Coalgebra.DeterministicAutomaton`, so every change by hand is lost when the translator runs.
import { describe, expect, it } from '@effect/vitest';
import { Effect, Function, Option, Rational, Result, Schema, Stream } from 'effect';

import * as DeterministicAutomaton from '#src/Coalgebra/DeterministicAutomaton';
import * as MealyMachine from '#src/Coalgebra/MealyMachine';

describe('Coalgebra/DeterministicAutomaton', () => {
  /** A schema of the table of a function from three values, its value at each of them. */
  const tableOf = <Value extends Schema.Constraint>(value: Value) =>
    Schema.Tuple([value, value, value]);

  /** Running a deterministic automaton whose every transition is an effect with mapped outputs gives the outputs of running it, mapped, and the same failure. */
  it.prop(
    'DeterministicAutomaton.behaviorM_mapOutput',
    {
      automatonTable: tableOf(
        Schema.Struct({
          output: Schema.Literals([0, 1, 2]),
          next: tableOf(Schema.Result(Schema.Literals([0, 1, 2]), Schema.Literals([0, 1, 2]))),
        }),
      ),
      f: tableOf(Schema.Literals([0, 1, 2])),
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
      count: Schema.Literals([0, 1, 2, 3, 4]),
    },
    ({ automatonTable, f, state, inputs, count }) => {
      const automaton = DeterministicAutomaton.makeEffect({
        structure: (state: 0 | 1 | 2) => ({
          output: automatonTable[state].output,
          next: (input: 0 | 1 | 2) => Effect.fromResult(automatonTable[state].next[input]),
        }),
      });
      const actual = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.take(
                DeterministicAutomaton.behaviorEffect(
                  DeterministicAutomaton.mapOutput(automaton, (output: 0 | 1 | 2) => f[output]),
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
                  DeterministicAutomaton.behaviorEffect(
                    automaton,
                    state,
                    Stream.fromIterable(inputs),
                  ),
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

  /** Running a deterministic automaton whose every transition is an effect with mapped inputs gives what running it upon the mapped inputs gives, and the same failure. */
  it.prop(
    'DeterministicAutomaton.behaviorM_mapInput',
    {
      automatonTable: tableOf(
        Schema.Struct({
          output: Schema.Literals([0, 1, 2]),
          next: tableOf(Schema.Result(Schema.Literals([0, 1, 2]), Schema.Literals([0, 1, 2]))),
        }),
      ),
      f: tableOf(Schema.Literals([0, 1, 2])),
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
      count: Schema.Literals([0, 1, 2, 3, 4]),
    },
    ({ automatonTable, f, state, inputs, count }) => {
      const automaton = DeterministicAutomaton.makeEffect({
        structure: (state: 0 | 1 | 2) => ({
          output: automatonTable[state].output,
          next: (input: 0 | 1 | 2) => Effect.fromResult(automatonTable[state].next[input]),
        }),
      });
      const actual = Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.take(
                DeterministicAutomaton.behaviorEffect(
                  DeterministicAutomaton.mapInput(automaton, (input: 0 | 1 | 2) => f[input]),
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
                DeterministicAutomaton.behaviorEffect(
                  automaton,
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

  /**
   * Running a deterministic automaton upon inputs gives first the output of its state and then what running it from the state that the first input leads to gives upon the rest of the inputs.
   *
   * @see https://doi.org/10.1017/CBO9781316823187 Exercise 2.2.8.1 on streams rather than lists
   */
  it.prop(
    'DeterministicAutomaton.behavior_eq',
    {
      automatonTable: tableOf(
        Schema.Struct({
          output: Schema.Literals([0, 1, 2]),
          next: tableOf(Schema.Literals([0, 1, 2])),
        }),
      ),
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.NonEmptyArray(Schema.Literals([0, 1, 2])),
    },
    ({ automatonTable, state, inputs }) => {
      const automaton = DeterministicAutomaton.make({
        structure: (state: 0 | 1 | 2) => ({
          output: automatonTable[state].output,
          next: (input: 0 | 1 | 2) => automatonTable[state].next[input],
        }),
      });
      const step = automaton.structure(state);
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            DeterministicAutomaton.behavior(automaton, state, Stream.fromIterable(inputs)),
            inputs.length,
          ),
        ),
      );
      const expected = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            Stream.prepend(
              DeterministicAutomaton.behavior(
                automaton,
                step.next(inputs[0]),
                Stream.drop(Stream.fromIterable(inputs), 1),
              ),
              [step.output],
            ),
            inputs.length,
          ),
        ),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /** Running a deterministic automaton with mapped outputs gives the outputs of running it, mapped. */
  it.prop(
    'DeterministicAutomaton.behavior_mapOutput',
    {
      automatonTable: tableOf(
        Schema.Struct({
          output: Schema.Literals([0, 1, 2]),
          next: tableOf(Schema.Literals([0, 1, 2])),
        }),
      ),
      f: tableOf(Schema.Literals([0, 1, 2])),
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
    },
    ({ automatonTable, f, state, inputs }) => {
      const automaton = DeterministicAutomaton.make({
        structure: (state: 0 | 1 | 2) => ({
          output: automatonTable[state].output,
          next: (input: 0 | 1 | 2) => automatonTable[state].next[input],
        }),
      });
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            DeterministicAutomaton.behavior(
              DeterministicAutomaton.mapOutput(automaton, (output: 0 | 1 | 2) => f[output]),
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
              DeterministicAutomaton.behavior(automaton, state, Stream.fromIterable(inputs)),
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

  /** Running a deterministic automaton with mapped inputs gives what running it upon the mapped inputs gives. */
  it.prop(
    'DeterministicAutomaton.behavior_mapInput',
    {
      automatonTable: tableOf(
        Schema.Struct({
          output: Schema.Literals([0, 1, 2]),
          next: tableOf(Schema.Literals([0, 1, 2])),
        }),
      ),
      f: tableOf(Schema.Literals([0, 1, 2])),
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
    },
    ({ automatonTable, f, state, inputs }) => {
      const automaton = DeterministicAutomaton.make({
        structure: (state: 0 | 1 | 2) => ({
          output: automatonTable[state].output,
          next: (input: 0 | 1 | 2) => automatonTable[state].next[input],
        }),
      });
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            DeterministicAutomaton.behavior(
              DeterministicAutomaton.mapInput(automaton, (input: 0 | 1 | 2) => f[input]),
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
            DeterministicAutomaton.behavior(
              automaton,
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

  /** Running the Mealy machine of a deterministic automaton gives what running the automaton gives. */
  it.prop(
    'DeterministicAutomaton.behavior_toMealyMachine',
    {
      automatonTable: tableOf(
        Schema.Struct({
          output: Schema.Literals([0, 1, 2]),
          next: tableOf(Schema.Literals([0, 1, 2])),
        }),
      ),
      state: Schema.Literals([0, 1, 2]),
      inputs: Schema.Array(Schema.Literals([0, 1, 2])),
    },
    ({ automatonTable, state, inputs }) => {
      const automaton = DeterministicAutomaton.make({
        structure: (state: 0 | 1 | 2) => ({
          output: automatonTable[state].output,
          next: (input: 0 | 1 | 2) => automatonTable[state].next[input],
        }),
      });
      const actual = Effect.runSync(
        Stream.runCollect(
          Stream.take(
            MealyMachine.behavior(
              DeterministicAutomaton.toMealyMachine(automaton),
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
            DeterministicAutomaton.behavior(automaton, state, Stream.fromIterable(inputs)),
            inputs.length,
          ),
        ),
      );
      expect(actual).toHaveLength(inputs.length);
      expect(actual).toEqual(expected);
    },
  );

  /** Checks the value that the kernel of Lean computes for the outputs of the automaton of doubled sums from 1 upon 1, 2, and then 3 without end. */
  it('behavior', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          DeterministicAutomaton.behavior(
            DeterministicAutomaton.make({
              structure: (state: Rational.Rational) => ({
                output: Rational.multiply(state, Rational.fromBigInt(2n)),
                next: (input: Rational.Rational) => Rational.sum(state, input),
              }),
            }),
            Rational.fromBigInt(1n),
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
    const expected = [Rational.fromBigInt(2n), Rational.fromBigInt(4n), Rational.fromBigInt(8n)];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the automaton of doubled sums from 1, each less 1, upon 1, 2, and then 3 without end. */
  it('mapOutput', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          DeterministicAutomaton.behavior(
            DeterministicAutomaton.mapOutput(
              DeterministicAutomaton.make({
                structure: (state: Rational.Rational) => ({
                  output: Rational.multiply(state, Rational.fromBigInt(2n)),
                  next: (input: Rational.Rational) => Rational.sum(state, input),
                }),
              }),
              (output: Rational.Rational) => Rational.subtract(output, Rational.fromBigInt(1n)),
            ),
            Rational.fromBigInt(1n),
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
    const expected = [Rational.fromBigInt(1n), Rational.fromBigInt(3n), Rational.fromBigInt(7n)];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the automaton of doubled sums from 1 upon 1, 2, and then 3 without end, each tripled before the automaton takes it. */
  it('mapInput', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          DeterministicAutomaton.behavior(
            DeterministicAutomaton.mapInput(
              DeterministicAutomaton.make({
                structure: (state: Rational.Rational) => ({
                  output: Rational.multiply(state, Rational.fromBigInt(2n)),
                  next: (input: Rational.Rational) => Rational.sum(state, input),
                }),
              }),
              (input: Rational.Rational) => Rational.multiply(input, Rational.fromBigInt(3n)),
            ),
            Rational.fromBigInt(1n),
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
    const expected = [Rational.fromBigInt(2n), Rational.fromBigInt(8n), Rational.fromBigInt(20n)];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the machine of the automaton of doubled sums from 1 upon 1, 2, and then 3 without end. */
  it('toMealyMachine', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          MealyMachine.behavior(
            DeterministicAutomaton.toMealyMachine(
              DeterministicAutomaton.make({
                structure: (state: Rational.Rational) => ({
                  output: Rational.multiply(state, Rational.fromBigInt(2n)),
                  next: (input: Rational.Rational) => Rational.sum(state, input),
                }),
              }),
            ),
            Rational.fromBigInt(1n),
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
    const expected = [Rational.fromBigInt(2n), Rational.fromBigInt(4n), Rational.fromBigInt(8n)];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the machine of the automaton of doubled sums from 1 whose every transition is a computation upon 1, 2, and then none, which fails with its state upon none. */
  it('toMealyMachineEffect', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              MealyMachine.behaviorEffect(
                DeterministicAutomaton.toMealyMachineEffect(
                  DeterministicAutomaton.makeEffect({
                    structure: (state: Rational.Rational) => ({
                      output: Rational.multiply(state, Rational.fromBigInt(2n)),
                      next: (input: Option.Option<Rational.Rational>) =>
                        Option.getOrElse(
                          Option.map(input, (number: Rational.Rational) =>
                            Effect.succeed(Rational.sum(state, number)),
                          ),
                          Function.constant(Effect.fail(state)),
                        ),
                    }),
                  }),
                ),
                Rational.fromBigInt(1n),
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
      Result.succeed([Rational.fromBigInt(2n)]),
      Result.succeed([Rational.fromBigInt(2n), Rational.fromBigInt(4n)]),
      Result.fail(Rational.fromBigInt(4n)),
      Result.fail(Rational.fromBigInt(4n)),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the automaton of doubled sums from 1 whose every transition is a computation upon 1, 2, and then none, which fails with its state upon none. */
  it('behaviorM', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              DeterministicAutomaton.behaviorEffect(
                DeterministicAutomaton.makeEffect({
                  structure: (state: Rational.Rational) => ({
                    output: Rational.multiply(state, Rational.fromBigInt(2n)),
                    next: (input: Option.Option<Rational.Rational>) =>
                      Option.getOrElse(
                        Option.map(input, (number: Rational.Rational) =>
                          Effect.succeed(Rational.sum(state, number)),
                        ),
                        Function.constant(Effect.fail(state)),
                      ),
                  }),
                }),
                Rational.fromBigInt(1n),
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
      Result.succeed([Rational.fromBigInt(2n)]),
      Result.succeed([Rational.fromBigInt(2n), Rational.fromBigInt(4n)]),
      Result.succeed([Rational.fromBigInt(2n), Rational.fromBigInt(4n), Rational.fromBigInt(8n)]),
      Result.fail(Rational.fromBigInt(4n)),
    ];
    expect(actual).toEqual(expected);
  });
});

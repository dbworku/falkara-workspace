// Written by the translator from `Falkara.Simulation.Coalgebra.SequenceCoalgebra`, so every change by hand is lost when the translator runs.
import { describe, expect, it } from '@effect/vitest';
import { Effect, Function, Option, Rational, Result, Schema, Stream } from 'effect';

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

  /**
   * Running a sequence coalgebra gives nothing where its structure gives nothing, and otherwise the output of its structure and then what running it from the next state gives.
   *
   * @see https://doi.org/10.1017/CBO9781316823187 Proposition 1.2.1
   */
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

  /** Checks the value that the kernel of Lean computes for the outputs of the coalgebra of the numbers of three options, which ends once the first holds none. */
  it('behavior', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          SequenceCoalgebra.behavior(
            SequenceCoalgebra.make({
              structure: (
                state: readonly [
                  Option.Option<Rational.Rational>,
                  readonly [Option.Option<Rational.Rational>, Option.Option<Rational.Rational>],
                ],
              ) =>
                Option.map(state[0], (number: Rational.Rational) => ({
                  output: number,
                  next: [state[1][0], [state[1][1], state[1][1]] as const] as const,
                })),
            }),
            [
              Option.some(Rational.fromBigInt(1n)),
              [Option.some(Rational.fromBigInt(2n)), Option.none()] as const,
            ] as const,
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(1n), Rational.fromBigInt(2n)];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the steps of the coalgebra of the numbers of three options, which end once the first holds none. */
  it('steps', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.map(
            SequenceCoalgebra.steps(
              SequenceCoalgebra.make({
                structure: (
                  state: readonly [
                    Option.Option<Rational.Rational>,
                    readonly [Option.Option<Rational.Rational>, Option.Option<Rational.Rational>],
                  ],
                ) =>
                  Option.map(state[0], (number: Rational.Rational) => ({
                    output: number,
                    next: [state[1][0], [state[1][1], state[1][1]] as const] as const,
                  })),
              }),
              [
                Option.some(Rational.fromBigInt(1n)),
                [Option.some(Rational.fromBigInt(2n)), Option.none()] as const,
              ] as const,
            ),
            (step: {
              readonly output: Rational.Rational;
              readonly next: readonly [
                Option.Option<Rational.Rational>,
                readonly [Option.Option<Rational.Rational>, Option.Option<Rational.Rational>],
              ];
            }) =>
              [
                step.output,
                Option.getOrElse(step.next[0], Function.constant(Rational.fromBigInt(0n))),
              ] as const,
          ),
          3,
        ),
      ),
    );
    const expected = [
      [Rational.fromBigInt(1n), Rational.fromBigInt(2n)],
      [Rational.fromBigInt(2n), Rational.fromBigInt(0n)],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the coalgebra of the numbers of three options, each less 1, which end once the first holds none. */
  it('mapOutput', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          SequenceCoalgebra.behavior(
            SequenceCoalgebra.mapOutput(
              SequenceCoalgebra.make({
                structure: (
                  state: readonly [
                    Option.Option<Rational.Rational>,
                    readonly [Option.Option<Rational.Rational>, Option.Option<Rational.Rational>],
                  ],
                ) =>
                  Option.map(state[0], (number: Rational.Rational) => ({
                    output: number,
                    next: [state[1][0], [state[1][1], state[1][1]] as const] as const,
                  })),
              }),
              (output: Rational.Rational) => Rational.subtract(output, Rational.fromBigInt(1n)),
            ),
            [
              Option.some(Rational.fromBigInt(1n)),
              [Option.some(Rational.fromBigInt(2n)), Option.none()] as const,
            ] as const,
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(0n), Rational.fromBigInt(1n)];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the coalgebra whose every step is a computation of the numbers of three options, each tripled, which fail once the first option holds none. */
  it('mapOutputEffect', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              SequenceCoalgebra.behaviorEffect(
                SequenceCoalgebra.mapOutputEffect(
                  SequenceCoalgebra.makeEffect({
                    structure: (
                      state: readonly [
                        Option.Option<Rational.Rational>,
                        readonly [
                          Option.Option<Rational.Rational>,
                          Option.Option<Rational.Rational>,
                        ],
                      ],
                    ) =>
                      Effect.map(
                        Option.getOrElse(
                          Option.map(state[0], (number: Rational.Rational) =>
                            Effect.succeed(number),
                          ),
                          Function.constant(Effect.fail(Rational.fromBigInt(7n))),
                        ),
                        (number: Rational.Rational) =>
                          Option.some({
                            output: number,
                            next: [state[1][0], [state[1][1], state[1][1]] as const] as const,
                          }),
                      ),
                  }),
                  (output: Rational.Rational) => Rational.multiply(output, Rational.fromBigInt(3n)),
                ),
                [
                  Option.some(Rational.fromBigInt(1n)),
                  [Option.some(Rational.fromBigInt(2n)), Option.none()] as const,
                ] as const,
              ),
              count,
            ),
          ),
        ),
      ),
    );
    const expected = [
      Result.succeed([]),
      Result.succeed([Rational.fromBigInt(3n)]),
      Result.succeed([Rational.fromBigInt(3n), Rational.fromBigInt(6n)]),
      Result.fail(Rational.fromBigInt(7n)),
      Result.fail(Rational.fromBigInt(7n)),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the coalgebra whose every step is a computation of the numbers of three options, which fails once the first holds none. */
  it('behaviorM', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              SequenceCoalgebra.behaviorEffect(
                SequenceCoalgebra.makeEffect({
                  structure: (
                    state: readonly [
                      Option.Option<Rational.Rational>,
                      readonly [Option.Option<Rational.Rational>, Option.Option<Rational.Rational>],
                    ],
                  ) =>
                    Effect.map(
                      Option.getOrElse(
                        Option.map(state[0], (number: Rational.Rational) => Effect.succeed(number)),
                        Function.constant(Effect.fail(Rational.fromBigInt(7n))),
                      ),
                      (number: Rational.Rational) =>
                        Option.some({
                          output: number,
                          next: [state[1][0], [state[1][1], state[1][1]] as const] as const,
                        }),
                    ),
                }),
                [
                  Option.some(Rational.fromBigInt(1n)),
                  [Option.some(Rational.fromBigInt(2n)), Option.none()] as const,
                ] as const,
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
      Result.fail(Rational.fromBigInt(7n)),
      Result.fail(Rational.fromBigInt(7n)),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the steps of the coalgebra whose every step is a computation of the numbers of three options, each as the pair of its output and the number that the first option of its next state holds, or 0, which fail once the first option holds none. */
  it('stepsM', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.map(
                SequenceCoalgebra.stepsEffect(
                  SequenceCoalgebra.makeEffect({
                    structure: (
                      state: readonly [
                        Option.Option<Rational.Rational>,
                        readonly [
                          Option.Option<Rational.Rational>,
                          Option.Option<Rational.Rational>,
                        ],
                      ],
                    ) =>
                      Effect.map(
                        Option.getOrElse(
                          Option.map(state[0], (number: Rational.Rational) =>
                            Effect.succeed(number),
                          ),
                          Function.constant(Effect.fail(Rational.fromBigInt(7n))),
                        ),
                        (number: Rational.Rational) =>
                          Option.some({
                            output: number,
                            next: [state[1][0], [state[1][1], state[1][1]] as const] as const,
                          }),
                      ),
                  }),
                  [
                    Option.some(Rational.fromBigInt(1n)),
                    [Option.some(Rational.fromBigInt(2n)), Option.none()] as const,
                  ] as const,
                ),
                (step) =>
                  [
                    step.output,
                    Option.getOrElse(step.next[0], Function.constant(Rational.fromBigInt(0n))),
                  ] as const,
              ),
              count,
            ),
          ),
        ),
      ),
    );
    const expected = [
      Result.succeed([]),
      Result.succeed([[Rational.fromBigInt(1n), Rational.fromBigInt(2n)]]),
      Result.succeed([
        [Rational.fromBigInt(1n), Rational.fromBigInt(2n)],
        [Rational.fromBigInt(2n), Rational.fromBigInt(0n)],
      ]),
      Result.fail(Rational.fromBigInt(7n)),
      Result.fail(Rational.fromBigInt(7n)),
    ];
    expect(actual).toEqual(expected);
  });
});

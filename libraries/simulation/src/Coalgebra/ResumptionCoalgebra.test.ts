// Written by the translator from `Falkara.Simulation.Coalgebra.ResumptionCoalgebra`, so every change by hand is lost when the translator runs.
import { describe, expect, it } from '@effect/vitest';
import { Array, Channel, Effect, Function, Option, Rational, Result, Schema, Stream } from 'effect';

import * as ResumptionCoalgebra from '#src/Coalgebra/ResumptionCoalgebra';
import * as SequenceCoalgebra from '#src/Coalgebra/SequenceCoalgebra';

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

  /** Checks the value that the kernel of Lean computes for the outputs of the sequence coalgebra of the coalgebra of the numbers of three options, which end once the first holds none. */
  it('toSequenceCoalgebra', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          SequenceCoalgebra.behavior(
            ResumptionCoalgebra.toSequenceCoalgebra(
              ResumptionCoalgebra.make({
                structure: (
                  state: readonly [
                    Option.Option<Rational.Rational>,
                    readonly [Option.Option<Rational.Rational>, Option.Option<Rational.Rational>],
                  ],
                ) =>
                  Option.getOrElse(
                    Option.map(state[0], (number: Rational.Rational) =>
                      Result.succeed({
                        output: number,
                        next: [state[1][0], [state[1][1], state[1][1]] as const] as const,
                      }),
                    ),
                    Function.constant(Result.fail(Rational.fromBigInt(7n))),
                  ),
              }),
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
    const expected = [Rational.fromBigInt(1n), Rational.fromBigInt(2n)];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the sequence coalgebra of the coalgebra whose every step is a computation of the number of the first of three options, which fail in its second step. */
  it('toSequenceCoalgebraEffect', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              SequenceCoalgebra.behaviorEffect(
                ResumptionCoalgebra.toSequenceCoalgebraEffect(
                  ResumptionCoalgebra.makeEffect({
                    structure: (
                      state: readonly [
                        Option.Option<Rational.Rational>,
                        readonly [
                          Option.Option<Option.Option<Rational.Rational>>,
                          Option.Option<Option.Option<Rational.Rational>>,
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
                          Option.getOrElse(
                            Option.map(state[1][0], (next: Option.Option<Rational.Rational>) =>
                              Result.succeed({
                                output: number,
                                next: [next, [state[1][1], state[1][1]] as const] as const,
                              }),
                            ),
                            Function.constant(Result.fail(number)),
                          ),
                      ),
                  }),
                ),
                [
                  Option.some(Rational.fromBigInt(1n)),
                  [Option.some(Option.none()), Option.none()] as const,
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
      Result.fail(Rational.fromBigInt(7n)),
      Result.fail(Rational.fromBigInt(7n)),
      Result.fail(Rational.fromBigInt(7n)),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the outputs of the coalgebra of the numbers of three options, which end once the first holds none. */
  it('behavior', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          ResumptionCoalgebra.behavior(
            ResumptionCoalgebra.make({
              structure: (
                state: readonly [
                  Option.Option<Rational.Rational>,
                  readonly [Option.Option<Rational.Rational>, Option.Option<Rational.Rational>],
                ],
              ) =>
                Option.getOrElse(
                  Option.map(state[0], (number: Rational.Rational) =>
                    Result.succeed({
                      output: number,
                      next: [state[1][0], [state[1][1], state[1][1]] as const] as const,
                    }),
                  ),
                  Function.constant(Result.fail(Rational.fromBigInt(7n))),
                ),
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
            ResumptionCoalgebra.steps(
              ResumptionCoalgebra.make({
                structure: (
                  state: readonly [
                    Option.Option<Rational.Rational>,
                    readonly [Option.Option<Rational.Rational>, Option.Option<Rational.Rational>],
                  ],
                ) =>
                  Option.getOrElse(
                    Option.map(state[0], (number: Rational.Rational) =>
                      Result.succeed({
                        output: number,
                        next: [state[1][0], [state[1][1], state[1][1]] as const] as const,
                      }),
                    ),
                    Function.constant(Result.fail(Rational.fromBigInt(7n))),
                  ),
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

  /** Checks the value that the kernel of Lean computes for the outputs of the coalgebra whose every step is a computation of the number of the first of three options, which fails in its second step, as the second option leaves the first option of the next state none. */
  it('behaviorM', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              ResumptionCoalgebra.behaviorEffect(
                ResumptionCoalgebra.makeEffect({
                  structure: (
                    state: readonly [
                      Option.Option<Rational.Rational>,
                      readonly [
                        Option.Option<Option.Option<Rational.Rational>>,
                        Option.Option<Option.Option<Rational.Rational>>,
                      ],
                    ],
                  ) =>
                    Effect.map(
                      Option.getOrElse(
                        Option.map(state[0], (number: Rational.Rational) => Effect.succeed(number)),
                        Function.constant(Effect.fail(Rational.fromBigInt(7n))),
                      ),
                      (number: Rational.Rational) =>
                        Option.getOrElse(
                          Option.map(state[1][0], (next: Option.Option<Rational.Rational>) =>
                            Result.succeed({
                              output: number,
                              next: [next, [state[1][1], state[1][1]] as const] as const,
                            }),
                          ),
                          Function.constant(Result.fail(number)),
                        ),
                    ),
                }),
                [
                  Option.some(Rational.fromBigInt(1n)),
                  [Option.some(Option.none()), Option.none()] as const,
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
      Result.fail(Rational.fromBigInt(7n)),
      Result.fail(Rational.fromBigInt(7n)),
      Result.fail(Rational.fromBigInt(7n)),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the steps of the coalgebra whose every step is a computation of the number of the first of three options, each as the pair of its output and the number that the first option of its next state holds, or 0, which fail in its second step. */
  it('stepsM', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.map(
                ResumptionCoalgebra.stepsEffect(
                  ResumptionCoalgebra.makeEffect({
                    structure: (
                      state: readonly [
                        Option.Option<Rational.Rational>,
                        readonly [
                          Option.Option<Option.Option<Rational.Rational>>,
                          Option.Option<Option.Option<Rational.Rational>>,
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
                          Option.getOrElse(
                            Option.map(state[1][0], (next: Option.Option<Rational.Rational>) =>
                              Result.succeed({
                                output: number,
                                next: [next, [state[1][1], state[1][1]] as const] as const,
                              }),
                            ),
                            Function.constant(Result.fail(number)),
                          ),
                      ),
                  }),
                  [
                    Option.some(Rational.fromBigInt(1n)),
                    [Option.some(Option.none()), Option.none()] as const,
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
      Result.succeed([[Rational.fromBigInt(1n), Rational.fromBigInt(0n)]]),
      Result.fail(Rational.fromBigInt(7n)),
      Result.fail(Rational.fromBigInt(7n)),
      Result.fail(Rational.fromBigInt(7n)),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the channel of the coalgebra of the numbers of three options, which ends with 7 once the first holds none. */
  it('channel', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.fromChannel(
                Channel.concatWith(
                  Channel.map(
                    ResumptionCoalgebra.channel(
                      ResumptionCoalgebra.make({
                        structure: (
                          state: readonly [
                            Option.Option<Rational.Rational>,
                            readonly [
                              Option.Option<Rational.Rational>,
                              Option.Option<Rational.Rational>,
                            ],
                          ],
                        ) =>
                          Option.getOrElse(
                            Option.map(state[0], (number: Rational.Rational) =>
                              Result.succeed({
                                output: number,
                                next: [state[1][0], [state[1][1], state[1][1]] as const] as const,
                              }),
                            ),
                            Function.constant(Result.fail(Rational.fromBigInt(7n))),
                          ),
                      }),
                      [
                        Option.some(Rational.fromBigInt(1n)),
                        [Option.some(Rational.fromBigInt(2n)), Option.none()] as const,
                      ] as const,
                    ),
                    Array.map(Result.succeed),
                  ),
                  (done) => Channel.succeed(Array.of(Result.fail(done))),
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
      Result.succeed([Result.succeed(Rational.fromBigInt(1n))]),
      Result.succeed([
        Result.succeed(Rational.fromBigInt(1n)),
        Result.succeed(Rational.fromBigInt(2n)),
      ]),
      Result.succeed([
        Result.succeed(Rational.fromBigInt(1n)),
        Result.succeed(Rational.fromBigInt(2n)),
        Result.fail(Rational.fromBigInt(7n)),
      ]),
      Result.succeed([
        Result.succeed(Rational.fromBigInt(1n)),
        Result.succeed(Rational.fromBigInt(2n)),
        Result.fail(Rational.fromBigInt(7n)),
      ]),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the channel of the coalgebra whose every step is a computation of the number of the first of three options, which ends with the number of its second step, as the second option holds no option of its own there. */
  it('channelM', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.fromChannel(
                Channel.concatWith(
                  Channel.map(
                    ResumptionCoalgebra.channelEffect(
                      ResumptionCoalgebra.makeEffect({
                        structure: (
                          state: readonly [
                            Option.Option<Rational.Rational>,
                            readonly [
                              Option.Option<Option.Option<Rational.Rational>>,
                              Option.Option<Option.Option<Rational.Rational>>,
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
                              Option.getOrElse(
                                Option.map(state[1][0], (next: Option.Option<Rational.Rational>) =>
                                  Result.succeed({
                                    output: number,
                                    next: [next, [state[1][1], state[1][1]] as const] as const,
                                  }),
                                ),
                                Function.constant(Result.fail(number)),
                              ),
                          ),
                      }),
                      [
                        Option.some(Rational.fromBigInt(1n)),
                        [Option.some(Option.some(Rational.fromBigInt(2n))), Option.none()] as const,
                      ] as const,
                    ),
                    Array.map(Result.succeed),
                  ),
                  (done) => Channel.succeed(Array.of(Result.fail(done))),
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
      Result.succeed([Result.succeed(Rational.fromBigInt(1n))]),
      Result.succeed([
        Result.succeed(Rational.fromBigInt(1n)),
        Result.fail(Rational.fromBigInt(2n)),
      ]),
      Result.succeed([
        Result.succeed(Rational.fromBigInt(1n)),
        Result.fail(Rational.fromBigInt(2n)),
      ]),
      Result.succeed([
        Result.succeed(Rational.fromBigInt(1n)),
        Result.fail(Rational.fromBigInt(2n)),
      ]),
    ];
    expect(actual).toEqual(expected);
  });
});

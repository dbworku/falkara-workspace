// Written by the translator from the vectors of its rules, so every change by hand is lost when the translator runs.
import { describe, expect, it } from '@effect/vitest';
import { Array, Channel, Effect, Exit, Function, Option, Rational, Result, Stream } from 'effect';

describe('Translation', () => {
  /** Checks that `Rational.fromBigInt(n)` is the rational number `n`. */
  it('rationalLiteral', () => {
    const actual = Rational.fromBigInt(7n);
    const expected = Rational.fromBigInt(7n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Rational.negate(x)` is `-x`. */
  it('rationalNegate', () => {
    const actual = Rational.negate(Rational.fromBigInt(3n));
    const expected = Rational.fromBigInt(-3n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Rational.sum(x, y)` is `x + y`. */
  it('rationalAdd', () => {
    const actual = Rational.sum(Rational.fromBigInt(2n), Rational.fromBigInt(3n));
    const expected = Rational.fromBigInt(5n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Rational.subtract(x, y)` is `x - y`. */
  it('rationalSubtract', () => {
    const actual = Rational.subtract(Rational.fromBigInt(2n), Rational.fromBigInt(5n));
    const expected = Rational.fromBigInt(-3n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Rational.multiply(x, y)` is `x * y`. */
  it('rationalMultiply', () => {
    const actual = Rational.multiply(
      Rational.fromBigInt(2n),
      Rational.negate(Rational.fromBigInt(3n)),
    );
    const expected = Rational.fromBigInt(-6n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.map(s, f)` gives `f` of every element of `s`, in order. */
  it('streamMap', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.map(
            Stream.zip(
              Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(2n))), [
                Rational.fromBigInt(1n),
              ]),
              Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                Rational.fromBigInt(5n),
              ]),
            ),
            (value) => value[1],
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(5n), Rational.fromBigInt(3n), Rational.fromBigInt(3n)];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.map(s, f)` gives `f` of every element of the sequence `s`, in order. */
  it('sequenceMap', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.map(
            Stream.prepend(
              Stream.prepend(Stream.empty, [
                [Rational.fromBigInt(3n), Rational.fromBigInt(4n)] as const,
              ]),
              [[Rational.fromBigInt(1n), Rational.fromBigInt(2n)] as const],
            ),
            (value) => value[1],
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(2n), Rational.fromBigInt(4n)];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.zip(s, t)` pairs the elements of `s` and `t`, in order. */
  it('streamZip', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.zip(
            Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(2n))), [
              Rational.fromBigInt(1n),
            ]),
            Stream.forever(Stream.succeed(Rational.fromBigInt(3n))),
          ),
          3,
        ),
      ),
    );
    const expected = [
      [Rational.fromBigInt(1n), Rational.fromBigInt(3n)],
      [Rational.fromBigInt(2n), Rational.fromBigInt(3n)],
      [Rational.fromBigInt(2n), Rational.fromBigInt(3n)],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.prepend(s, [x])` is `x` followed by `s`. */
  it('streamCons', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(2n))), [
            Rational.fromBigInt(1n),
          ]),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(1n), Rational.fromBigInt(2n), Rational.fromBigInt(2n)];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.drop(s, 1)` is `s` after its first element. */
  it('streamTail', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.drop(
            Stream.prepend(
              Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(2n))), [
                Rational.fromBigInt(4n),
              ]),
              [Rational.fromBigInt(1n)],
            ),
            1,
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(4n), Rational.fromBigInt(2n), Rational.fromBigInt(2n)];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.forever(Stream.succeed(x))` repeats `x`. */
  it('streamConst', () => {
    const actual = Effect.runSync(
      Stream.runCollect(Stream.take(Stream.forever(Stream.succeed(Rational.fromBigInt(2n))), 3)),
    );
    const expected = [Rational.fromBigInt(2n), Rational.fromBigInt(2n), Rational.fromBigInt(2n)];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.prepend(s, [x])` is the sequence `x` followed by `s`. */
  it('sequenceCons', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.prepend(Stream.prepend(Stream.empty, [Rational.fromBigInt(2n)]), [
            Rational.fromBigInt(1n),
          ]),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(1n), Rational.fromBigInt(2n)];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Option.map(o, f)` holds `f` of the value of `o`, and none where `o` holds none. */
  it('optionMap', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.unfold(
            Option.some(Rational.fromBigInt(1n)),
            Function.flow(
              (option: Option.Option<Rational.Rational>) =>
                Option.map(option, (number: Rational.Rational) => [number, Option.none()] as const),
              Option.getOrUndefined,
              Effect.succeed,
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(1n)];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.unfold(s, Function.flow(f, Effect.succeed))` gives the first components of the pairs that `f` gives from `s` on, each from the second component of the pair before. */
  it('streamUnfold', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.unfold(
            Rational.fromBigInt(0n),
            Function.flow(
              (number: Rational.Rational) =>
                [
                  Rational.multiply(number, number),
                  Rational.sum(number, Rational.fromBigInt(1n)),
                ] as const,
              Effect.succeed,
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(0n), Rational.fromBigInt(1n), Rational.fromBigInt(4n)];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.unfold(s, Function.flow(f, Effect.succeed))` gives the first components of the pairs that `f` gives from `s` on, each from the second component of the pair before. */
  it('streamUnfold', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.unfold(
            [Rational.fromBigInt(0n), Rational.fromBigInt(1n)] as const,
            Function.flow(([first, second]: readonly [Rational.Rational, Rational.Rational]) => {
              const sum = Rational.sum(first, second);
              return [first, [second, sum] as const] as const;
            }, Effect.succeed),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(0n), Rational.fromBigInt(1n), Rational.fromBigInt(1n)];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.unfold(s, Function.flow(f, Option.getOrUndefined, Effect.succeed))` gives the first components of the pairs that `f` gives from `s` on, each from the second component of the pair before, and ends where `f` gives none. */
  it('sequenceUnfold', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.unfold(
            Option.some(Rational.fromBigInt(1n)),
            Function.flow(
              (option: Option.Option<Rational.Rational>) =>
                Option.map(option, (number: Rational.Rational) => [number, Option.none()] as const),
              Option.getOrUndefined,
              Effect.succeed,
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(1n)];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Result.getSuccess(r)` holds the success of `r`, and none where `r` is a failure. */
  it('sumGetRight', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.unfold(
            Rational.fromBigInt(0n),
            Function.flow(
              (number: Rational.Rational) =>
                Result.getSuccess(
                  Result.succeed([number, Rational.sum(number, Rational.fromBigInt(1n))] as const),
                ),
              Option.getOrUndefined,
              Effect.succeed,
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(0n), Rational.fromBigInt(1n), Rational.fromBigInt(2n)];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.mapAccum(s, () => state, Function.flow(f, ([output, next]) => [next, [output]] as const))` gives the first component of the pair that `f` gives from the state upon every element of `s`, in order, each from the second component of the pair before, from `state` on. */
  it('streamMapAccum', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.mapAccum(
            Stream.prepend(
              Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                Rational.fromBigInt(2n),
              ]),
              [Rational.fromBigInt(1n)],
            ),
            () => Rational.fromBigInt(0n),
            Function.flow(
              (total: Rational.Rational, number: Rational.Rational) =>
                [
                  Rational.subtract(total, number),
                  Rational.sum(total, Rational.multiply(Rational.fromBigInt(2n), number)),
                ] as const,
              ([output, next]) => [next, [output]] as const,
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(-1n), Rational.fromBigInt(0n), Rational.fromBigInt(3n)];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.scan(s, () => state, f)` gives `state` and then the state that `f` gives from the state before upon every element of `s`, in order. */
  it('streamScan', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.scan(
            Stream.prepend(
              Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(3n))), [
                Rational.fromBigInt(2n),
              ]),
              [Rational.fromBigInt(1n)],
            ),
            () => Rational.fromBigInt(1n),
            (total: Rational.Rational, number: Rational.Rational) =>
              Rational.sum(Rational.multiply(total, Rational.fromBigInt(2n)), number),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(1n), Rational.fromBigInt(3n), Rational.fromBigInt(8n)];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Effect.succeed(x)` gives `x` and never fails. */
  it('monadPure', () => {
    const actual = Effect.runSync(Effect.result(Effect.succeed(Rational.fromBigInt(7n))));
    const expected = Result.succeed(Rational.fromBigInt(7n));
    expect(actual).toEqual(expected);
  });

  /** Checks that `Effect.map(e, f)` gives `f` of the value that `e` gives, and fails where `e` fails. */
  it('monadMap', () => {
    const actual = Effect.runSync(
      Effect.result(
        Effect.map(Effect.succeed(Rational.fromBigInt(2n)), (number: Rational.Rational) =>
          Rational.subtract(number, Rational.fromBigInt(3n)),
        ),
      ),
    );
    const expected = Result.succeed(Rational.fromBigInt(-1n));
    expect(actual).toEqual(expected);
  });

  /** Checks that `Effect.map(e, f)` gives `f` of the value that `e` gives, and fails where `e` fails. */
  it('monadMap', () => {
    const actual = Effect.runSync(
      Effect.result(
        Effect.map(Effect.fail(Rational.fromBigInt(4n)), (number: Rational.Rational) =>
          Rational.subtract(number, Rational.fromBigInt(3n)),
        ),
      ),
    );
    const expected = Result.fail(Rational.fromBigInt(4n));
    expect(actual).toEqual(expected);
  });

  /** Checks that `Effect.flatMap(e, f)` runs `e` and then `f` of the value that `e` gives, and fails with the first failure. */
  it('monadBind', () => {
    const actual = Effect.runSync(
      Effect.result(
        Effect.flatMap(Effect.succeed(Rational.fromBigInt(2n)), (number: Rational.Rational) =>
          Effect.map(
            Effect.succeed(Rational.sum(number, Rational.fromBigInt(3n))),
            (other: Rational.Rational) => Rational.subtract(number, other),
          ),
        ),
      ),
    );
    const expected = Result.succeed(Rational.fromBigInt(-3n));
    expect(actual).toEqual(expected);
  });

  /** Checks that `Effect.flatMap(e, f)` runs `e` and then `f` of the value that `e` gives, and fails with the first failure. */
  it('monadBind', () => {
    const actual = Effect.runSync(
      Effect.result(
        Effect.flatMap(Effect.fail(Rational.fromBigInt(1n)), (number: Rational.Rational) =>
          Effect.fail(Rational.sum(number, Rational.fromBigInt(1n))),
        ),
      ),
    );
    const expected = Result.fail(Rational.fromBigInt(1n));
    expect(actual).toEqual(expected);
  });

  /** Checks that `Effect.flatMap(e, f)` runs `e` and then `f` of the value that `e` gives, and fails with the first failure. */
  it('monadBind', () => {
    const actual = Effect.runSync(
      Effect.result(
        Effect.flatMap(Effect.succeed(Rational.fromBigInt(1n)), (number: Rational.Rational) =>
          Effect.fail(Rational.sum(number, Rational.fromBigInt(1n))),
        ),
      ),
    );
    const expected = Result.fail(Rational.fromBigInt(2n));
    expect(actual).toEqual(expected);
  });

  /** Checks that `Effect.fail(x)` fails with `x`. */
  it('computationFail', () => {
    const actual = Effect.runSync(
      Effect.result(
        Effect.flatMap(Effect.succeed(Rational.fromBigInt(1n)), (number: Rational.Rational) =>
          Effect.fail(Rational.sum(number, Rational.fromBigInt(1n))),
        ),
      ),
    );
    const expected = Result.fail(Rational.fromBigInt(2n));
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.unfold(s, f)` gives the first components of the pairs that the effects of `f` give from `s` on, each from the second component of the pair before, running an effect of `f` for every element in order, and fails where an effect fails. */
  it('monadicStreamUnfold', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.unfold(
                [
                  Option.some(Rational.fromBigInt(1n)),
                  Option.some(Rational.fromBigInt(2n)),
                ] as const,
                ([current, following]: readonly [
                  Option.Option<Rational.Rational>,
                  Option.Option<Rational.Rational>,
                ]) =>
                  Effect.map(
                    Option.getOrElse(
                      Option.map(current, (number: Rational.Rational) => Effect.succeed(number)),
                      () => Effect.fail(Rational.fromBigInt(7n)),
                    ),
                    (number: Rational.Rational) =>
                      [number, [following, Option.none()] as const] as const,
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
      Result.fail(Rational.fromBigInt(7n)),
      Result.fail(Rational.fromBigInt(7n)),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.unfold(s, Function.flow(f, Effect.map(Option.getOrUndefined)))` gives the first components of the pairs that the effects of `f` give from `s` on, each from the second component of the pair before, running an effect of `f` for every element in order, ends where an effect gives none, and fails where an effect fails. */
  it('monadicStreamUnfoldOption', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.unfold(
                Option.some(Rational.fromBigInt(1n)),
                Function.flow(
                  (option: Option.Option<Rational.Rational>) =>
                    Effect.succeed(
                      Option.map(
                        option,
                        (number: Rational.Rational) => [number, Option.none()] as const,
                      ),
                    ),
                  Effect.map(Option.getOrUndefined),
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
      Result.succeed([Rational.fromBigInt(1n)]),
      Result.succeed([Rational.fromBigInt(1n)]),
      Result.succeed([Rational.fromBigInt(1n)]),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.unfold(s, Function.flow(f, Effect.map(Option.getOrUndefined)))` gives the first components of the pairs that the effects of `f` give from `s` on, each from the second component of the pair before, running an effect of `f` for every element in order, ends where an effect gives none, and fails where an effect fails. */
  it('monadicStreamUnfoldOption', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.unfold(
                [
                  Option.some(Rational.fromBigInt(1n)),
                  Option.some(Rational.fromBigInt(2n)),
                ] as const,
                Function.flow(
                  ([current, following]: readonly [
                    Option.Option<Rational.Rational>,
                    Option.Option<Rational.Rational>,
                  ]) =>
                    Effect.map(
                      Option.getOrElse(
                        Option.map(current, (number: Rational.Rational) => Effect.succeed(number)),
                        () => Effect.fail(Rational.fromBigInt(7n)),
                      ),
                      (number: Rational.Rational) =>
                        Option.some([number, [following, Option.none()] as const] as const),
                    ),
                  Effect.map(Option.getOrUndefined),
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
      Result.fail(Rational.fromBigInt(7n)),
      Result.fail(Rational.fromBigInt(7n)),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.mapAccumEffect(s, () => state, Function.flow(f, Effect.map(([output, next]) => [next, [output]] as const)))` gives the first component of the pair that the effect of `f` gives from the state upon every element of `s`, in order, each from the second component of the pair before, from `state` on, running an effect of `f` for every element, and fails where an effect or `s` fails. */
  it('monadicStreamMapAccum', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.mapAccumEffect(
                Stream.prepend(
                  Stream.prepend(Stream.forever(Stream.succeed(Option.none())), [
                    Option.some(Rational.fromBigInt(2n)),
                  ]),
                  [Option.some(Rational.fromBigInt(1n))],
                ),
                () => Rational.fromBigInt(0n),
                Function.flow(
                  (total: Rational.Rational, input: Option.Option<Rational.Rational>) =>
                    Effect.map(
                      Option.getOrElse(
                        Option.map(input, (number: Rational.Rational) => Effect.succeed(number)),
                        () => Effect.fail(total),
                      ),
                      (number: Rational.Rational) =>
                        [
                          Rational.subtract(total, number),
                          Rational.sum(total, Rational.multiply(Rational.fromBigInt(2n), number)),
                        ] as const,
                    ),
                  Effect.map(([output, next]) => [next, [output]] as const),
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

  /** Checks that `Stream.scanEffect(s, () => state, f)` gives `state` and then the state that the effect of `f` gives from the state before upon every element of `s`, in order, running an effect of `f` for every element after the first, and fails where an effect or `s` fails. */
  it('monadicStreamScan', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.scanEffect(
                Stream.prepend(
                  Stream.prepend(Stream.forever(Stream.succeed(Option.none())), [
                    Option.some(Rational.fromBigInt(2n)),
                  ]),
                  [Option.some(Rational.fromBigInt(1n))],
                ),
                () => Rational.fromBigInt(1n),
                (total: Rational.Rational, input: Option.Option<Rational.Rational>) =>
                  Effect.map(
                    Option.getOrElse(
                      Option.map(input, (number: Rational.Rational) => Effect.succeed(number)),
                      () => Effect.fail(total),
                    ),
                    (number: Rational.Rational) =>
                      Rational.sum(Rational.multiply(total, Rational.fromBigInt(2n)), number),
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
      Result.succeed([Rational.fromBigInt(1n), Rational.fromBigInt(3n)]),
      Result.succeed([Rational.fromBigInt(1n), Rational.fromBigInt(3n), Rational.fromBigInt(8n)]),
      Result.fail(Rational.fromBigInt(8n)),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.map(s, f)` gives `f` of every element of the stream of effects `s`, in order, and fails where `s` fails. */
  it('monadicStreamMap', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.map(
                Stream.scanEffect(
                  Stream.prepend(
                    Stream.prepend(Stream.forever(Stream.succeed(Option.none())), [
                      Option.some(Rational.fromBigInt(2n)),
                    ]),
                    [Option.some(Rational.fromBigInt(1n))],
                  ),
                  () => Rational.fromBigInt(1n),
                  (total: Rational.Rational, input: Option.Option<Rational.Rational>) =>
                    Effect.map(
                      Option.getOrElse(
                        Option.map(input, (number: Rational.Rational) => Effect.succeed(number)),
                        () => Effect.fail(total),
                      ),
                      (number: Rational.Rational) =>
                        Rational.sum(Rational.multiply(total, Rational.fromBigInt(2n)), number),
                    ),
                ),
                (number: Rational.Rational) => Rational.subtract(number, Rational.fromBigInt(1n)),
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
      Result.succeed([Rational.fromBigInt(0n), Rational.fromBigInt(2n)]),
      Result.succeed([Rational.fromBigInt(0n), Rational.fromBigInt(2n), Rational.fromBigInt(7n)]),
      Result.fail(Rational.fromBigInt(8n)),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Option.getOrElse(o, () => x)` is the value of `o`, and `x` where `o` holds none. */
  it('optionGetD', () => {
    const actual = Option.getOrElse(Option.some(Rational.fromBigInt(1n)), () =>
      Rational.fromBigInt(2n),
    );
    const expected = Rational.fromBigInt(1n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Option.getOrElse(o, () => x)` is the value of `o`, and `x` where `o` holds none. */
  it('optionGetD', () => {
    const actual = Option.getOrElse(Option.none(), () => Rational.fromBigInt(2n));
    const expected = Rational.fromBigInt(2n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Result.map(r, f)` holds `f` of the success of `r`, and the failure of `r` where `r` fails. */
  it('sumMap', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.unfold(
            Rational.fromBigInt(0n),
            Function.flow(
              (number: Rational.Rational) =>
                Result.getSuccess(
                  Result.map(
                    Result.succeed(number),
                    (other: Rational.Rational) =>
                      [
                        Rational.multiply(other, Rational.fromBigInt(2n)),
                        Rational.sum(other, Rational.fromBigInt(1n)),
                      ] as const,
                  ),
                ),
              Option.getOrUndefined,
              Effect.succeed,
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(0n), Rational.fromBigInt(2n), Rational.fromBigInt(4n)];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Result.map(r, f)` holds `f` of the success of `r`, and the failure of `r` where `r` fails. */
  it('sumMap', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.unfold(
            Result.succeed(Rational.fromBigInt(0n)),
            Function.flow(
              (state: Result.Result<Rational.Rational, Rational.Rational>) =>
                Result.getSuccess(
                  Result.map(
                    state,
                    (number: Rational.Rational) => [number, Result.fail(number)] as const,
                  ),
                ),
              Option.getOrUndefined,
              Effect.succeed,
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(0n)];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Channel.flattenTake(Channel.flattenArray(Stream.toChannel(Stream.paginate(s, Function.flow(f, (step) => [[Result.match(step, { onFailure: Exit.succeed, onSuccess: (pair) => Array.of(pair[0]) })], Option.map(Result.getSuccess(step), (pair) => pair[1])] as const, Effect.succeed)))))` emits the first components of the pairs that `f` gives from `s` on, each from the second component of the pair before, one for every pull, and ends with the failure of the result that `f` gives where it gives one. */
  it('resumptionUnfold', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.fromChannel(
                Channel.concatWith(
                  Channel.map(
                    Channel.flattenTake(
                      Channel.flattenArray(
                        Stream.toChannel(
                          Stream.paginate(
                            [
                              Option.some(Rational.fromBigInt(1n)),
                              Option.some(Rational.fromBigInt(2n)),
                            ] as const,
                            Function.flow(
                              ([current, following]: readonly [
                                Option.Option<Rational.Rational>,
                                Option.Option<Rational.Rational>,
                              ]) =>
                                Option.getOrElse(
                                  Option.map(current, (number: Rational.Rational) =>
                                    Result.succeed([
                                      number,
                                      [following, Option.none()] as const,
                                    ] as const),
                                  ),
                                  () => Result.fail(Rational.fromBigInt(7n)),
                                ),
                              (step) =>
                                [
                                  [
                                    Result.match(step, {
                                      onFailure: Exit.succeed,
                                      onSuccess: (pair) => Array.of(pair[0]),
                                    }),
                                  ],
                                  Option.map(Result.getSuccess(step), (pair) => pair[1]),
                                ] as const,
                              Effect.succeed,
                            ),
                          ),
                        ),
                      ),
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

  /** Checks that `Channel.flattenTake(Channel.flattenArray(Stream.toChannel(Stream.paginate(s, Function.flow(f, Effect.map((step) => [[Result.match(step, { onFailure: Exit.succeed, onSuccess: (pair) => Array.of(pair[0]) })], Option.map(Result.getSuccess(step), (pair) => pair[1])] as const))))))` emits the first components of the pairs that the effects of `f` give from `s` on, each from the second component of the pair before, running an effect of `f` for every pull in order, ends with the failure of the result that an effect gives where it gives one, without a further effect, and fails where an effect fails. */
  it('monadicResumptionUnfold', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.fromChannel(
                Channel.concatWith(
                  Channel.map(
                    Channel.flattenTake(
                      Channel.flattenArray(
                        Stream.toChannel(
                          Stream.paginate(
                            [
                              Option.some(Rational.fromBigInt(1n)),
                              Option.some(Option.some(Rational.fromBigInt(2n))),
                            ] as const,
                            Function.flow(
                              ([current, following]: readonly [
                                Option.Option<Rational.Rational>,
                                Option.Option<Option.Option<Rational.Rational>>,
                              ]) =>
                                Effect.map(
                                  Option.getOrElse(
                                    Option.map(current, (number: Rational.Rational) =>
                                      Effect.succeed(number),
                                    ),
                                    () => Effect.fail(Rational.fromBigInt(7n)),
                                  ),
                                  (number: Rational.Rational) =>
                                    Option.getOrElse(
                                      Option.map(
                                        following,
                                        (next: Option.Option<Rational.Rational>) =>
                                          Result.succeed([
                                            number,
                                            [next, Option.none()] as const,
                                          ] as const),
                                      ),
                                      () => Result.fail(number),
                                    ),
                                ),
                              Effect.map(
                                (step) =>
                                  [
                                    [
                                      Result.match(step, {
                                        onFailure: Exit.succeed,
                                        onSuccess: (pair) => Array.of(pair[0]),
                                      }),
                                    ],
                                    Option.map(Result.getSuccess(step), (pair) => pair[1]),
                                  ] as const,
                              ),
                            ),
                          ),
                        ),
                      ),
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

  /** Checks that `Channel.flattenTake(Channel.flattenArray(Stream.toChannel(Stream.paginate(s, Function.flow(f, Effect.map((step) => [[Result.match(step, { onFailure: Exit.succeed, onSuccess: (pair) => Array.of(pair[0]) })], Option.map(Result.getSuccess(step), (pair) => pair[1])] as const))))))` emits the first components of the pairs that the effects of `f` give from `s` on, each from the second component of the pair before, running an effect of `f` for every pull in order, ends with the failure of the result that an effect gives where it gives one, without a further effect, and fails where an effect fails. */
  it('monadicResumptionUnfold', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.fromChannel(
                Channel.concatWith(
                  Channel.map(
                    Channel.flattenTake(
                      Channel.flattenArray(
                        Stream.toChannel(
                          Stream.paginate(
                            [
                              Option.some(Rational.fromBigInt(1n)),
                              Option.some(Option.none()),
                            ] as const,
                            Function.flow(
                              ([current, following]: readonly [
                                Option.Option<Rational.Rational>,
                                Option.Option<Option.Option<Rational.Rational>>,
                              ]) =>
                                Effect.map(
                                  Option.getOrElse(
                                    Option.map(current, (number: Rational.Rational) =>
                                      Effect.succeed(number),
                                    ),
                                    () => Effect.fail(Rational.fromBigInt(7n)),
                                  ),
                                  (number: Rational.Rational) =>
                                    Option.getOrElse(
                                      Option.map(
                                        following,
                                        (next: Option.Option<Rational.Rational>) =>
                                          Result.succeed([
                                            number,
                                            [next, Option.none()] as const,
                                          ] as const),
                                      ),
                                      () => Result.fail(number),
                                    ),
                                ),
                              Effect.map(
                                (step) =>
                                  [
                                    [
                                      Result.match(step, {
                                        onFailure: Exit.succeed,
                                        onSuccess: (pair) => Array.of(pair[0]),
                                      }),
                                    ],
                                    Option.map(Result.getSuccess(step), (pair) => pair[1]),
                                  ] as const,
                              ),
                            ),
                          ),
                        ),
                      ),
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
      Result.fail(Rational.fromBigInt(7n)),
      Result.fail(Rational.fromBigInt(7n)),
      Result.fail(Rational.fromBigInt(7n)),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Rational.divide(x, y)` holds `x / y`, and none where `y` is 0. */
  it('rationalDivide', () => {
    const actual = Option.getOrElse(
      Rational.divide(Rational.fromBigInt(4n), Rational.negate(Rational.fromBigInt(6n))),
      () => Rational.fromBigInt(7n),
    );
    const expected = Rational.makeUnsafe(-2n, 3n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Rational.divide(x, y)` holds `x / y`, and none where `y` is 0. */
  it('rationalDivide', () => {
    const actual = Option.getOrElse(
      Rational.divide(Rational.fromBigInt(4n), Rational.fromBigInt(0n)),
      () => Rational.fromBigInt(7n),
    );
    const expected = Rational.fromBigInt(7n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Option.getOrElse(Rational.divide(x, y), () => Rational.fromBigInt(0n))` is `x / y`, and 0 where `y` is 0. */
  it('rationalQuotient', () => {
    const actual = Option.getOrElse(
      Rational.divide(Rational.fromBigInt(4n), Rational.negate(Rational.fromBigInt(6n))),
      () => Rational.fromBigInt(0n),
    );
    const expected = Rational.makeUnsafe(-2n, 3n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Option.getOrElse(Rational.divide(x, y), () => Rational.fromBigInt(0n))` is `x / y`, and 0 where `y` is 0. */
  it('rationalQuotient', () => {
    const actual = Option.getOrElse(
      Rational.divide(Rational.fromBigInt(4n), Rational.fromBigInt(0n)),
      () => Rational.fromBigInt(0n),
    );
    const expected = Rational.fromBigInt(0n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Rational.min(x, y)` is the lesser of `x` and `y`. */
  it('rationalMinimum', () => {
    const actual = Rational.min(Rational.fromBigInt(2n), Rational.negate(Rational.fromBigInt(3n)));
    const expected = Rational.fromBigInt(-3n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Rational.min(x, y)` is the lesser of `x` and `y`. */
  it('rationalMinimum', () => {
    const actual = Rational.min(
      Option.getOrElse(Rational.divide(Rational.fromBigInt(1n), Rational.fromBigInt(2n)), () =>
        Rational.fromBigInt(0n),
      ),
      Option.getOrElse(Rational.divide(Rational.fromBigInt(2n), Rational.fromBigInt(3n)), () =>
        Rational.fromBigInt(0n),
      ),
    );
    const expected = Rational.makeUnsafe(1n, 2n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Rational.max(x, y)` is the greater of `x` and `y`. */
  it('rationalMaximum', () => {
    const actual = Rational.max(Rational.fromBigInt(2n), Rational.negate(Rational.fromBigInt(3n)));
    const expected = Rational.fromBigInt(2n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Rational.max(x, y)` is the greater of `x` and `y`. */
  it('rationalMaximum', () => {
    const actual = Rational.max(
      Option.getOrElse(Rational.divide(Rational.fromBigInt(1n), Rational.fromBigInt(2n)), () =>
        Rational.fromBigInt(0n),
      ),
      Option.getOrElse(Rational.divide(Rational.fromBigInt(2n), Rational.fromBigInt(3n)), () =>
        Rational.fromBigInt(0n),
      ),
    );
    const expected = Rational.makeUnsafe(2n, 3n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Rational.isLessThan(x, y)` holds where `x` is less than `y`. */
  it('rationalLessThan', () => {
    const actual = [Rational.fromBigInt(1n), Rational.fromBigInt(2n), Rational.fromBigInt(3n)].map(
      (x: Rational.Rational) => Rational.isLessThan(x, Rational.fromBigInt(2n)),
    );
    const expected = [true, false, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Rational.isLessThanOrEqualTo(x, y)` holds where `x` is at most `y`. */
  it('rationalLessEqual', () => {
    const actual = [Rational.fromBigInt(1n), Rational.fromBigInt(2n), Rational.fromBigInt(3n)].map(
      (x: Rational.Rational) => Rational.isLessThanOrEqualTo(x, Rational.fromBigInt(2n)),
    );
    const expected = [true, true, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Rational.equals(x, y)` holds where `x` and `y` are equal. */
  it('rationalEquals', () => {
    const actual = [Rational.fromBigInt(1n), Rational.fromBigInt(2n), Rational.fromBigInt(3n)].map(
      (x: Rational.Rational) => Rational.equals(x, Rational.fromBigInt(2n)),
    );
    const expected = [false, true, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a || b` holds where either holds. */
  it('booleanOr', () => {
    const actual = [
      [false, false] as const,
      [false, true] as const,
      [true, false] as const,
      [true, true] as const,
    ].map(([a, b]: readonly [boolean, boolean]) => a || b);
    const expected = [false, true, true, true];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a || b` holds where either holds. */
  it('booleanOr', () => {
    const actual = [
      [false, false] as const,
      [false, true] as const,
      [true, false] as const,
      [true, true] as const,
    ].map(([first, second]: readonly [boolean, boolean]) => first || second);
    const expected = [false, true, true, true];
    expect(actual).toEqual(expected);
  });

  /** Checks that `c ? a : b` is `a` where `c` holds and `b` where it does not. */
  it('booleanCond', () => {
    const actual = [true, false].map((c: boolean) =>
      c ? Rational.fromBigInt(1n) : Rational.fromBigInt(2n),
    );
    const expected = [Rational.fromBigInt(1n), Rational.fromBigInt(2n)];
    expect(actual).toEqual(expected);
  });

  /** Checks that `c ? a : b` is `a` where `c` holds and `b` where it does not. */
  it('booleanCond', () => {
    const actual = [1, 4].map((number: number) =>
      number < 3 ? (number <= 3 ? 3 - number : 0) : 3 <= number ? number - 3 : 0,
    );
    const expected = [2, 1];
    expect(actual).toEqual(expected);
  });

  /** Checks that `c ? a : b` is `a` where `c` holds and `b` where it does not. */
  it('booleanCond', () => {
    const actual = [1, 4].map((number: number) =>
      number < 3 ? (number <= 3 ? 3 - number : 0) : 3 <= number ? number - 3 : 0,
    );
    const expected = [2, 1];
    expect(actual).toEqual(expected);
  });

  /** Checks that `c ? a : b` is `a` where `c` holds and `b` where it does not. */
  it('booleanCond', () => {
    const actual = [0, 1, 2, 5].map((number: number) =>
      number === 0 ? 7 : number === 1 ? 8 : number + 1,
    );
    const expected = [7, 8, 3, 6];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Option.zipWith(a, b, f)` holds `f` of the values of `a` and `b`, and none where either holds none. */
  it('optionMap₂', () => {
    const actual = Option.getOrElse(
      Option.zipWith(
        Option.some(Rational.fromBigInt(5n)),
        Option.some(Rational.fromBigInt(2n)),
        (first: Rational.Rational, second: Rational.Rational) => Rational.subtract(first, second),
      ),
      () => Rational.fromBigInt(7n),
    );
    const expected = Rational.fromBigInt(3n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Option.zipWith(a, b, f)` holds `f` of the values of `a` and `b`, and none where either holds none. */
  it('optionMap₂', () => {
    const actual = Option.getOrElse(
      Option.zipWith(
        Option.none(),
        Option.some(Rational.fromBigInt(2n)),
        (first: Rational.Rational, second: Rational.Rational) => Rational.subtract(first, second),
      ),
      () => Rational.fromBigInt(7n),
    );
    const expected = Rational.fromBigInt(7n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Option.zipWith(a, b, f)` holds `f` of the values of `a` and `b`, and none where either holds none. */
  it('optionMap₂', () => {
    const actual = Option.getOrElse(
      Option.zipWith(
        Option.some(Rational.fromBigInt(5n)),
        Option.none(),
        (first: Rational.Rational, second: Rational.Rational) => Rational.subtract(first, second),
      ),
      () => Rational.fromBigInt(7n),
    );
    const expected = Rational.fromBigInt(7n);
    expect(actual).toEqual(expected);
  });

  /** Checks that `Effect.zipWith(a, b, f)` runs `a` and then `b`, gives `f` of their values, and fails with the first failure. */
  it('monadMap₂', () => {
    const actual = Effect.runSync(
      Effect.result(
        Effect.zipWith(
          Effect.succeed(Rational.fromBigInt(2n)),
          Effect.succeed(Rational.fromBigInt(5n)),
          (first: Rational.Rational, second: Rational.Rational) => Rational.subtract(first, second),
        ),
      ),
    );
    const expected = Result.succeed(Rational.fromBigInt(-3n));
    expect(actual).toEqual(expected);
  });

  /** Checks that `Effect.zipWith(a, b, f)` runs `a` and then `b`, gives `f` of their values, and fails with the first failure. */
  it('monadMap₂', () => {
    const actual = Effect.runSync(
      Effect.result(
        Effect.zipWith(
          Effect.fail(Rational.fromBigInt(1n)),
          Effect.fail(Rational.fromBigInt(2n)),
          (first: Rational.Rational, second: Rational.Rational) => Rational.subtract(first, second),
        ),
      ),
    );
    const expected = Result.fail(Rational.fromBigInt(1n));
    expect(actual).toEqual(expected);
  });

  /** Checks that `Effect.zipWith(a, b, f)` runs `a` and then `b`, gives `f` of their values, and fails with the first failure. */
  it('monadMap₂', () => {
    const actual = Effect.runSync(
      Effect.result(
        Effect.zipWith(
          Effect.succeed(Rational.fromBigInt(2n)),
          Effect.fail(Rational.fromBigInt(3n)),
          (first: Rational.Rational, second: Rational.Rational) => Rational.subtract(first, second),
        ),
      ),
    );
    const expected = Result.fail(Rational.fromBigInt(3n));
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.fromChannel(c)` gives the outputs of the channel `c`, in order, and ends where `c` ends, without its result. */
  it('resumptionOutputs', () => {
    const actual = Effect.runSync(
      Stream.runCollect(
        Stream.take(
          Stream.fromChannel(
            Channel.flattenTake(
              Channel.flattenArray(
                Stream.toChannel(
                  Stream.paginate(
                    [
                      Option.some(Rational.fromBigInt(1n)),
                      Option.some(Rational.fromBigInt(2n)),
                    ] as const,
                    Function.flow(
                      ([current, following]: readonly [
                        Option.Option<Rational.Rational>,
                        Option.Option<Rational.Rational>,
                      ]) =>
                        Option.getOrElse(
                          Option.map(current, (number: Rational.Rational) =>
                            Result.succeed([number, [following, Option.none()] as const] as const),
                          ),
                          () => Result.fail(Rational.fromBigInt(7n)),
                        ),
                      (step) =>
                        [
                          [
                            Result.match(step, {
                              onFailure: Exit.succeed,
                              onSuccess: (pair) => Array.of(pair[0]),
                            }),
                          ],
                          Option.map(Result.getSuccess(step), (pair) => pair[1]),
                        ] as const,
                      Effect.succeed,
                    ),
                  ),
                ),
              ),
            ),
          ),
          3,
        ),
      ),
    );
    const expected = [Rational.fromBigInt(1n), Rational.fromBigInt(2n)];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.fromChannel(c)` gives the outputs of the channel `c`, in order, and ends where `c` ends, without its result. */
  it('monadicResumptionOutputs', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.fromChannel(
                Channel.flattenTake(
                  Channel.flattenArray(
                    Stream.toChannel(
                      Stream.paginate(
                        [
                          Option.some(Rational.fromBigInt(1n)),
                          Option.some(Option.some(Rational.fromBigInt(2n))),
                        ] as const,
                        Function.flow(
                          ([current, following]: readonly [
                            Option.Option<Rational.Rational>,
                            Option.Option<Option.Option<Rational.Rational>>,
                          ]) =>
                            Effect.map(
                              Option.getOrElse(
                                Option.map(current, (number: Rational.Rational) =>
                                  Effect.succeed(number),
                                ),
                                () => Effect.fail(Rational.fromBigInt(7n)),
                              ),
                              (number: Rational.Rational) =>
                                Option.getOrElse(
                                  Option.map(following, (next: Option.Option<Rational.Rational>) =>
                                    Result.succeed([
                                      number,
                                      [next, Option.none()] as const,
                                    ] as const),
                                  ),
                                  () => Result.fail(number),
                                ),
                            ),
                          Effect.map(
                            (step) =>
                              [
                                [
                                  Result.match(step, {
                                    onFailure: Exit.succeed,
                                    onSuccess: (pair) => Array.of(pair[0]),
                                  }),
                                ],
                                Option.map(Result.getSuccess(step), (pair) => pair[1]),
                              ] as const,
                          ),
                        ),
                      ),
                    ),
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
      Result.succeed([Rational.fromBigInt(1n)]),
      Result.succeed([Rational.fromBigInt(1n)]),
      Result.succeed([Rational.fromBigInt(1n)]),
      Result.succeed([Rational.fromBigInt(1n)]),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Stream.fromChannel(c)` gives the outputs of the channel `c`, in order, and ends where `c` ends, without its result. */
  it('monadicResumptionOutputs', () => {
    const actual = [0, 1, 2, 3, 4].map((count) =>
      Effect.runSync(
        Effect.result(
          Stream.runCollect(
            Stream.take(
              Stream.fromChannel(
                Channel.flattenTake(
                  Channel.flattenArray(
                    Stream.toChannel(
                      Stream.paginate(
                        [Option.some(Rational.fromBigInt(1n)), Option.some(Option.none())] as const,
                        Function.flow(
                          ([current, following]: readonly [
                            Option.Option<Rational.Rational>,
                            Option.Option<Option.Option<Rational.Rational>>,
                          ]) =>
                            Effect.map(
                              Option.getOrElse(
                                Option.map(current, (number: Rational.Rational) =>
                                  Effect.succeed(number),
                                ),
                                () => Effect.fail(Rational.fromBigInt(7n)),
                              ),
                              (number: Rational.Rational) =>
                                Option.getOrElse(
                                  Option.map(following, (next: Option.Option<Rational.Rational>) =>
                                    Result.succeed([
                                      number,
                                      [next, Option.none()] as const,
                                    ] as const),
                                  ),
                                  () => Result.fail(number),
                                ),
                            ),
                          Effect.map(
                            (step) =>
                              [
                                [
                                  Result.match(step, {
                                    onFailure: Exit.succeed,
                                    onSuccess: (pair) => Array.of(pair[0]),
                                  }),
                                ],
                                Option.map(Result.getSuccess(step), (pair) => pair[1]),
                              ] as const,
                          ),
                        ),
                      ),
                    ),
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
      Result.succeed([Rational.fromBigInt(1n)]),
      Result.fail(Rational.fromBigInt(7n)),
      Result.fail(Rational.fromBigInt(7n)),
      Result.fail(Rational.fromBigInt(7n)),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `globalThis.Array.from(s)` gives the characters of a well-formed string `s`, one for every code point. */
  it('stringCharacters', () => {
    const actual = globalThis.Array.from('a😀.');
    const expected = ['a', '😀', '.'];
    expect(actual).toEqual(expected);
  });

  /** Checks that `cs.join('')` is the string of the characters `cs`. */
  it('stringOfCharacters', () => {
    const actual = ['C', '😀'].join('');
    const expected = 'C😀';
    expect(actual).toEqual(expected);
  });

  /** Checks that `xs.length` is the number of the elements of `xs`. */
  it('arrayLength', () => {
    const actual = globalThis.Array.from('a😀').length;
    const expected = 2;
    expect(actual).toEqual(expected);
  });

  /** Checks that `a <= b` holds where `a` is at most `b`. */
  it('naturalLessEqual', () => {
    const actual = [2, 3].map((number: number) => number <= 2);
    const expected = [true, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a && b` holds where both hold. */
  it('booleanAnd', () => {
    const actual = [[true, false] as const, [true, true] as const, [false, true] as const].map(
      ([first, second]: readonly [boolean, boolean]) => first && second,
    );
    const expected = [false, true, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a && b` holds where both hold. */
  it('booleanAnd', () => {
    const actual = [
      [false, false] as const,
      [false, true] as const,
      [true, false] as const,
      [true, true] as const,
    ].map(([first, second]: readonly [boolean, boolean]) => first && second);
    const expected = [false, false, false, true];
    expect(actual).toEqual(expected);
  });

  /** Checks that `!a` holds where `a` does not. */
  it('booleanNot', () => {
    const actual = [true, false].map((value: boolean) => !value);
    const expected = [false, true];
    expect(actual).toEqual(expected);
  });

  /** Checks that `!a` holds where `a` does not. */
  it('booleanNot', () => {
    const actual = [true, false].map((value: boolean) => !value);
    const expected = [false, true];
    expect(actual).toEqual(expected);
  });

  /** Checks that `!a || b` holds where `a` implies `b`. */
  it('booleanImplies', () => {
    const actual = [
      [false, false] as const,
      [false, true] as const,
      [true, false] as const,
      [true, true] as const,
    ].map(([first, second]: readonly [boolean, boolean]) => !first || second);
    const expected = [true, true, false, true];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a !== b` holds where exactly one of the booleans `a` and `b` holds. */
  it('booleanExclusiveOr', () => {
    const actual = [
      [false, false] as const,
      [false, true] as const,
      [true, false] as const,
      [true, true] as const,
    ].map(([first, second]: readonly [boolean, boolean]) => first !== second);
    const expected = [false, true, true, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a === b` holds where the booleans `a` and `b` both hold or neither does. */
  it('booleanEquivalent', () => {
    const actual = [
      [false, false] as const,
      [false, true] as const,
      [true, false] as const,
      [true, true] as const,
    ].map(([first, second]: readonly [boolean, boolean]) => first === second);
    const expected = [true, false, false, true];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a && !b` holds where `a` holds and `b` does not. */
  it('booleanDifference', () => {
    const actual = [
      [false, false] as const,
      [false, true] as const,
      [true, false] as const,
      [true, true] as const,
    ].map(([first, second]: readonly [boolean, boolean]) => first && !second);
    const expected = [false, false, true, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `xs.every(p)` holds where `p` holds of every element of `xs`. */
  it('arrayEvery', () => {
    const actual = [['a', 'b'], ['a', '.'], []].map((characters: ReadonlyArray<string>) =>
      characters.every((character: string) => character !== '.'),
    );
    const expected = [true, false, true];
    expect(actual).toEqual(expected);
  });

  /** Checks that `xs.includes(x)` holds where `x` is an element of `xs`. */
  it('arrayContains', () => {
    const actual = ['NUL', 'nul'].map((name: string) => ['CON', 'NUL'].includes(name));
    const expected = [true, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `xs.includes(x)` holds where `x` is an element of `xs`. */
  it('arrayContains', () => {
    const actual = globalThis.Array.from('bc').map((character: string) =>
      ['a', 'b'].includes(character),
    );
    const expected = [true, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `xs.includes(x)` holds where `x` is an element of `xs`. */
  it('arrayContains', () => {
    const actual = [2, 3].map((number: number) => [1, 2].includes(number));
    const expected = [true, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `xs.includes(x)` holds where `x` is an element of `xs`. */
  it('arrayContains', () => {
    const actual = [true, false].map((value: boolean) => [true].includes(value));
    const expected = [true, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Array.head(xs)` holds the first element of `xs`, and none where `xs` is empty. */
  it('arrayHead', () => {
    const actual = [['-', 'a'], ['a', '-'], []].map((characters: ReadonlyArray<string>) =>
      Option.exists(Array.head(characters), (character: string) => character === '-'),
    );
    const expected = [true, false, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Array.last(xs)` holds the last element of `xs`, and none where `xs` is empty. */
  it('arrayLast', () => {
    const actual = [['-', 'a'], ['a', '-'], []].map((characters: ReadonlyArray<string>) =>
      Option.exists(Array.last(characters), (character: string) => character === '-'),
    );
    const expected = [false, true, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Option.exists(o, p)` holds where `o` holds a value of which `p` holds. */
  it('optionAny', () => {
    const actual = [['-', 'a'], ['a', '-'], []].map((characters: ReadonlyArray<string>) =>
      Option.exists(Array.head(characters), (character: string) => character === '-'),
    );
    const expected = [true, false, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Option.exists(o, p)` holds where `o` holds a value of which `p` holds. */
  it('optionAny', () => {
    const actual = [['-', 'a'], ['a', '-'], []].map((characters: ReadonlyArray<string>) =>
      Option.exists(Array.last(characters), (character: string) => character === '-'),
    );
    const expected = [false, true, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `(<A>(values: ReadonlyArray<A>, predicate: (value: A) => boolean) => values.every(predicate) ? values : values.slice(0, values.findIndex((value) => !predicate(value))))(xs, p)` gives the elements of `xs` before the first of which `p` does not hold. */
  it('arrayTakeWhile', () => {
    const actual = (<A>(values: ReadonlyArray<A>, predicate: (value: A) => boolean) =>
      values.every(predicate)
        ? values
        : values.slice(
            0,
            values.findIndex((value) => !predicate(value)),
          ))(globalThis.Array.from('a.b.c'), (character: string) => character !== '.');
    const expected = ['a'];
    expect(actual).toEqual(expected);
  });

  /** Checks that `xs.map(f)` gives `f` of every element of `xs`, in order. */
  it('arrayMap', () => {
    const actual = ['a', 'z', 'A', 'ı', 'ß', '{', '`'].map((character: string) =>
      'a' <= character && character <= 'z' ? character.toUpperCase() : character,
    );
    const expected = ['A', 'Z', 'A', 'ı', 'ß', '{', '`'];
    expect(actual).toEqual(expected);
  });

  /** Checks that `'a' <= c && c <= 'z' ? c.toUpperCase() : c` is the capital of a letter `c` from `a` to `z`, and `c` otherwise. */
  it('characterToUpper', () => {
    const actual = ['a', 'z', 'A', 'ı', 'ß', '{', '`'].map((character: string) =>
      'a' <= character && character <= 'z' ? character.toUpperCase() : character,
    );
    const expected = ['A', 'Z', 'A', 'ı', 'ß', '{', '`'];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a === b` holds where the characters `a` and `b` are one. */
  it('characterEquals', () => {
    const actual = globalThis.Array.from('aA').map((character: string) => character === 'a');
    const expected = [true, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a !== b` holds where the characters `a` and `b` differ. */
  it('characterNotEquals', () => {
    const actual = globalThis.Array.from('aA').map((character: string) => character !== 'a');
    const expected = [false, true];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a === b` holds where the natural numbers `a` and `b` are equal. */
  it('naturalEquals', () => {
    const actual = [2, 3].map((number: number) => number === 2);
    const expected = [true, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a !== b` holds where the natural numbers `a` and `b` differ. */
  it('naturalNotEquals', () => {
    const actual = [2, 3].map((number: number) => number !== 2);
    const expected = [false, true];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a < b` holds where `a` is less than `b`. */
  it('naturalLessThan', () => {
    const actual = [1, 2].map((number: number) => number < 2);
    const expected = [true, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a + b` is the sum of the natural numbers `a` and `b`, exactly where the sum is below 2^53. */
  it('naturalAdd', () => {
    const actual = [0, 3, 4503599627370496].map((number: number) => number + 2);
    const expected = [2, 5, 4503599627370498];
    expect(actual).toEqual(expected);
  });

  /** Checks that `b <= a ? a - b : 0` is the difference of the natural numbers `a` and `b`, and 0 where `b` is the greater. */
  it('naturalSub', () => {
    const actual = [2, 5].map((number: number) => (3 <= number ? number - 3 : 0));
    const expected = [0, 2];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a * b` is the product of the natural numbers `a` and `b`, exactly where the product is below 2^53. */
  it('naturalMul', () => {
    const actual = [0, 3, 2251799813685248].map((number: number) => number * 3);
    const expected = [0, 9, 6755399441055744];
    expect(actual).toEqual(expected);
  });

  /** Checks that `globalThis.Math.min(a, b)` is the lesser of the natural numbers `a` and `b`. */
  it('naturalMin', () => {
    const actual = [2, 5].map((number: number) => globalThis.Math.min(number, 3));
    const expected = [2, 3];
    expect(actual).toEqual(expected);
  });

  /** Checks that `globalThis.Math.max(a, b)` is the greater of the natural numbers `a` and `b`. */
  it('naturalMax', () => {
    const actual = [2, 5].map((number: number) => globalThis.Math.max(number, 3));
    const expected = [3, 5];
    expect(actual).toEqual(expected);
  });

  /** Checks that `xs.reduce(f, a)` gives `a` where `xs` is empty, and otherwise `f` of what the elements before the last give and the last element. */
  it('arrayFoldl', () => {
    const actual = [[1, 2, 3], []].map((numbers: ReadonlyArray<number>) =>
      numbers.reduce((accumulator: number, number: number) => accumulator * 2 + number, 5),
    );
    const expected = [51, 5];
    expect(actual).toEqual(expected);
  });

  /** Checks that `s + c` is the string `s` followed by the character `c`. */
  it('stringPush', () => {
    const actual = ['', 'a'].map((string: string) => string + 'b');
    const expected = ['b', 'ab'];
    expect(actual).toEqual(expected);
  });
});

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
            (option: Option.Option<Rational.Rational>) =>
              Effect.succeed(
                Option.getOrUndefined(
                  Option.map(
                    option,
                    (number: Rational.Rational) => [number, Option.none()] as const,
                  ),
                ),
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
          Stream.unfold(Rational.fromBigInt(0n), (number: Rational.Rational) =>
            Effect.succeed([
              Rational.multiply(number, number),
              Rational.sum(number, Rational.fromBigInt(1n)),
            ] as const),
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
            ([first, second]: readonly [Rational.Rational, Rational.Rational]) => {
              const sum = Rational.sum(first, second);
              return Effect.succeed([first, [second, sum] as const] as const);
            },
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
            (option: Option.Option<Rational.Rational>) =>
              Effect.succeed(
                Option.getOrUndefined(
                  Option.map(
                    option,
                    (number: Rational.Rational) => [number, Option.none()] as const,
                  ),
                ),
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
          Stream.unfold(Rational.fromBigInt(0n), (number: Rational.Rational) =>
            Effect.succeed(
              Option.getOrUndefined(
                Result.getSuccess(
                  Result.succeed([number, Rational.sum(number, Rational.fromBigInt(1n))] as const),
                ),
              ),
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
            (total: Rational.Rational, number: Rational.Rational) =>
              Function.pipe(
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
                (option: Option.Option<Rational.Rational>) =>
                  Effect.map(
                    Effect.succeed(
                      Option.map(
                        option,
                        (number: Rational.Rational) => [number, Option.none()] as const,
                      ),
                    ),
                    Option.getOrUndefined,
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
                      Option.getOrUndefined(
                        Option.some([number, [following, Option.none()] as const] as const),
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
                (total: Rational.Rational, input: Option.Option<Rational.Rational>) =>
                  Effect.map(
                    Option.getOrElse(
                      Option.map(input, (number: Rational.Rational) => Effect.succeed(number)),
                      () => Effect.fail(total),
                    ),
                    (number: Rational.Rational) =>
                      Function.pipe(
                        [
                          Rational.subtract(total, number),
                          Rational.sum(total, Rational.multiply(Rational.fromBigInt(2n), number)),
                        ] as const,
                        ([output, next]) => [next, [output]] as const,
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
          Stream.unfold(Rational.fromBigInt(0n), (number: Rational.Rational) =>
            Effect.succeed(
              Option.getOrUndefined(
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
              ),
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
            (state: Result.Result<Rational.Rational, Rational.Rational>) =>
              Effect.succeed(
                Option.getOrUndefined(
                  Result.getSuccess(
                    Result.map(
                      state,
                      (number: Rational.Rational) => [number, Result.fail(number)] as const,
                    ),
                  ),
                ),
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
                            ([current, following]: readonly [
                              Option.Option<Rational.Rational>,
                              Option.Option<Rational.Rational>,
                            ]) =>
                              Effect.succeed(
                                Function.pipe(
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
                                  Function.pipe(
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
                                  Function.pipe(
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

  /** Checks that `Option.getOrElse(Rational.divide(x, y), () => Rational.fromBigInt(0n))` is `x / y`, and 0 where `y` is 0. */
  it('rationalQuotient', () => {
    const actual = Rational.negate(
      Option.getOrElse(
        Rational.divide(Rational.fromBigInt(9007199254740993n), Rational.fromBigInt(5n)),
        () => Rational.fromBigInt(0n),
      ),
    );
    const expected = Rational.makeUnsafe(-9007199254740993n, 5n);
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
    const actual = [0, 1, 2, 5].map((number: number) =>
      number < 2
        ? number === 0
          ? 7
          : number === 1
            ? 8
            : number
        : 4 < number
          ? 4 <= number
            ? number - 4
            : 0
          : number + 1,
    );
    const expected = [7, 8, 3, 1];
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
                    ([current, following]: readonly [
                      Option.Option<Rational.Rational>,
                      Option.Option<Rational.Rational>,
                    ]) =>
                      Effect.succeed(
                        Function.pipe(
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
                        ),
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
                              Function.pipe(
                                Option.getOrElse(
                                  Option.map(following, (next: Option.Option<Rational.Rational>) =>
                                    Result.succeed([
                                      number,
                                      [next, Option.none()] as const,
                                    ] as const),
                                  ),
                                  () => Result.fail(number),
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
                              Function.pipe(
                                Option.getOrElse(
                                  Option.map(following, (next: Option.Option<Rational.Rational>) =>
                                    Result.succeed([
                                      number,
                                      [next, Option.none()] as const,
                                    ] as const),
                                  ),
                                  () => Result.fail(number),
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

  /** Checks that `Array.from(s)` gives the characters of a well-formed string `s`, one for every code point. */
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

  /** Checks that `a <= b` holds where `a` is at most `b`. */
  it('naturalLessEqual', () => {
    const actual = [1, 2, 3].map(
      (number: number): readonly [boolean, boolean] => [2 <= number, 2 < number] as const,
    );
    const expected = [
      [false, false],
      [true, false],
      [true, true],
    ];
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

  /** Checks that `a === b` holds where the numbers `a` and `b` are equal. */
  it('naturalEquals', () => {
    const actual = [2, 3].map((number: number) => number === 2);
    const expected = [true, false];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a !== b` holds where the numbers `a` and `b` differ. */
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

  /** Checks that `a < b` holds where `a` is less than `b`. */
  it('naturalLessThan', () => {
    const actual = [1, 2, 3].map(
      (number: number): readonly [boolean, boolean] => [2 <= number, 2 < number] as const,
    );
    const expected = [
      [false, false],
      [true, false],
      [true, true],
    ];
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

  /** Checks that `Math.min(a, b)` is the lesser of the numbers `a` and `b`. */
  it('naturalMin', () => {
    const actual = [2, 5].map((number: number) => Math.min(number, 3));
    const expected = [2, 3];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Math.max(a, b)` is the greater of the numbers `a` and `b`. */
  it('naturalMax', () => {
    const actual = [2, 5].map((number: number) => Math.max(number, 3));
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

  /** Checks that `b === 0 ? 0 : Math.floor(a / b)` is the quotient of the natural numbers `a` and `b` rounded down, and 0 where `b` is 0. */
  it('naturalDiv', () => {
    const actual = [
      [7, 2] as const,
      [7, 0] as const,
      [0, 3] as const,
      [0, 0] as const,
      [9007199254740991, 2] as const,
    ].map(
      ([a, b]: readonly [number, number]): readonly [number, number] =>
        [b === 0 ? 0 : Math.floor(a / b), b === 0 ? a : a % b] as const,
    );
    const expected = [
      [3, 1],
      [0, 7],
      [0, 0],
      [0, 0],
      [4503599627370495, 1],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `b === 0 ? a : a % b` is the remainder of the natural number `a` by `b`, and `a` where `b` is 0. */
  it('naturalMod', () => {
    const actual = [
      [7, 2] as const,
      [7, 0] as const,
      [0, 3] as const,
      [0, 0] as const,
      [9007199254740991, 2] as const,
    ].map(
      ([a, b]: readonly [number, number]): readonly [number, number] =>
        [b === 0 ? 0 : Math.floor(a / b), b === 0 ? a : a % b] as const,
    );
    const expected = [
      [3, 1],
      [0, 7],
      [0, 0],
      [0, 0],
      [4503599627370495, 1],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `0 - a` is the negation of the integer `a`, and never `-0`. */
  it('integerNegate', () => {
    const actual = [
      [7, 2] as const,
      [0 - 7, 2] as const,
      [7, 0 - 2] as const,
      [0 - 7, 0 - 2] as const,
      [7, 0] as const,
      [0, 0 - 2] as const,
      [0 - 4, 2] as const,
      [0 - 4, 0 - 2] as const,
      [9007199254740990, 1] as const,
      [0 - 9007199254740990, 0 - 1] as const,
      [0 - 9007199254740991, 0] as const,
    ].map(([a, b]: readonly [number, number]) => [
      a + b,
      a - b,
      a * b + 0,
      0 < b ? Math.floor(a / b) : b < 0 ? Math.ceil(a / b) + 0 : 0,
      b === 0 ? a : a % b < 0 ? (a % b) + Math.abs(b) : (a % b) + 0,
      Math.min(a, b),
      Math.max(a, b),
      0 - a,
    ]);
    const expected = [
      [9, 5, 14, 3, 1, 2, 7, -7],
      [-5, -9, -14, -4, 1, -7, 2, 7],
      [5, 9, -14, -3, 1, -2, 7, -7],
      [-9, -5, 14, 4, 1, -7, -2, 7],
      [7, 7, 0, 0, 7, 0, 7, -7],
      [-2, 2, 0, 0, 0, -2, 0, 0],
      [-2, -6, -8, -2, 0, -4, 2, 4],
      [-6, -2, 8, 2, 0, -4, -2, 4],
      [
        9007199254740991, 9007199254740989, 9007199254740990, 9007199254740990, 0, 1,
        9007199254740990, -9007199254740990,
      ],
      [
        -9007199254740991, -9007199254740989, 9007199254740990, 9007199254740990, 0,
        -9007199254740990, -1, 9007199254740990,
      ],
      [
        -9007199254740991, -9007199254740991, 0, 0, -9007199254740991, -9007199254740991, 0,
        9007199254740991,
      ],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a + b` is the sum of the integers `a` and `b`, exactly where its magnitude is below 2^53. */
  it('integerAdd', () => {
    const actual = [
      [7, 2] as const,
      [0 - 7, 2] as const,
      [7, 0 - 2] as const,
      [0 - 7, 0 - 2] as const,
      [7, 0] as const,
      [0, 0 - 2] as const,
      [0 - 4, 2] as const,
      [0 - 4, 0 - 2] as const,
      [9007199254740990, 1] as const,
      [0 - 9007199254740990, 0 - 1] as const,
      [0 - 9007199254740991, 0] as const,
    ].map(([a, b]: readonly [number, number]) => [
      a + b,
      a - b,
      a * b + 0,
      0 < b ? Math.floor(a / b) : b < 0 ? Math.ceil(a / b) + 0 : 0,
      b === 0 ? a : a % b < 0 ? (a % b) + Math.abs(b) : (a % b) + 0,
      Math.min(a, b),
      Math.max(a, b),
      0 - a,
    ]);
    const expected = [
      [9, 5, 14, 3, 1, 2, 7, -7],
      [-5, -9, -14, -4, 1, -7, 2, 7],
      [5, 9, -14, -3, 1, -2, 7, -7],
      [-9, -5, 14, 4, 1, -7, -2, 7],
      [7, 7, 0, 0, 7, 0, 7, -7],
      [-2, 2, 0, 0, 0, -2, 0, 0],
      [-2, -6, -8, -2, 0, -4, 2, 4],
      [-6, -2, 8, 2, 0, -4, -2, 4],
      [
        9007199254740991, 9007199254740989, 9007199254740990, 9007199254740990, 0, 1,
        9007199254740990, -9007199254740990,
      ],
      [
        -9007199254740991, -9007199254740989, 9007199254740990, 9007199254740990, 0,
        -9007199254740990, -1, 9007199254740990,
      ],
      [
        -9007199254740991, -9007199254740991, 0, 0, -9007199254740991, -9007199254740991, 0,
        9007199254740991,
      ],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a - b` is the difference of the integers `a` and `b`, exactly where its magnitude is below 2^53. */
  it('integerSub', () => {
    const actual = [
      [7, 2] as const,
      [0 - 7, 2] as const,
      [7, 0 - 2] as const,
      [0 - 7, 0 - 2] as const,
      [7, 0] as const,
      [0, 0 - 2] as const,
      [0 - 4, 2] as const,
      [0 - 4, 0 - 2] as const,
      [9007199254740990, 1] as const,
      [0 - 9007199254740990, 0 - 1] as const,
      [0 - 9007199254740991, 0] as const,
    ].map(([a, b]: readonly [number, number]) => [
      a + b,
      a - b,
      a * b + 0,
      0 < b ? Math.floor(a / b) : b < 0 ? Math.ceil(a / b) + 0 : 0,
      b === 0 ? a : a % b < 0 ? (a % b) + Math.abs(b) : (a % b) + 0,
      Math.min(a, b),
      Math.max(a, b),
      0 - a,
    ]);
    const expected = [
      [9, 5, 14, 3, 1, 2, 7, -7],
      [-5, -9, -14, -4, 1, -7, 2, 7],
      [5, 9, -14, -3, 1, -2, 7, -7],
      [-9, -5, 14, 4, 1, -7, -2, 7],
      [7, 7, 0, 0, 7, 0, 7, -7],
      [-2, 2, 0, 0, 0, -2, 0, 0],
      [-2, -6, -8, -2, 0, -4, 2, 4],
      [-6, -2, 8, 2, 0, -4, -2, 4],
      [
        9007199254740991, 9007199254740989, 9007199254740990, 9007199254740990, 0, 1,
        9007199254740990, -9007199254740990,
      ],
      [
        -9007199254740991, -9007199254740989, 9007199254740990, 9007199254740990, 0,
        -9007199254740990, -1, 9007199254740990,
      ],
      [
        -9007199254740991, -9007199254740991, 0, 0, -9007199254740991, -9007199254740991, 0,
        9007199254740991,
      ],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a * b + 0` is the product of the integers `a` and `b`, and never `-0`, exactly where its magnitude is below 2^53. */
  it('integerMul', () => {
    const actual = [
      [7, 2] as const,
      [0 - 7, 2] as const,
      [7, 0 - 2] as const,
      [0 - 7, 0 - 2] as const,
      [7, 0] as const,
      [0, 0 - 2] as const,
      [0 - 4, 2] as const,
      [0 - 4, 0 - 2] as const,
      [9007199254740990, 1] as const,
      [0 - 9007199254740990, 0 - 1] as const,
      [0 - 9007199254740991, 0] as const,
    ].map(([a, b]: readonly [number, number]) => [
      a + b,
      a - b,
      a * b + 0,
      0 < b ? Math.floor(a / b) : b < 0 ? Math.ceil(a / b) + 0 : 0,
      b === 0 ? a : a % b < 0 ? (a % b) + Math.abs(b) : (a % b) + 0,
      Math.min(a, b),
      Math.max(a, b),
      0 - a,
    ]);
    const expected = [
      [9, 5, 14, 3, 1, 2, 7, -7],
      [-5, -9, -14, -4, 1, -7, 2, 7],
      [5, 9, -14, -3, 1, -2, 7, -7],
      [-9, -5, 14, 4, 1, -7, -2, 7],
      [7, 7, 0, 0, 7, 0, 7, -7],
      [-2, 2, 0, 0, 0, -2, 0, 0],
      [-2, -6, -8, -2, 0, -4, 2, 4],
      [-6, -2, 8, 2, 0, -4, -2, 4],
      [
        9007199254740991, 9007199254740989, 9007199254740990, 9007199254740990, 0, 1,
        9007199254740990, -9007199254740990,
      ],
      [
        -9007199254740991, -9007199254740989, 9007199254740990, 9007199254740990, 0,
        -9007199254740990, -1, 9007199254740990,
      ],
      [
        -9007199254740991, -9007199254740991, 0, 0, -9007199254740991, -9007199254740991, 0,
        9007199254740991,
      ],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `0 < b ? Math.floor(a / b) : b < 0 ? Math.ceil(a / b) + 0 : 0` is the Euclidean quotient of the integers `a` and `b`, and 0 where `b` is 0. */
  it('integerDiv', () => {
    const actual = [
      [7, 2] as const,
      [0 - 7, 2] as const,
      [7, 0 - 2] as const,
      [0 - 7, 0 - 2] as const,
      [7, 0] as const,
      [0, 0 - 2] as const,
      [0 - 4, 2] as const,
      [0 - 4, 0 - 2] as const,
      [9007199254740990, 1] as const,
      [0 - 9007199254740990, 0 - 1] as const,
      [0 - 9007199254740991, 0] as const,
    ].map(([a, b]: readonly [number, number]) => [
      a + b,
      a - b,
      a * b + 0,
      0 < b ? Math.floor(a / b) : b < 0 ? Math.ceil(a / b) + 0 : 0,
      b === 0 ? a : a % b < 0 ? (a % b) + Math.abs(b) : (a % b) + 0,
      Math.min(a, b),
      Math.max(a, b),
      0 - a,
    ]);
    const expected = [
      [9, 5, 14, 3, 1, 2, 7, -7],
      [-5, -9, -14, -4, 1, -7, 2, 7],
      [5, 9, -14, -3, 1, -2, 7, -7],
      [-9, -5, 14, 4, 1, -7, -2, 7],
      [7, 7, 0, 0, 7, 0, 7, -7],
      [-2, 2, 0, 0, 0, -2, 0, 0],
      [-2, -6, -8, -2, 0, -4, 2, 4],
      [-6, -2, 8, 2, 0, -4, -2, 4],
      [
        9007199254740991, 9007199254740989, 9007199254740990, 9007199254740990, 0, 1,
        9007199254740990, -9007199254740990,
      ],
      [
        -9007199254740991, -9007199254740989, 9007199254740990, 9007199254740990, 0,
        -9007199254740990, -1, 9007199254740990,
      ],
      [
        -9007199254740991, -9007199254740991, 0, 0, -9007199254740991, -9007199254740991, 0,
        9007199254740991,
      ],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `b === 0 ? a : a % b < 0 ? a % b + Math.abs(b) : a % b + 0` is the Euclidean remainder of the integer `a` by `b`, and `a` where `b` is 0. */
  it('integerMod', () => {
    const actual = [
      [7, 2] as const,
      [0 - 7, 2] as const,
      [7, 0 - 2] as const,
      [0 - 7, 0 - 2] as const,
      [7, 0] as const,
      [0, 0 - 2] as const,
      [0 - 4, 2] as const,
      [0 - 4, 0 - 2] as const,
      [9007199254740990, 1] as const,
      [0 - 9007199254740990, 0 - 1] as const,
      [0 - 9007199254740991, 0] as const,
    ].map(([a, b]: readonly [number, number]) => [
      a + b,
      a - b,
      a * b + 0,
      0 < b ? Math.floor(a / b) : b < 0 ? Math.ceil(a / b) + 0 : 0,
      b === 0 ? a : a % b < 0 ? (a % b) + Math.abs(b) : (a % b) + 0,
      Math.min(a, b),
      Math.max(a, b),
      0 - a,
    ]);
    const expected = [
      [9, 5, 14, 3, 1, 2, 7, -7],
      [-5, -9, -14, -4, 1, -7, 2, 7],
      [5, 9, -14, -3, 1, -2, 7, -7],
      [-9, -5, 14, 4, 1, -7, -2, 7],
      [7, 7, 0, 0, 7, 0, 7, -7],
      [-2, 2, 0, 0, 0, -2, 0, 0],
      [-2, -6, -8, -2, 0, -4, 2, 4],
      [-6, -2, 8, 2, 0, -4, -2, 4],
      [
        9007199254740991, 9007199254740989, 9007199254740990, 9007199254740990, 0, 1,
        9007199254740990, -9007199254740990,
      ],
      [
        -9007199254740991, -9007199254740989, 9007199254740990, 9007199254740990, 0,
        -9007199254740990, -1, 9007199254740990,
      ],
      [
        -9007199254740991, -9007199254740991, 0, 0, -9007199254740991, -9007199254740991, 0,
        9007199254740991,
      ],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a === b` holds where the numbers `a` and `b` are equal. */
  it('integerEquals', () => {
    const actual = [[2, 3] as const, [3, 3] as const, [0 - 3, 2] as const].map(
      ([a, b]: readonly [number, number]) => [a === b, a !== b, a < b, a <= b],
    );
    const expected = [
      [false, true, true, true],
      [true, false, false, true],
      [false, true, true, true],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a !== b` holds where the numbers `a` and `b` differ. */
  it('integerNotEquals', () => {
    const actual = [[2, 3] as const, [3, 3] as const, [0 - 3, 2] as const].map(
      ([a, b]: readonly [number, number]) => [a === b, a !== b, a < b, a <= b],
    );
    const expected = [
      [false, true, true, true],
      [true, false, false, true],
      [false, true, true, true],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a < b` holds where `a` is less than `b`. */
  it('integerLessThan', () => {
    const actual = [[2, 3] as const, [3, 3] as const, [0 - 3, 2] as const].map(
      ([a, b]: readonly [number, number]) => [a === b, a !== b, a < b, a <= b],
    );
    const expected = [
      [false, true, true, true],
      [true, false, false, true],
      [false, true, true, true],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a <= b` holds where `a` is at most `b`. */
  it('integerLessEqual', () => {
    const actual = [[2, 3] as const, [3, 3] as const, [0 - 3, 2] as const].map(
      ([a, b]: readonly [number, number]) => [a === b, a !== b, a < b, a <= b],
    );
    const expected = [
      [false, true, true, true],
      [true, false, false, true],
      [false, true, true, true],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Math.min(a, b)` is the lesser of the numbers `a` and `b`. */
  it('integerMin', () => {
    const actual = [
      [7, 2] as const,
      [0 - 7, 2] as const,
      [7, 0 - 2] as const,
      [0 - 7, 0 - 2] as const,
      [7, 0] as const,
      [0, 0 - 2] as const,
      [0 - 4, 2] as const,
      [0 - 4, 0 - 2] as const,
      [9007199254740990, 1] as const,
      [0 - 9007199254740990, 0 - 1] as const,
      [0 - 9007199254740991, 0] as const,
    ].map(([a, b]: readonly [number, number]) => [
      a + b,
      a - b,
      a * b + 0,
      0 < b ? Math.floor(a / b) : b < 0 ? Math.ceil(a / b) + 0 : 0,
      b === 0 ? a : a % b < 0 ? (a % b) + Math.abs(b) : (a % b) + 0,
      Math.min(a, b),
      Math.max(a, b),
      0 - a,
    ]);
    const expected = [
      [9, 5, 14, 3, 1, 2, 7, -7],
      [-5, -9, -14, -4, 1, -7, 2, 7],
      [5, 9, -14, -3, 1, -2, 7, -7],
      [-9, -5, 14, 4, 1, -7, -2, 7],
      [7, 7, 0, 0, 7, 0, 7, -7],
      [-2, 2, 0, 0, 0, -2, 0, 0],
      [-2, -6, -8, -2, 0, -4, 2, 4],
      [-6, -2, 8, 2, 0, -4, -2, 4],
      [
        9007199254740991, 9007199254740989, 9007199254740990, 9007199254740990, 0, 1,
        9007199254740990, -9007199254740990,
      ],
      [
        -9007199254740991, -9007199254740989, 9007199254740990, 9007199254740990, 0,
        -9007199254740990, -1, 9007199254740990,
      ],
      [
        -9007199254740991, -9007199254740991, 0, 0, -9007199254740991, -9007199254740991, 0,
        9007199254740991,
      ],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Math.max(a, b)` is the greater of the numbers `a` and `b`. */
  it('integerMax', () => {
    const actual = [
      [7, 2] as const,
      [0 - 7, 2] as const,
      [7, 0 - 2] as const,
      [0 - 7, 0 - 2] as const,
      [7, 0] as const,
      [0, 0 - 2] as const,
      [0 - 4, 2] as const,
      [0 - 4, 0 - 2] as const,
      [9007199254740990, 1] as const,
      [0 - 9007199254740990, 0 - 1] as const,
      [0 - 9007199254740991, 0] as const,
    ].map(([a, b]: readonly [number, number]) => [
      a + b,
      a - b,
      a * b + 0,
      0 < b ? Math.floor(a / b) : b < 0 ? Math.ceil(a / b) + 0 : 0,
      b === 0 ? a : a % b < 0 ? (a % b) + Math.abs(b) : (a % b) + 0,
      Math.min(a, b),
      Math.max(a, b),
      0 - a,
    ]);
    const expected = [
      [9, 5, 14, 3, 1, 2, 7, -7],
      [-5, -9, -14, -4, 1, -7, 2, 7],
      [5, 9, -14, -3, 1, -2, 7, -7],
      [-9, -5, 14, 4, 1, -7, -2, 7],
      [7, 7, 0, 0, 7, 0, 7, -7],
      [-2, 2, 0, 0, 0, -2, 0, 0],
      [-2, -6, -8, -2, 0, -4, 2, 4],
      [-6, -2, 8, 2, 0, -4, -2, 4],
      [
        9007199254740991, 9007199254740989, 9007199254740990, 9007199254740990, 0, 1,
        9007199254740990, -9007199254740990,
      ],
      [
        -9007199254740991, -9007199254740989, 9007199254740990, 9007199254740990, 0,
        -9007199254740990, -1, 9007199254740990,
      ],
      [
        -9007199254740991, -9007199254740991, 0, 0, -9007199254740991, -9007199254740991, 0,
        9007199254740991,
      ],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `0 < a ? a : 0` is the integer `a` where it is positive, and 0 otherwise. */
  it('integerToNatural', () => {
    const actual = [0 - 3, 0, 4, 5, 6].map(
      (a: number): readonly [number, number] => [0 < a ? a : 0, Math.abs(a)] as const,
    );
    const expected = [
      [0, 3],
      [0, 0],
      [4, 4],
      [5, 5],
      [6, 6],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Math.abs(a)` is the absolute value of the integer `a`. */
  it('integerAbsolute', () => {
    const actual = [0 - 3, 0, 4, 5, 6].map(
      (a: number): readonly [number, number] => [0 < a ? a : 0, Math.abs(a)] as const,
    );
    const expected = [
      [0, 3],
      [0, 0],
      [4, 4],
      [5, 5],
      [6, 6],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a & 255` is the remainder of the number `a` by 2^8. */
  it('uint8OfNatural', () => {
    const actual = [0, 255, 256, 4294967301].map((number: number) => [
      number & 255,
      number & 255,
      number >>> 0,
      (number >>> 0) & 255,
    ]);
    const expected = [
      [0, 0, 0, 0],
      [255, 255, 255, 255],
      [0, 0, 256, 0],
      [5, 5, 5, 5],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `(a + b) & 255` is the sum of `a` and `b` modulo 2^8. */
  it('uint8Add', () => {
    const actual = [
      [200, 100] as const,
      [3, 5] as const,
      [7, 0] as const,
      [0, 1] as const,
      [255, 8] as const,
      [255, 255] as const,
      [44, 9] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) & 255,
      (a - b) & 255,
      (a * b) & 255,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      a & b,
      a | b,
      a ^ b,
      (a << (b & 7)) & 255,
      a >>> (b & 7),
      a ^ 255,
    ]);
    const expected = [
      [44, 100, 32, 2, 0, 64, 236, 172, 128, 12, 55],
      [8, 254, 15, 0, 3, 1, 7, 6, 96, 0, 252],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 248],
      [1, 255, 0, 0, 0, 0, 1, 1, 0, 0, 255],
      [7, 247, 248, 31, 7, 8, 255, 247, 255, 255, 0],
      [254, 0, 1, 1, 0, 255, 255, 0, 128, 1, 0],
      [53, 35, 140, 4, 8, 8, 45, 37, 88, 22, 211],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `(a - b) & 255` is the difference of `a` and `b` modulo 2^8. */
  it('uint8Sub', () => {
    const actual = [
      [200, 100] as const,
      [3, 5] as const,
      [7, 0] as const,
      [0, 1] as const,
      [255, 8] as const,
      [255, 255] as const,
      [44, 9] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) & 255,
      (a - b) & 255,
      (a * b) & 255,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      a & b,
      a | b,
      a ^ b,
      (a << (b & 7)) & 255,
      a >>> (b & 7),
      a ^ 255,
    ]);
    const expected = [
      [44, 100, 32, 2, 0, 64, 236, 172, 128, 12, 55],
      [8, 254, 15, 0, 3, 1, 7, 6, 96, 0, 252],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 248],
      [1, 255, 0, 0, 0, 0, 1, 1, 0, 0, 255],
      [7, 247, 248, 31, 7, 8, 255, 247, 255, 255, 0],
      [254, 0, 1, 1, 0, 255, 255, 0, 128, 1, 0],
      [53, 35, 140, 4, 8, 8, 45, 37, 88, 22, 211],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `(a * b) & 255` is the product of `a` and `b` modulo 2^8. */
  it('uint8Mul', () => {
    const actual = [
      [200, 100] as const,
      [3, 5] as const,
      [7, 0] as const,
      [0, 1] as const,
      [255, 8] as const,
      [255, 255] as const,
      [44, 9] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) & 255,
      (a - b) & 255,
      (a * b) & 255,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      a & b,
      a | b,
      a ^ b,
      (a << (b & 7)) & 255,
      a >>> (b & 7),
      a ^ 255,
    ]);
    const expected = [
      [44, 100, 32, 2, 0, 64, 236, 172, 128, 12, 55],
      [8, 254, 15, 0, 3, 1, 7, 6, 96, 0, 252],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 248],
      [1, 255, 0, 0, 0, 0, 1, 1, 0, 0, 255],
      [7, 247, 248, 31, 7, 8, 255, 247, 255, 255, 0],
      [254, 0, 1, 1, 0, 255, 255, 0, 128, 1, 0],
      [53, 35, 140, 4, 8, 8, 45, 37, 88, 22, 211],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `(a / b) >>> 0` is the quotient of `a` and `b` rounded down, and 0 where `b` is 0. */
  it('uint8Div', () => {
    const actual = [
      [200, 100] as const,
      [3, 5] as const,
      [7, 0] as const,
      [0, 1] as const,
      [255, 8] as const,
      [255, 255] as const,
      [44, 9] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) & 255,
      (a - b) & 255,
      (a * b) & 255,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      a & b,
      a | b,
      a ^ b,
      (a << (b & 7)) & 255,
      a >>> (b & 7),
      a ^ 255,
    ]);
    const expected = [
      [44, 100, 32, 2, 0, 64, 236, 172, 128, 12, 55],
      [8, 254, 15, 0, 3, 1, 7, 6, 96, 0, 252],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 248],
      [1, 255, 0, 0, 0, 0, 1, 1, 0, 0, 255],
      [7, 247, 248, 31, 7, 8, 255, 247, 255, 255, 0],
      [254, 0, 1, 1, 0, 255, 255, 0, 128, 1, 0],
      [53, 35, 140, 4, 8, 8, 45, 37, 88, 22, 211],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `b === 0 ? a : a % b` is the remainder of `a` by `b`, and `a` where `b` is 0. */
  it('uint8Mod', () => {
    const actual = [
      [200, 100] as const,
      [3, 5] as const,
      [7, 0] as const,
      [0, 1] as const,
      [255, 8] as const,
      [255, 255] as const,
      [44, 9] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) & 255,
      (a - b) & 255,
      (a * b) & 255,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      a & b,
      a | b,
      a ^ b,
      (a << (b & 7)) & 255,
      a >>> (b & 7),
      a ^ 255,
    ]);
    const expected = [
      [44, 100, 32, 2, 0, 64, 236, 172, 128, 12, 55],
      [8, 254, 15, 0, 3, 1, 7, 6, 96, 0, 252],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 248],
      [1, 255, 0, 0, 0, 0, 1, 1, 0, 0, 255],
      [7, 247, 248, 31, 7, 8, 255, 247, 255, 255, 0],
      [254, 0, 1, 1, 0, 255, 255, 0, 128, 1, 0],
      [53, 35, 140, 4, 8, 8, 45, 37, 88, 22, 211],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a & b` is the conjunction of `a` and `b`, bit by bit. */
  it('uint8And', () => {
    const actual = [
      [200, 100] as const,
      [3, 5] as const,
      [7, 0] as const,
      [0, 1] as const,
      [255, 8] as const,
      [255, 255] as const,
      [44, 9] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) & 255,
      (a - b) & 255,
      (a * b) & 255,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      a & b,
      a | b,
      a ^ b,
      (a << (b & 7)) & 255,
      a >>> (b & 7),
      a ^ 255,
    ]);
    const expected = [
      [44, 100, 32, 2, 0, 64, 236, 172, 128, 12, 55],
      [8, 254, 15, 0, 3, 1, 7, 6, 96, 0, 252],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 248],
      [1, 255, 0, 0, 0, 0, 1, 1, 0, 0, 255],
      [7, 247, 248, 31, 7, 8, 255, 247, 255, 255, 0],
      [254, 0, 1, 1, 0, 255, 255, 0, 128, 1, 0],
      [53, 35, 140, 4, 8, 8, 45, 37, 88, 22, 211],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a | b` is the disjunction of `a` and `b`, bit by bit. */
  it('uint8Or', () => {
    const actual = [
      [200, 100] as const,
      [3, 5] as const,
      [7, 0] as const,
      [0, 1] as const,
      [255, 8] as const,
      [255, 255] as const,
      [44, 9] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) & 255,
      (a - b) & 255,
      (a * b) & 255,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      a & b,
      a | b,
      a ^ b,
      (a << (b & 7)) & 255,
      a >>> (b & 7),
      a ^ 255,
    ]);
    const expected = [
      [44, 100, 32, 2, 0, 64, 236, 172, 128, 12, 55],
      [8, 254, 15, 0, 3, 1, 7, 6, 96, 0, 252],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 248],
      [1, 255, 0, 0, 0, 0, 1, 1, 0, 0, 255],
      [7, 247, 248, 31, 7, 8, 255, 247, 255, 255, 0],
      [254, 0, 1, 1, 0, 255, 255, 0, 128, 1, 0],
      [53, 35, 140, 4, 8, 8, 45, 37, 88, 22, 211],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a ^ b` is the exclusive or of `a` and `b`, bit by bit. */
  it('uint8Xor', () => {
    const actual = [
      [200, 100] as const,
      [3, 5] as const,
      [7, 0] as const,
      [0, 1] as const,
      [255, 8] as const,
      [255, 255] as const,
      [44, 9] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) & 255,
      (a - b) & 255,
      (a * b) & 255,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      a & b,
      a | b,
      a ^ b,
      (a << (b & 7)) & 255,
      a >>> (b & 7),
      a ^ 255,
    ]);
    const expected = [
      [44, 100, 32, 2, 0, 64, 236, 172, 128, 12, 55],
      [8, 254, 15, 0, 3, 1, 7, 6, 96, 0, 252],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 248],
      [1, 255, 0, 0, 0, 0, 1, 1, 0, 0, 255],
      [7, 247, 248, 31, 7, 8, 255, 247, 255, 255, 0],
      [254, 0, 1, 1, 0, 255, 255, 0, 128, 1, 0],
      [53, 35, 140, 4, 8, 8, 45, 37, 88, 22, 211],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a ^ 255` is the complement of `a`, bit by bit. */
  it('uint8Complement', () => {
    const actual = [
      [200, 100] as const,
      [3, 5] as const,
      [7, 0] as const,
      [0, 1] as const,
      [255, 8] as const,
      [255, 255] as const,
      [44, 9] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) & 255,
      (a - b) & 255,
      (a * b) & 255,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      a & b,
      a | b,
      a ^ b,
      (a << (b & 7)) & 255,
      a >>> (b & 7),
      a ^ 255,
    ]);
    const expected = [
      [44, 100, 32, 2, 0, 64, 236, 172, 128, 12, 55],
      [8, 254, 15, 0, 3, 1, 7, 6, 96, 0, 252],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 248],
      [1, 255, 0, 0, 0, 0, 1, 1, 0, 0, 255],
      [7, 247, 248, 31, 7, 8, 255, 247, 255, 255, 0],
      [254, 0, 1, 1, 0, 255, 255, 0, 128, 1, 0],
      [53, 35, 140, 4, 8, 8, 45, 37, 88, 22, 211],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `(a << (b & 7)) & 255` is `a` shifted to the left by `b` modulo 8, modulo 2^8. */
  it('uint8ShiftLeft', () => {
    const actual = [
      [200, 100] as const,
      [3, 5] as const,
      [7, 0] as const,
      [0, 1] as const,
      [255, 8] as const,
      [255, 255] as const,
      [44, 9] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) & 255,
      (a - b) & 255,
      (a * b) & 255,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      a & b,
      a | b,
      a ^ b,
      (a << (b & 7)) & 255,
      a >>> (b & 7),
      a ^ 255,
    ]);
    const expected = [
      [44, 100, 32, 2, 0, 64, 236, 172, 128, 12, 55],
      [8, 254, 15, 0, 3, 1, 7, 6, 96, 0, 252],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 248],
      [1, 255, 0, 0, 0, 0, 1, 1, 0, 0, 255],
      [7, 247, 248, 31, 7, 8, 255, 247, 255, 255, 0],
      [254, 0, 1, 1, 0, 255, 255, 0, 128, 1, 0],
      [53, 35, 140, 4, 8, 8, 45, 37, 88, 22, 211],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a >>> (b & 7)` is `a` shifted to the right by `b` modulo 8. */
  it('uint8ShiftRight', () => {
    const actual = [
      [200, 100] as const,
      [3, 5] as const,
      [7, 0] as const,
      [0, 1] as const,
      [255, 8] as const,
      [255, 255] as const,
      [44, 9] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) & 255,
      (a - b) & 255,
      (a * b) & 255,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      a & b,
      a | b,
      a ^ b,
      (a << (b & 7)) & 255,
      a >>> (b & 7),
      a ^ 255,
    ]);
    const expected = [
      [44, 100, 32, 2, 0, 64, 236, 172, 128, 12, 55],
      [8, 254, 15, 0, 3, 1, 7, 6, 96, 0, 252],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 248],
      [1, 255, 0, 0, 0, 0, 1, 1, 0, 0, 255],
      [7, 247, 248, 31, 7, 8, 255, 247, 255, 255, 0],
      [254, 0, 1, 1, 0, 255, 255, 0, 128, 1, 0],
      [53, 35, 140, 4, 8, 8, 45, 37, 88, 22, 211],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a === b` holds where the numbers `a` and `b` are equal. */
  it('uint8Equals', () => {
    const actual = [[2, 3] as const, [3, 3] as const, [200, 2] as const].map(
      ([a, b]: readonly [number, number]) => [a === b, a !== b, a < b, a <= b],
    );
    const expected = [
      [false, true, true, true],
      [true, false, false, true],
      [false, true, false, false],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a !== b` holds where the numbers `a` and `b` differ. */
  it('uint8NotEquals', () => {
    const actual = [[2, 3] as const, [3, 3] as const, [200, 2] as const].map(
      ([a, b]: readonly [number, number]) => [a === b, a !== b, a < b, a <= b],
    );
    const expected = [
      [false, true, true, true],
      [true, false, false, true],
      [false, true, false, false],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a < b` holds where `a` is less than `b`. */
  it('uint8LessThan', () => {
    const actual = [[2, 3] as const, [3, 3] as const, [200, 2] as const].map(
      ([a, b]: readonly [number, number]) => [a === b, a !== b, a < b, a <= b],
    );
    const expected = [
      [false, true, true, true],
      [true, false, false, true],
      [false, true, false, false],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a <= b` holds where `a` is at most `b`. */
  it('uint8LessEqual', () => {
    const actual = [[2, 3] as const, [3, 3] as const, [200, 2] as const].map(
      ([a, b]: readonly [number, number]) => [a === b, a !== b, a < b, a <= b],
    );
    const expected = [
      [false, true, true, true],
      [true, false, false, true],
      [false, true, false, false],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a >>> 0` is the remainder of the number `a` by 2^32. */
  it('uint32OfNatural', () => {
    const actual = [0, 255, 256, 4294967301].map((number: number) => [
      number & 255,
      number & 255,
      number >>> 0,
      (number >>> 0) & 255,
    ]);
    const expected = [
      [0, 0, 0, 0],
      [255, 255, 255, 255],
      [0, 0, 256, 0],
      [5, 5, 5, 5],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `(a + b) >>> 0` is the sum of `a` and `b` modulo 2^32. */
  it('uint32Add', () => {
    const actual = [
      [4000000000, 500000000] as const,
      [3, 5] as const,
      [7, 0] as const,
      [65537, 65537] as const,
      [4294967295, 4294967295] as const,
      [1, 33] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) >>> 0,
      (a - b) >>> 0,
      Math.imul(a, b) >>> 0,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      (a & b) >>> 0,
      (a | b) >>> 0,
      (a ^ b) >>> 0,
      (a << b) >>> 0,
      a >>> b,
      ~a >>> 0,
    ]);
    const expected = [
      [
        205032704, 3500000000, 1321730048, 8, 0, 206118912, 4293881088, 4087762176, 4000000000,
        4000000000, 294967295,
      ],
      [8, 4294967294, 15, 0, 3, 1, 7, 6, 96, 0, 4294967292],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 4294967288],
      [131074, 0, 131073, 1, 0, 65537, 65537, 0, 131074, 32768, 4294901758],
      [4294967294, 0, 1, 1, 0, 4294967295, 4294967295, 0, 2147483648, 1, 0],
      [34, 4294967264, 33, 0, 1, 1, 33, 32, 2, 0, 4294967294],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `(a - b) >>> 0` is the difference of `a` and `b` modulo 2^32. */
  it('uint32Sub', () => {
    const actual = [
      [4000000000, 500000000] as const,
      [3, 5] as const,
      [7, 0] as const,
      [65537, 65537] as const,
      [4294967295, 4294967295] as const,
      [1, 33] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) >>> 0,
      (a - b) >>> 0,
      Math.imul(a, b) >>> 0,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      (a & b) >>> 0,
      (a | b) >>> 0,
      (a ^ b) >>> 0,
      (a << b) >>> 0,
      a >>> b,
      ~a >>> 0,
    ]);
    const expected = [
      [
        205032704, 3500000000, 1321730048, 8, 0, 206118912, 4293881088, 4087762176, 4000000000,
        4000000000, 294967295,
      ],
      [8, 4294967294, 15, 0, 3, 1, 7, 6, 96, 0, 4294967292],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 4294967288],
      [131074, 0, 131073, 1, 0, 65537, 65537, 0, 131074, 32768, 4294901758],
      [4294967294, 0, 1, 1, 0, 4294967295, 4294967295, 0, 2147483648, 1, 0],
      [34, 4294967264, 33, 0, 1, 1, 33, 32, 2, 0, 4294967294],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Math.imul(a, b) >>> 0` is the product of `a` and `b` modulo 2^32. */
  it('uint32Mul', () => {
    const actual = [
      [4000000000, 500000000] as const,
      [3, 5] as const,
      [7, 0] as const,
      [65537, 65537] as const,
      [4294967295, 4294967295] as const,
      [1, 33] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) >>> 0,
      (a - b) >>> 0,
      Math.imul(a, b) >>> 0,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      (a & b) >>> 0,
      (a | b) >>> 0,
      (a ^ b) >>> 0,
      (a << b) >>> 0,
      a >>> b,
      ~a >>> 0,
    ]);
    const expected = [
      [
        205032704, 3500000000, 1321730048, 8, 0, 206118912, 4293881088, 4087762176, 4000000000,
        4000000000, 294967295,
      ],
      [8, 4294967294, 15, 0, 3, 1, 7, 6, 96, 0, 4294967292],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 4294967288],
      [131074, 0, 131073, 1, 0, 65537, 65537, 0, 131074, 32768, 4294901758],
      [4294967294, 0, 1, 1, 0, 4294967295, 4294967295, 0, 2147483648, 1, 0],
      [34, 4294967264, 33, 0, 1, 1, 33, 32, 2, 0, 4294967294],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `(a / b) >>> 0` is the quotient of `a` and `b` rounded down, and 0 where `b` is 0. */
  it('uint32Div', () => {
    const actual = [
      [4000000000, 500000000] as const,
      [3, 5] as const,
      [7, 0] as const,
      [65537, 65537] as const,
      [4294967295, 4294967295] as const,
      [1, 33] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) >>> 0,
      (a - b) >>> 0,
      Math.imul(a, b) >>> 0,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      (a & b) >>> 0,
      (a | b) >>> 0,
      (a ^ b) >>> 0,
      (a << b) >>> 0,
      a >>> b,
      ~a >>> 0,
    ]);
    const expected = [
      [
        205032704, 3500000000, 1321730048, 8, 0, 206118912, 4293881088, 4087762176, 4000000000,
        4000000000, 294967295,
      ],
      [8, 4294967294, 15, 0, 3, 1, 7, 6, 96, 0, 4294967292],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 4294967288],
      [131074, 0, 131073, 1, 0, 65537, 65537, 0, 131074, 32768, 4294901758],
      [4294967294, 0, 1, 1, 0, 4294967295, 4294967295, 0, 2147483648, 1, 0],
      [34, 4294967264, 33, 0, 1, 1, 33, 32, 2, 0, 4294967294],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `b === 0 ? a : a % b` is the remainder of `a` by `b`, and `a` where `b` is 0. */
  it('uint32Mod', () => {
    const actual = [
      [4000000000, 500000000] as const,
      [3, 5] as const,
      [7, 0] as const,
      [65537, 65537] as const,
      [4294967295, 4294967295] as const,
      [1, 33] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) >>> 0,
      (a - b) >>> 0,
      Math.imul(a, b) >>> 0,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      (a & b) >>> 0,
      (a | b) >>> 0,
      (a ^ b) >>> 0,
      (a << b) >>> 0,
      a >>> b,
      ~a >>> 0,
    ]);
    const expected = [
      [
        205032704, 3500000000, 1321730048, 8, 0, 206118912, 4293881088, 4087762176, 4000000000,
        4000000000, 294967295,
      ],
      [8, 4294967294, 15, 0, 3, 1, 7, 6, 96, 0, 4294967292],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 4294967288],
      [131074, 0, 131073, 1, 0, 65537, 65537, 0, 131074, 32768, 4294901758],
      [4294967294, 0, 1, 1, 0, 4294967295, 4294967295, 0, 2147483648, 1, 0],
      [34, 4294967264, 33, 0, 1, 1, 33, 32, 2, 0, 4294967294],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `(a & b) >>> 0` is the conjunction of `a` and `b`, bit by bit. */
  it('uint32And', () => {
    const actual = [
      [4000000000, 500000000] as const,
      [3, 5] as const,
      [7, 0] as const,
      [65537, 65537] as const,
      [4294967295, 4294967295] as const,
      [1, 33] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) >>> 0,
      (a - b) >>> 0,
      Math.imul(a, b) >>> 0,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      (a & b) >>> 0,
      (a | b) >>> 0,
      (a ^ b) >>> 0,
      (a << b) >>> 0,
      a >>> b,
      ~a >>> 0,
    ]);
    const expected = [
      [
        205032704, 3500000000, 1321730048, 8, 0, 206118912, 4293881088, 4087762176, 4000000000,
        4000000000, 294967295,
      ],
      [8, 4294967294, 15, 0, 3, 1, 7, 6, 96, 0, 4294967292],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 4294967288],
      [131074, 0, 131073, 1, 0, 65537, 65537, 0, 131074, 32768, 4294901758],
      [4294967294, 0, 1, 1, 0, 4294967295, 4294967295, 0, 2147483648, 1, 0],
      [34, 4294967264, 33, 0, 1, 1, 33, 32, 2, 0, 4294967294],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `(a | b) >>> 0` is the disjunction of `a` and `b`, bit by bit. */
  it('uint32Or', () => {
    const actual = [
      [4000000000, 500000000] as const,
      [3, 5] as const,
      [7, 0] as const,
      [65537, 65537] as const,
      [4294967295, 4294967295] as const,
      [1, 33] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) >>> 0,
      (a - b) >>> 0,
      Math.imul(a, b) >>> 0,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      (a & b) >>> 0,
      (a | b) >>> 0,
      (a ^ b) >>> 0,
      (a << b) >>> 0,
      a >>> b,
      ~a >>> 0,
    ]);
    const expected = [
      [
        205032704, 3500000000, 1321730048, 8, 0, 206118912, 4293881088, 4087762176, 4000000000,
        4000000000, 294967295,
      ],
      [8, 4294967294, 15, 0, 3, 1, 7, 6, 96, 0, 4294967292],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 4294967288],
      [131074, 0, 131073, 1, 0, 65537, 65537, 0, 131074, 32768, 4294901758],
      [4294967294, 0, 1, 1, 0, 4294967295, 4294967295, 0, 2147483648, 1, 0],
      [34, 4294967264, 33, 0, 1, 1, 33, 32, 2, 0, 4294967294],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `(a ^ b) >>> 0` is the exclusive or of `a` and `b`, bit by bit. */
  it('uint32Xor', () => {
    const actual = [
      [4000000000, 500000000] as const,
      [3, 5] as const,
      [7, 0] as const,
      [65537, 65537] as const,
      [4294967295, 4294967295] as const,
      [1, 33] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) >>> 0,
      (a - b) >>> 0,
      Math.imul(a, b) >>> 0,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      (a & b) >>> 0,
      (a | b) >>> 0,
      (a ^ b) >>> 0,
      (a << b) >>> 0,
      a >>> b,
      ~a >>> 0,
    ]);
    const expected = [
      [
        205032704, 3500000000, 1321730048, 8, 0, 206118912, 4293881088, 4087762176, 4000000000,
        4000000000, 294967295,
      ],
      [8, 4294967294, 15, 0, 3, 1, 7, 6, 96, 0, 4294967292],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 4294967288],
      [131074, 0, 131073, 1, 0, 65537, 65537, 0, 131074, 32768, 4294901758],
      [4294967294, 0, 1, 1, 0, 4294967295, 4294967295, 0, 2147483648, 1, 0],
      [34, 4294967264, 33, 0, 1, 1, 33, 32, 2, 0, 4294967294],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `~a >>> 0` is the complement of `a`, bit by bit. */
  it('uint32Complement', () => {
    const actual = [
      [4000000000, 500000000] as const,
      [3, 5] as const,
      [7, 0] as const,
      [65537, 65537] as const,
      [4294967295, 4294967295] as const,
      [1, 33] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) >>> 0,
      (a - b) >>> 0,
      Math.imul(a, b) >>> 0,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      (a & b) >>> 0,
      (a | b) >>> 0,
      (a ^ b) >>> 0,
      (a << b) >>> 0,
      a >>> b,
      ~a >>> 0,
    ]);
    const expected = [
      [
        205032704, 3500000000, 1321730048, 8, 0, 206118912, 4293881088, 4087762176, 4000000000,
        4000000000, 294967295,
      ],
      [8, 4294967294, 15, 0, 3, 1, 7, 6, 96, 0, 4294967292],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 4294967288],
      [131074, 0, 131073, 1, 0, 65537, 65537, 0, 131074, 32768, 4294901758],
      [4294967294, 0, 1, 1, 0, 4294967295, 4294967295, 0, 2147483648, 1, 0],
      [34, 4294967264, 33, 0, 1, 1, 33, 32, 2, 0, 4294967294],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `(a << b) >>> 0` is `a` shifted to the left by `b` modulo 32, modulo 2^32. */
  it('uint32ShiftLeft', () => {
    const actual = [
      [4000000000, 500000000] as const,
      [3, 5] as const,
      [7, 0] as const,
      [65537, 65537] as const,
      [4294967295, 4294967295] as const,
      [1, 33] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) >>> 0,
      (a - b) >>> 0,
      Math.imul(a, b) >>> 0,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      (a & b) >>> 0,
      (a | b) >>> 0,
      (a ^ b) >>> 0,
      (a << b) >>> 0,
      a >>> b,
      ~a >>> 0,
    ]);
    const expected = [
      [
        205032704, 3500000000, 1321730048, 8, 0, 206118912, 4293881088, 4087762176, 4000000000,
        4000000000, 294967295,
      ],
      [8, 4294967294, 15, 0, 3, 1, 7, 6, 96, 0, 4294967292],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 4294967288],
      [131074, 0, 131073, 1, 0, 65537, 65537, 0, 131074, 32768, 4294901758],
      [4294967294, 0, 1, 1, 0, 4294967295, 4294967295, 0, 2147483648, 1, 0],
      [34, 4294967264, 33, 0, 1, 1, 33, 32, 2, 0, 4294967294],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a >>> b` is `a` shifted to the right by `b` modulo 32. */
  it('uint32ShiftRight', () => {
    const actual = [
      [4000000000, 500000000] as const,
      [3, 5] as const,
      [7, 0] as const,
      [65537, 65537] as const,
      [4294967295, 4294967295] as const,
      [1, 33] as const,
    ].map(([a, b]: readonly [number, number]) => [
      (a + b) >>> 0,
      (a - b) >>> 0,
      Math.imul(a, b) >>> 0,
      (a / b) >>> 0,
      b === 0 ? a : a % b,
      (a & b) >>> 0,
      (a | b) >>> 0,
      (a ^ b) >>> 0,
      (a << b) >>> 0,
      a >>> b,
      ~a >>> 0,
    ]);
    const expected = [
      [
        205032704, 3500000000, 1321730048, 8, 0, 206118912, 4293881088, 4087762176, 4000000000,
        4000000000, 294967295,
      ],
      [8, 4294967294, 15, 0, 3, 1, 7, 6, 96, 0, 4294967292],
      [7, 7, 0, 0, 7, 0, 7, 7, 7, 7, 4294967288],
      [131074, 0, 131073, 1, 0, 65537, 65537, 0, 131074, 32768, 4294901758],
      [4294967294, 0, 1, 1, 0, 4294967295, 4294967295, 0, 2147483648, 1, 0],
      [34, 4294967264, 33, 0, 1, 1, 33, 32, 2, 0, 4294967294],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a === b` holds where the numbers `a` and `b` are equal. */
  it('uint32Equals', () => {
    const actual = [[2, 3] as const, [3, 3] as const, [4000000000, 2] as const].map(
      ([a, b]: readonly [number, number]) => [a === b, a !== b, a < b, a <= b],
    );
    const expected = [
      [false, true, true, true],
      [true, false, false, true],
      [false, true, false, false],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a !== b` holds where the numbers `a` and `b` differ. */
  it('uint32NotEquals', () => {
    const actual = [[2, 3] as const, [3, 3] as const, [4000000000, 2] as const].map(
      ([a, b]: readonly [number, number]) => [a === b, a !== b, a < b, a <= b],
    );
    const expected = [
      [false, true, true, true],
      [true, false, false, true],
      [false, true, false, false],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a < b` holds where `a` is less than `b`. */
  it('uint32LessThan', () => {
    const actual = [[2, 3] as const, [3, 3] as const, [4000000000, 2] as const].map(
      ([a, b]: readonly [number, number]) => [a === b, a !== b, a < b, a <= b],
    );
    const expected = [
      [false, true, true, true],
      [true, false, false, true],
      [false, true, false, false],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a <= b` holds where `a` is at most `b`. */
  it('uint32LessEqual', () => {
    const actual = [[2, 3] as const, [3, 3] as const, [4000000000, 2] as const].map(
      ([a, b]: readonly [number, number]) => [a === b, a !== b, a < b, a <= b],
    );
    const expected = [
      [false, true, true, true],
      [true, false, false, true],
      [false, true, false, false],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a & 255` is the remainder of the number `a` by 2^8. */
  it('uint32ToUInt8', () => {
    const actual = [0, 255, 256, 4294967301].map((number: number) => [
      number & 255,
      number & 255,
      number >>> 0,
      (number >>> 0) & 255,
    ]);
    const expected = [
      [0, 0, 0, 0],
      [255, 255, 255, 255],
      [0, 0, 256, 0],
      [5, 5, 5, 5],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that the number `a` is the float of the natural number `a`, below 2^53. */
  it('floatOfNatural', () => {
    const actual = [0, 3, 4503599627370497].map((n: number) => n);
    const expected = [0, 3, 4503599627370497];
    expect(actual).toEqual(expected);
  });

  /** Checks that `-a` is the negation of the float `a`. */
  it('floatNegate', () => {
    const actual = [
      [2.5, -0.5] as const,
      [0.1, 0.2] as const,
      [1, 0] as const,
      [-1, 0] as const,
      [0, 0] as const,
      [-0, 0] as const,
      [0, -0] as const,
      [0 / 0, 1] as const,
      [1, 0 / 0] as const,
      [1e300, 1e300] as const,
    ].map(([a, b]: readonly [number, number]) => [
      a + b,
      a - b,
      a * b,
      a / b,
      Math.min(a, b),
      Math.max(a, b),
      -a,
      Math.sqrt(a),
      Math.abs(a),
    ]);
    const expected = [
      [
        2, 3, -1.25, -5, -0.5, 2.5, -2.5, 1.5811388300841897613935316257993690669536590576171875,
        2.5,
      ],
      [
        0.3000000000000000444089209850062616169452667236328125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.02000000000000000388578058618804789148271083831787109375, 0.5,
        0.1000000000000000055511151231257827021181583404541015625,
        0.200000000000000011102230246251565404236316680908203125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.316227766016837941176476078908308409154415130615234375,
        0.1000000000000000055511151231257827021181583404541015625,
      ],
      [1, 1, 0, Number.POSITIVE_INFINITY, 0, 1, -1, 1, 1],
      [-1, -1, -0, -Number.POSITIVE_INFINITY, -1, 0, 1, Number.NaN, 1],
      [0, 0, 0, Number.NaN, 0, 0, -0, 0, 0],
      [0, -0, -0, Number.NaN, -0, 0, 0, -0, 0],
      [0, 0, -0, Number.NaN, -0, 0, -0, 0, 0],
      [
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
      ],
      [Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, -1, 1, 1],
      [
        Number(
          2000000000000000105009520510408840497408937162216318309831708231023604915977816391572742750160895728087408887665767756353885046470720861151289584369573413965696774401853151607475660467589576180118737906469941599890162238077935281760149305485560284989158517577640113685676231338944392773730918801080320n,
        ),
        0,
        Number.POSITIVE_INFINITY,
        1,
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        -Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          999999999999999980835596172437374590573120014030318793091164810154100112203678582976298268616221151962702060266176005440567032331208403948233373515776n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
      ],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a + b` is the sum of the floats. */
  it('floatAdd', () => {
    const actual = [
      [2.5, -0.5] as const,
      [0.1, 0.2] as const,
      [1, 0] as const,
      [-1, 0] as const,
      [0, 0] as const,
      [-0, 0] as const,
      [0, -0] as const,
      [0 / 0, 1] as const,
      [1, 0 / 0] as const,
      [1e300, 1e300] as const,
    ].map(([a, b]: readonly [number, number]) => [
      a + b,
      a - b,
      a * b,
      a / b,
      Math.min(a, b),
      Math.max(a, b),
      -a,
      Math.sqrt(a),
      Math.abs(a),
    ]);
    const expected = [
      [
        2, 3, -1.25, -5, -0.5, 2.5, -2.5, 1.5811388300841897613935316257993690669536590576171875,
        2.5,
      ],
      [
        0.3000000000000000444089209850062616169452667236328125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.02000000000000000388578058618804789148271083831787109375, 0.5,
        0.1000000000000000055511151231257827021181583404541015625,
        0.200000000000000011102230246251565404236316680908203125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.316227766016837941176476078908308409154415130615234375,
        0.1000000000000000055511151231257827021181583404541015625,
      ],
      [1, 1, 0, Number.POSITIVE_INFINITY, 0, 1, -1, 1, 1],
      [-1, -1, -0, -Number.POSITIVE_INFINITY, -1, 0, 1, Number.NaN, 1],
      [0, 0, 0, Number.NaN, 0, 0, -0, 0, 0],
      [0, -0, -0, Number.NaN, -0, 0, 0, -0, 0],
      [0, 0, -0, Number.NaN, -0, 0, -0, 0, 0],
      [
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
      ],
      [Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, -1, 1, 1],
      [
        Number(
          2000000000000000105009520510408840497408937162216318309831708231023604915977816391572742750160895728087408887665767756353885046470720861151289584369573413965696774401853151607475660467589576180118737906469941599890162238077935281760149305485560284989158517577640113685676231338944392773730918801080320n,
        ),
        0,
        Number.POSITIVE_INFINITY,
        1,
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        -Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          999999999999999980835596172437374590573120014030318793091164810154100112203678582976298268616221151962702060266176005440567032331208403948233373515776n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
      ],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a - b` is the difference of the floats. */
  it('floatSub', () => {
    const actual = [
      [2.5, -0.5] as const,
      [0.1, 0.2] as const,
      [1, 0] as const,
      [-1, 0] as const,
      [0, 0] as const,
      [-0, 0] as const,
      [0, -0] as const,
      [0 / 0, 1] as const,
      [1, 0 / 0] as const,
      [1e300, 1e300] as const,
    ].map(([a, b]: readonly [number, number]) => [
      a + b,
      a - b,
      a * b,
      a / b,
      Math.min(a, b),
      Math.max(a, b),
      -a,
      Math.sqrt(a),
      Math.abs(a),
    ]);
    const expected = [
      [
        2, 3, -1.25, -5, -0.5, 2.5, -2.5, 1.5811388300841897613935316257993690669536590576171875,
        2.5,
      ],
      [
        0.3000000000000000444089209850062616169452667236328125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.02000000000000000388578058618804789148271083831787109375, 0.5,
        0.1000000000000000055511151231257827021181583404541015625,
        0.200000000000000011102230246251565404236316680908203125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.316227766016837941176476078908308409154415130615234375,
        0.1000000000000000055511151231257827021181583404541015625,
      ],
      [1, 1, 0, Number.POSITIVE_INFINITY, 0, 1, -1, 1, 1],
      [-1, -1, -0, -Number.POSITIVE_INFINITY, -1, 0, 1, Number.NaN, 1],
      [0, 0, 0, Number.NaN, 0, 0, -0, 0, 0],
      [0, -0, -0, Number.NaN, -0, 0, 0, -0, 0],
      [0, 0, -0, Number.NaN, -0, 0, -0, 0, 0],
      [
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
      ],
      [Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, -1, 1, 1],
      [
        Number(
          2000000000000000105009520510408840497408937162216318309831708231023604915977816391572742750160895728087408887665767756353885046470720861151289584369573413965696774401853151607475660467589576180118737906469941599890162238077935281760149305485560284989158517577640113685676231338944392773730918801080320n,
        ),
        0,
        Number.POSITIVE_INFINITY,
        1,
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        -Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          999999999999999980835596172437374590573120014030318793091164810154100112203678582976298268616221151962702060266176005440567032331208403948233373515776n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
      ],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a * b` is the product of the floats. */
  it('floatMul', () => {
    const actual = [
      [2.5, -0.5] as const,
      [0.1, 0.2] as const,
      [1, 0] as const,
      [-1, 0] as const,
      [0, 0] as const,
      [-0, 0] as const,
      [0, -0] as const,
      [0 / 0, 1] as const,
      [1, 0 / 0] as const,
      [1e300, 1e300] as const,
    ].map(([a, b]: readonly [number, number]) => [
      a + b,
      a - b,
      a * b,
      a / b,
      Math.min(a, b),
      Math.max(a, b),
      -a,
      Math.sqrt(a),
      Math.abs(a),
    ]);
    const expected = [
      [
        2, 3, -1.25, -5, -0.5, 2.5, -2.5, 1.5811388300841897613935316257993690669536590576171875,
        2.5,
      ],
      [
        0.3000000000000000444089209850062616169452667236328125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.02000000000000000388578058618804789148271083831787109375, 0.5,
        0.1000000000000000055511151231257827021181583404541015625,
        0.200000000000000011102230246251565404236316680908203125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.316227766016837941176476078908308409154415130615234375,
        0.1000000000000000055511151231257827021181583404541015625,
      ],
      [1, 1, 0, Number.POSITIVE_INFINITY, 0, 1, -1, 1, 1],
      [-1, -1, -0, -Number.POSITIVE_INFINITY, -1, 0, 1, Number.NaN, 1],
      [0, 0, 0, Number.NaN, 0, 0, -0, 0, 0],
      [0, -0, -0, Number.NaN, -0, 0, 0, -0, 0],
      [0, 0, -0, Number.NaN, -0, 0, -0, 0, 0],
      [
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
      ],
      [Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, -1, 1, 1],
      [
        Number(
          2000000000000000105009520510408840497408937162216318309831708231023604915977816391572742750160895728087408887665767756353885046470720861151289584369573413965696774401853151607475660467589576180118737906469941599890162238077935281760149305485560284989158517577640113685676231338944392773730918801080320n,
        ),
        0,
        Number.POSITIVE_INFINITY,
        1,
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        -Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          999999999999999980835596172437374590573120014030318793091164810154100112203678582976298268616221151962702060266176005440567032331208403948233373515776n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
      ],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a / b` is the quotient of the floats. */
  it('floatDiv', () => {
    const actual = [
      [2.5, -0.5] as const,
      [0.1, 0.2] as const,
      [1, 0] as const,
      [-1, 0] as const,
      [0, 0] as const,
      [-0, 0] as const,
      [0, -0] as const,
      [0 / 0, 1] as const,
      [1, 0 / 0] as const,
      [1e300, 1e300] as const,
    ].map(([a, b]: readonly [number, number]) => [
      a + b,
      a - b,
      a * b,
      a / b,
      Math.min(a, b),
      Math.max(a, b),
      -a,
      Math.sqrt(a),
      Math.abs(a),
    ]);
    const expected = [
      [
        2, 3, -1.25, -5, -0.5, 2.5, -2.5, 1.5811388300841897613935316257993690669536590576171875,
        2.5,
      ],
      [
        0.3000000000000000444089209850062616169452667236328125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.02000000000000000388578058618804789148271083831787109375, 0.5,
        0.1000000000000000055511151231257827021181583404541015625,
        0.200000000000000011102230246251565404236316680908203125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.316227766016837941176476078908308409154415130615234375,
        0.1000000000000000055511151231257827021181583404541015625,
      ],
      [1, 1, 0, Number.POSITIVE_INFINITY, 0, 1, -1, 1, 1],
      [-1, -1, -0, -Number.POSITIVE_INFINITY, -1, 0, 1, Number.NaN, 1],
      [0, 0, 0, Number.NaN, 0, 0, -0, 0, 0],
      [0, -0, -0, Number.NaN, -0, 0, 0, -0, 0],
      [0, 0, -0, Number.NaN, -0, 0, -0, 0, 0],
      [
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
      ],
      [Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, -1, 1, 1],
      [
        Number(
          2000000000000000105009520510408840497408937162216318309831708231023604915977816391572742750160895728087408887665767756353885046470720861151289584369573413965696774401853151607475660467589576180118737906469941599890162238077935281760149305485560284989158517577640113685676231338944392773730918801080320n,
        ),
        0,
        Number.POSITIVE_INFINITY,
        1,
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        -Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          999999999999999980835596172437374590573120014030318793091164810154100112203678582976298268616221151962702060266176005440567032331208403948233373515776n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
      ],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a < b` holds where `a` is less than `b`. */
  it('floatLessThan', () => {
    const actual = [[1, 2] as const, [2, 2] as const, [0 / 0, 0 / 0] as const].map(
      ([a, b]: readonly [number, number]) => [a < b, a <= b, a === b, a !== b],
    );
    const expected = [
      [true, true, false, true],
      [false, true, true, false],
      [false, false, false, true],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a <= b` holds where `a` is at most `b`. */
  it('floatLessEqual', () => {
    const actual = [[1, 2] as const, [2, 2] as const, [0 / 0, 0 / 0] as const].map(
      ([a, b]: readonly [number, number]) => [a < b, a <= b, a === b, a !== b],
    );
    const expected = [
      [true, true, false, true],
      [false, true, true, false],
      [false, false, false, true],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a === b` holds where the numbers `a` and `b` are equal. */
  it('floatEquals', () => {
    const actual = [[1, 2] as const, [2, 2] as const, [0 / 0, 0 / 0] as const].map(
      ([a, b]: readonly [number, number]) => [a < b, a <= b, a === b, a !== b],
    );
    const expected = [
      [true, true, false, true],
      [false, true, true, false],
      [false, false, false, true],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a !== b` holds where the numbers `a` and `b` differ. */
  it('floatNotEquals', () => {
    const actual = [[1, 2] as const, [2, 2] as const, [0 / 0, 0 / 0] as const].map(
      ([a, b]: readonly [number, number]) => [a < b, a <= b, a === b, a !== b],
    );
    const expected = [
      [true, true, false, true],
      [false, true, true, false],
      [false, false, false, true],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Math.min(a, b)` is the lesser of the numbers `a` and `b`. */
  it('floatMin', () => {
    const actual = [
      [2.5, -0.5] as const,
      [0.1, 0.2] as const,
      [1, 0] as const,
      [-1, 0] as const,
      [0, 0] as const,
      [-0, 0] as const,
      [0, -0] as const,
      [0 / 0, 1] as const,
      [1, 0 / 0] as const,
      [1e300, 1e300] as const,
    ].map(([a, b]: readonly [number, number]) => [
      a + b,
      a - b,
      a * b,
      a / b,
      Math.min(a, b),
      Math.max(a, b),
      -a,
      Math.sqrt(a),
      Math.abs(a),
    ]);
    const expected = [
      [
        2, 3, -1.25, -5, -0.5, 2.5, -2.5, 1.5811388300841897613935316257993690669536590576171875,
        2.5,
      ],
      [
        0.3000000000000000444089209850062616169452667236328125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.02000000000000000388578058618804789148271083831787109375, 0.5,
        0.1000000000000000055511151231257827021181583404541015625,
        0.200000000000000011102230246251565404236316680908203125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.316227766016837941176476078908308409154415130615234375,
        0.1000000000000000055511151231257827021181583404541015625,
      ],
      [1, 1, 0, Number.POSITIVE_INFINITY, 0, 1, -1, 1, 1],
      [-1, -1, -0, -Number.POSITIVE_INFINITY, -1, 0, 1, Number.NaN, 1],
      [0, 0, 0, Number.NaN, 0, 0, -0, 0, 0],
      [0, -0, -0, Number.NaN, -0, 0, 0, -0, 0],
      [0, 0, -0, Number.NaN, -0, 0, -0, 0, 0],
      [
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
      ],
      [Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, -1, 1, 1],
      [
        Number(
          2000000000000000105009520510408840497408937162216318309831708231023604915977816391572742750160895728087408887665767756353885046470720861151289584369573413965696774401853151607475660467589576180118737906469941599890162238077935281760149305485560284989158517577640113685676231338944392773730918801080320n,
        ),
        0,
        Number.POSITIVE_INFINITY,
        1,
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        -Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          999999999999999980835596172437374590573120014030318793091164810154100112203678582976298268616221151962702060266176005440567032331208403948233373515776n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
      ],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Math.max(a, b)` is the greater of the numbers `a` and `b`. */
  it('floatMax', () => {
    const actual = [
      [2.5, -0.5] as const,
      [0.1, 0.2] as const,
      [1, 0] as const,
      [-1, 0] as const,
      [0, 0] as const,
      [-0, 0] as const,
      [0, -0] as const,
      [0 / 0, 1] as const,
      [1, 0 / 0] as const,
      [1e300, 1e300] as const,
    ].map(([a, b]: readonly [number, number]) => [
      a + b,
      a - b,
      a * b,
      a / b,
      Math.min(a, b),
      Math.max(a, b),
      -a,
      Math.sqrt(a),
      Math.abs(a),
    ]);
    const expected = [
      [
        2, 3, -1.25, -5, -0.5, 2.5, -2.5, 1.5811388300841897613935316257993690669536590576171875,
        2.5,
      ],
      [
        0.3000000000000000444089209850062616169452667236328125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.02000000000000000388578058618804789148271083831787109375, 0.5,
        0.1000000000000000055511151231257827021181583404541015625,
        0.200000000000000011102230246251565404236316680908203125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.316227766016837941176476078908308409154415130615234375,
        0.1000000000000000055511151231257827021181583404541015625,
      ],
      [1, 1, 0, Number.POSITIVE_INFINITY, 0, 1, -1, 1, 1],
      [-1, -1, -0, -Number.POSITIVE_INFINITY, -1, 0, 1, Number.NaN, 1],
      [0, 0, 0, Number.NaN, 0, 0, -0, 0, 0],
      [0, -0, -0, Number.NaN, -0, 0, 0, -0, 0],
      [0, 0, -0, Number.NaN, -0, 0, -0, 0, 0],
      [
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
      ],
      [Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, -1, 1, 1],
      [
        Number(
          2000000000000000105009520510408840497408937162216318309831708231023604915977816391572742750160895728087408887665767756353885046470720861151289584369573413965696774401853151607475660467589576180118737906469941599890162238077935281760149305485560284989158517577640113685676231338944392773730918801080320n,
        ),
        0,
        Number.POSITIVE_INFINITY,
        1,
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        -Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          999999999999999980835596172437374590573120014030318793091164810154100112203678582976298268616221151962702060266176005440567032331208403948233373515776n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
      ],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Math.floor(a)` is the float `a` rounded down. */
  it('floatFloor', () => {
    const actual = [2.5, -2.5, -0.4, 0.5, -0, 1 / 0, 0 / 0].map((float: number) =>
      Math.floor(float),
    );
    const expected = [2, -3, -1, 0, -0, Number.POSITIVE_INFINITY, Number.NaN];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Math.ceil(a)` is the float `a` rounded up. */
  it('floatCeil', () => {
    const actual = [2.5, -2.5, -0.4, 0.5, -0, 1 / 0, 0 / 0].map((float: number) =>
      Math.ceil(float),
    );
    const expected = [3, -2, -0, 1, -0, Number.POSITIVE_INFINITY, Number.NaN];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Math.sign(a) * Math.round(Math.abs(a))` is the float `a` rounded to the nearest integer, half away from 0. */
  it('floatRound', () => {
    const actual = [2.5, -2.5, -0.4, 0.5, -0, 1 / 0, 0 / 0].map(
      (float: number) => Math.sign(float) * Math.round(Math.abs(float)),
    );
    const expected = [3, -3, -0, 1, -0, Number.POSITIVE_INFINITY, Number.NaN];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Math.sqrt(a)` is the square root of the float `a`. */
  it('floatSqrt', () => {
    const actual = [
      [2.5, -0.5] as const,
      [0.1, 0.2] as const,
      [1, 0] as const,
      [-1, 0] as const,
      [0, 0] as const,
      [-0, 0] as const,
      [0, -0] as const,
      [0 / 0, 1] as const,
      [1, 0 / 0] as const,
      [1e300, 1e300] as const,
    ].map(([a, b]: readonly [number, number]) => [
      a + b,
      a - b,
      a * b,
      a / b,
      Math.min(a, b),
      Math.max(a, b),
      -a,
      Math.sqrt(a),
      Math.abs(a),
    ]);
    const expected = [
      [
        2, 3, -1.25, -5, -0.5, 2.5, -2.5, 1.5811388300841897613935316257993690669536590576171875,
        2.5,
      ],
      [
        0.3000000000000000444089209850062616169452667236328125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.02000000000000000388578058618804789148271083831787109375, 0.5,
        0.1000000000000000055511151231257827021181583404541015625,
        0.200000000000000011102230246251565404236316680908203125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.316227766016837941176476078908308409154415130615234375,
        0.1000000000000000055511151231257827021181583404541015625,
      ],
      [1, 1, 0, Number.POSITIVE_INFINITY, 0, 1, -1, 1, 1],
      [-1, -1, -0, -Number.POSITIVE_INFINITY, -1, 0, 1, Number.NaN, 1],
      [0, 0, 0, Number.NaN, 0, 0, -0, 0, 0],
      [0, -0, -0, Number.NaN, -0, 0, 0, -0, 0],
      [0, 0, -0, Number.NaN, -0, 0, -0, 0, 0],
      [
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
      ],
      [Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, -1, 1, 1],
      [
        Number(
          2000000000000000105009520510408840497408937162216318309831708231023604915977816391572742750160895728087408887665767756353885046470720861151289584369573413965696774401853151607475660467589576180118737906469941599890162238077935281760149305485560284989158517577640113685676231338944392773730918801080320n,
        ),
        0,
        Number.POSITIVE_INFINITY,
        1,
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        -Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          999999999999999980835596172437374590573120014030318793091164810154100112203678582976298268616221151962702060266176005440567032331208403948233373515776n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
      ],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Math.abs(a)` is the absolute value of the float `a`. */
  it('floatAbsolute', () => {
    const actual = [
      [2.5, -0.5] as const,
      [0.1, 0.2] as const,
      [1, 0] as const,
      [-1, 0] as const,
      [0, 0] as const,
      [-0, 0] as const,
      [0, -0] as const,
      [0 / 0, 1] as const,
      [1, 0 / 0] as const,
      [1e300, 1e300] as const,
    ].map(([a, b]: readonly [number, number]) => [
      a + b,
      a - b,
      a * b,
      a / b,
      Math.min(a, b),
      Math.max(a, b),
      -a,
      Math.sqrt(a),
      Math.abs(a),
    ]);
    const expected = [
      [
        2, 3, -1.25, -5, -0.5, 2.5, -2.5, 1.5811388300841897613935316257993690669536590576171875,
        2.5,
      ],
      [
        0.3000000000000000444089209850062616169452667236328125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.02000000000000000388578058618804789148271083831787109375, 0.5,
        0.1000000000000000055511151231257827021181583404541015625,
        0.200000000000000011102230246251565404236316680908203125,
        -0.1000000000000000055511151231257827021181583404541015625,
        0.316227766016837941176476078908308409154415130615234375,
        0.1000000000000000055511151231257827021181583404541015625,
      ],
      [1, 1, 0, Number.POSITIVE_INFINITY, 0, 1, -1, 1, 1],
      [-1, -1, -0, -Number.POSITIVE_INFINITY, -1, 0, 1, Number.NaN, 1],
      [0, 0, 0, Number.NaN, 0, 0, -0, 0, 0],
      [0, -0, -0, Number.NaN, -0, 0, 0, -0, 0],
      [0, 0, -0, Number.NaN, -0, 0, -0, 0, 0],
      [
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
        Number.NaN,
      ],
      [Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, Number.NaN, -1, 1, 1],
      [
        Number(
          2000000000000000105009520510408840497408937162216318309831708231023604915977816391572742750160895728087408887665767756353885046470720861151289584369573413965696774401853151607475660467589576180118737906469941599890162238077935281760149305485560284989158517577640113685676231338944392773730918801080320n,
        ),
        0,
        Number.POSITIVE_INFINITY,
        1,
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        -Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
        Number(
          999999999999999980835596172437374590573120014030318793091164810154100112203678582976298268616221151962702060266176005440567032331208403948233373515776n,
        ),
        Number(
          1000000000000000052504760255204420248704468581108159154915854115511802457988908195786371375080447864043704443832883878176942523235360430575644792184786706982848387200926575803737830233794788090059368953234970799945081119038967640880074652742780142494579258788820056842838115669472196386865459400540160n,
        ),
      ],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `0 <= a ? (a < 256 ? a >>> 0 : 255) : 0` is the float `a` truncated and bounded to the integers from 0 to 255, and 0 where `a` is NaN. */
  it('floatToUInt8', () => {
    const actual = [
      255.9,
      256,
      300.7,
      4294967295.9,
      4294967296,
      -0,
      -3,
      1 / 0,
      -1 / 0,
      1e20,
      0 / 0,
    ].map(
      (x: number): readonly [number, number] =>
        [
          0 <= x ? (x < 256 ? x >>> 0 : 255) : 0,
          0 <= x ? (x < 4294967296 ? x >>> 0 : 4294967295) : 0,
        ] as const,
    );
    const expected = [
      [255, 255],
      [255, 256],
      [255, 300],
      [255, 4294967295],
      [255, 4294967295],
      [0, 0],
      [0, 0],
      [255, 4294967295],
      [0, 0],
      [255, 4294967295],
      [0, 0],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `0 <= a ? (a < 4294967296 ? a >>> 0 : 4294967295) : 0` is the float `a` truncated and bounded to the integers from 0 to 2^32 - 1, and 0 where `a` is NaN. */
  it('floatToUInt32', () => {
    const actual = [
      255.9,
      256,
      300.7,
      4294967295.9,
      4294967296,
      -0,
      -3,
      1 / 0,
      -1 / 0,
      1e20,
      0 / 0,
    ].map(
      (x: number): readonly [number, number] =>
        [
          0 <= x ? (x < 256 ? x >>> 0 : 255) : 0,
          0 <= x ? (x < 4294967296 ? x >>> 0 : 4294967295) : 0,
        ] as const,
    );
    const expected = [
      [255, 255],
      [255, 256],
      [255, 300],
      [255, 4294967295],
      [255, 4294967295],
      [0, 0],
      [0, 0],
      [255, 4294967295],
      [0, 0],
      [255, 4294967295],
      [0, 0],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that byteArrayEmpty. */
  it('byteArrayEmpty', () => {
    const actual = [
      Uint8Array.of(),
      Uint8Array.from(globalThis.Array.from(Uint8Array.of()).concat([4])),
      ((array: Uint8Array, index: number, value: number): Uint8Array => {
        if (index < array.length) {
          const copy = array.slice();
          copy[index] = value;
          return copy;
        } else {
          return array;
        }
      })(Uint8Array.from([0, 2, 255]), 0, 9),
    ];
    const expected = [Uint8Array.from([]), Uint8Array.from([4]), Uint8Array.from([9, 2, 255])];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Uint8Array.from(a)` holds the elements of the array `a`, in order. */
  it('byteArrayOfArray', () => {
    const actual = [
      Uint8Array.of(),
      Uint8Array.from(globalThis.Array.from(Uint8Array.of()).concat([4])),
      Uint8Array.from([0, 2, 255]),
    ].map(
      (
        bytes: Uint8Array,
      ): readonly [
        number,
        readonly [
          number,
          readonly [
            number,
            readonly [number, readonly [number, readonly [number, readonly [number, number]]]],
          ],
        ],
      ] =>
        [
          bytes.length,
          [
            Uint8Array.from(globalThis.Array.from(bytes).concat([7]))[0] ?? 0,
            [
              Uint8Array.from(globalThis.Array.from(bytes).concat([7]))[bytes.length] ?? 0,
              [
                ((array: Uint8Array, index: number, value: number): Uint8Array => {
                  if (index < array.length) {
                    const copy = array.slice();
                    copy[index] = value;
                    return copy;
                  } else {
                    return array;
                  }
                })(bytes, 0, 9)[0] ?? 0,
                [
                  bytes[0] ?? 0,
                  [
                    bytes[bytes.length] ?? 0,
                    [
                      ((array: Uint8Array, index: number, value: number): Uint8Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(bytes, bytes.length, 9).length,
                      ((array: Uint8Array, index: number, value: number): Uint8Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(bytes, bytes.length, 9)[0] ?? 0,
                    ] as const,
                  ] as const,
                ] as const,
              ] as const,
            ] as const,
          ] as const,
        ] as const,
    );
    const expected = [
      [0, [7, [7, [0, [0, [0, [0, 0]]]]]]],
      [1, [4, [7, [9, [4, [0, [1, 4]]]]]]],
      [3, [0, [7, [9, [0, [0, [3, 0]]]]]]],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Uint8Array.from(a)` holds the elements of the array `a`, in order. */
  it('byteArrayOfArray', () => {
    const actual = [
      Uint8Array.of(),
      Uint8Array.from(globalThis.Array.from(Uint8Array.of()).concat([4])),
      ((array: Uint8Array, index: number, value: number): Uint8Array => {
        if (index < array.length) {
          const copy = array.slice();
          copy[index] = value;
          return copy;
        } else {
          return array;
        }
      })(Uint8Array.from([0, 2, 255]), 0, 9),
    ];
    const expected = [Uint8Array.from([]), Uint8Array.from([4]), Uint8Array.from([9, 2, 255])];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a.length` is the number of the elements of the typed array `a`. */
  it('byteArraySize', () => {
    const actual = [
      Uint8Array.of(),
      Uint8Array.from(globalThis.Array.from(Uint8Array.of()).concat([4])),
      Uint8Array.from([0, 2, 255]),
    ].map(
      (
        bytes: Uint8Array,
      ): readonly [
        number,
        readonly [
          number,
          readonly [
            number,
            readonly [number, readonly [number, readonly [number, readonly [number, number]]]],
          ],
        ],
      ] =>
        [
          bytes.length,
          [
            Uint8Array.from(globalThis.Array.from(bytes).concat([7]))[0] ?? 0,
            [
              Uint8Array.from(globalThis.Array.from(bytes).concat([7]))[bytes.length] ?? 0,
              [
                ((array: Uint8Array, index: number, value: number): Uint8Array => {
                  if (index < array.length) {
                    const copy = array.slice();
                    copy[index] = value;
                    return copy;
                  } else {
                    return array;
                  }
                })(bytes, 0, 9)[0] ?? 0,
                [
                  bytes[0] ?? 0,
                  [
                    bytes[bytes.length] ?? 0,
                    [
                      ((array: Uint8Array, index: number, value: number): Uint8Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(bytes, bytes.length, 9).length,
                      ((array: Uint8Array, index: number, value: number): Uint8Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(bytes, bytes.length, 9)[0] ?? 0,
                    ] as const,
                  ] as const,
                ] as const,
              ] as const,
            ] as const,
          ] as const,
        ] as const,
    );
    const expected = [
      [0, [7, [7, [0, [0, [0, [0, 0]]]]]]],
      [1, [4, [7, [9, [4, [0, [1, 4]]]]]]],
      [3, [0, [7, [9, [0, [0, [3, 0]]]]]]],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a[i] ?? 0` is the element of the typed array `a` at `i`, and 0 where `i` lies beyond its end. */
  it('byteArrayGet', () => {
    const actual = [
      Uint8Array.of(),
      Uint8Array.from(globalThis.Array.from(Uint8Array.of()).concat([4])),
      Uint8Array.from([0, 2, 255]),
    ].map(
      (
        bytes: Uint8Array,
      ): readonly [
        number,
        readonly [
          number,
          readonly [
            number,
            readonly [number, readonly [number, readonly [number, readonly [number, number]]]],
          ],
        ],
      ] =>
        [
          bytes.length,
          [
            Uint8Array.from(globalThis.Array.from(bytes).concat([7]))[0] ?? 0,
            [
              Uint8Array.from(globalThis.Array.from(bytes).concat([7]))[bytes.length] ?? 0,
              [
                ((array: Uint8Array, index: number, value: number): Uint8Array => {
                  if (index < array.length) {
                    const copy = array.slice();
                    copy[index] = value;
                    return copy;
                  } else {
                    return array;
                  }
                })(bytes, 0, 9)[0] ?? 0,
                [
                  bytes[0] ?? 0,
                  [
                    bytes[bytes.length] ?? 0,
                    [
                      ((array: Uint8Array, index: number, value: number): Uint8Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(bytes, bytes.length, 9).length,
                      ((array: Uint8Array, index: number, value: number): Uint8Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(bytes, bytes.length, 9)[0] ?? 0,
                    ] as const,
                  ] as const,
                ] as const,
              ] as const,
            ] as const,
          ] as const,
        ] as const,
    );
    const expected = [
      [0, [7, [7, [0, [0, [0, [0, 0]]]]]]],
      [1, [4, [7, [9, [4, [0, [1, 4]]]]]]],
      [3, [0, [7, [9, [0, [0, [3, 0]]]]]]],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Uint8Array.from(Array.from(a).concat([b]))` holds the elements of `a` followed by `b`. */
  it('byteArrayPush', () => {
    const actual = [
      Uint8Array.of(),
      Uint8Array.from(globalThis.Array.from(Uint8Array.of()).concat([4])),
      Uint8Array.from([0, 2, 255]),
    ].map(
      (
        bytes: Uint8Array,
      ): readonly [
        number,
        readonly [
          number,
          readonly [
            number,
            readonly [number, readonly [number, readonly [number, readonly [number, number]]]],
          ],
        ],
      ] =>
        [
          bytes.length,
          [
            Uint8Array.from(globalThis.Array.from(bytes).concat([7]))[0] ?? 0,
            [
              Uint8Array.from(globalThis.Array.from(bytes).concat([7]))[bytes.length] ?? 0,
              [
                ((array: Uint8Array, index: number, value: number): Uint8Array => {
                  if (index < array.length) {
                    const copy = array.slice();
                    copy[index] = value;
                    return copy;
                  } else {
                    return array;
                  }
                })(bytes, 0, 9)[0] ?? 0,
                [
                  bytes[0] ?? 0,
                  [
                    bytes[bytes.length] ?? 0,
                    [
                      ((array: Uint8Array, index: number, value: number): Uint8Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(bytes, bytes.length, 9).length,
                      ((array: Uint8Array, index: number, value: number): Uint8Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(bytes, bytes.length, 9)[0] ?? 0,
                    ] as const,
                  ] as const,
                ] as const,
              ] as const,
            ] as const,
          ] as const,
        ] as const,
    );
    const expected = [
      [0, [7, [7, [0, [0, [0, [0, 0]]]]]]],
      [1, [4, [7, [9, [4, [0, [1, 4]]]]]]],
      [3, [0, [7, [9, [0, [0, [3, 0]]]]]]],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Uint8Array.from(Array.from(a).concat([b]))` holds the elements of `a` followed by `b`. */
  it('byteArrayPush', () => {
    const actual = [
      Uint8Array.of(),
      Uint8Array.from(globalThis.Array.from(Uint8Array.of()).concat([4])),
      ((array: Uint8Array, index: number, value: number): Uint8Array => {
        if (index < array.length) {
          const copy = array.slice();
          copy[index] = value;
          return copy;
        } else {
          return array;
        }
      })(Uint8Array.from([0, 2, 255]), 0, 9),
    ];
    const expected = [Uint8Array.from([]), Uint8Array.from([4]), Uint8Array.from([9, 2, 255])];
    expect(actual).toEqual(expected);
  });

  /** Checks that a copy of `a` via `slice()` with `copy[i] = c` holds `c` at `i` when `i < a.length`, and `a` where `i` lies beyond its end. */
  it('byteArraySet', () => {
    const actual = [
      Uint8Array.of(),
      Uint8Array.from(globalThis.Array.from(Uint8Array.of()).concat([4])),
      Uint8Array.from([0, 2, 255]),
    ].map(
      (
        bytes: Uint8Array,
      ): readonly [
        number,
        readonly [
          number,
          readonly [
            number,
            readonly [number, readonly [number, readonly [number, readonly [number, number]]]],
          ],
        ],
      ] =>
        [
          bytes.length,
          [
            Uint8Array.from(globalThis.Array.from(bytes).concat([7]))[0] ?? 0,
            [
              Uint8Array.from(globalThis.Array.from(bytes).concat([7]))[bytes.length] ?? 0,
              [
                ((array: Uint8Array, index: number, value: number): Uint8Array => {
                  if (index < array.length) {
                    const copy = array.slice();
                    copy[index] = value;
                    return copy;
                  } else {
                    return array;
                  }
                })(bytes, 0, 9)[0] ?? 0,
                [
                  bytes[0] ?? 0,
                  [
                    bytes[bytes.length] ?? 0,
                    [
                      ((array: Uint8Array, index: number, value: number): Uint8Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(bytes, bytes.length, 9).length,
                      ((array: Uint8Array, index: number, value: number): Uint8Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(bytes, bytes.length, 9)[0] ?? 0,
                    ] as const,
                  ] as const,
                ] as const,
              ] as const,
            ] as const,
          ] as const,
        ] as const,
    );
    const expected = [
      [0, [7, [7, [0, [0, [0, [0, 0]]]]]]],
      [1, [4, [7, [9, [4, [0, [1, 4]]]]]]],
      [3, [0, [7, [9, [0, [0, [3, 0]]]]]]],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that a copy of `a` via `slice()` with `copy[i] = c` holds `c` at `i` when `i < a.length`, and `a` where `i` lies beyond its end. */
  it('byteArraySet', () => {
    const actual = [
      Uint8Array.of(),
      Uint8Array.from(globalThis.Array.from(Uint8Array.of()).concat([4])),
      ((array: Uint8Array, index: number, value: number): Uint8Array => {
        if (index < array.length) {
          const copy = array.slice();
          copy[index] = value;
          return copy;
        } else {
          return array;
        }
      })(Uint8Array.from([0, 2, 255]), 0, 9),
    ];
    const expected = [Uint8Array.from([]), Uint8Array.from([4]), Uint8Array.from([9, 2, 255])];
    expect(actual).toEqual(expected);
  });

  /** Checks that floatArrayEmpty. */
  it('floatArrayEmpty', () => {
    const actual = [
      Float64Array.of(),
      Float64Array.from(globalThis.Array.from(Float64Array.of()).concat([4])),
      ((array: Float64Array, index: number, value: number): Float64Array => {
        if (index < array.length) {
          const copy = array.slice();
          copy[index] = value;
          return copy;
        } else {
          return array;
        }
      })(Float64Array.from([0.5, 2.5]), 0, 9),
    ];
    const expected = [Float64Array.from([]), Float64Array.from([4]), Float64Array.from([9, 2.5])];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Float64Array.from(a)` holds the elements of the array `a`, in order. */
  it('floatArrayOfArray', () => {
    const actual = [
      Float64Array.of(),
      Float64Array.from(globalThis.Array.from(Float64Array.of()).concat([4])),
      Float64Array.from([-0, 2.5]),
    ].map(
      (
        floats: Float64Array,
      ): readonly [
        number,
        readonly [
          number,
          readonly [
            number,
            readonly [number, readonly [number, readonly [number, readonly [number, number]]]],
          ],
        ],
      ] =>
        [
          floats.length,
          [
            Float64Array.from(globalThis.Array.from(floats).concat([7]))[0] ?? 0,
            [
              Float64Array.from(globalThis.Array.from(floats).concat([7]))[floats.length] ?? 0,
              [
                ((array: Float64Array, index: number, value: number): Float64Array => {
                  if (index < array.length) {
                    const copy = array.slice();
                    copy[index] = value;
                    return copy;
                  } else {
                    return array;
                  }
                })(floats, 0, 9)[0] ?? 0,
                [
                  floats[0] ?? 0,
                  [
                    floats[floats.length] ?? 0,
                    [
                      ((array: Float64Array, index: number, value: number): Float64Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(floats, floats.length, 9).length,
                      ((array: Float64Array, index: number, value: number): Float64Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(floats, floats.length, 9)[0] ?? 0,
                    ] as const,
                  ] as const,
                ] as const,
              ] as const,
            ] as const,
          ] as const,
        ] as const,
    );
    const expected = [
      [0, [7, [7, [0, [0, [0, [0, 0]]]]]]],
      [1, [4, [7, [9, [4, [0, [1, 4]]]]]]],
      [2, [-0, [7, [9, [-0, [0, [2, -0]]]]]]],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Float64Array.from(a)` holds the elements of the array `a`, in order. */
  it('floatArrayOfArray', () => {
    const actual = [
      Float64Array.of(),
      Float64Array.from(globalThis.Array.from(Float64Array.of()).concat([4])),
      ((array: Float64Array, index: number, value: number): Float64Array => {
        if (index < array.length) {
          const copy = array.slice();
          copy[index] = value;
          return copy;
        } else {
          return array;
        }
      })(Float64Array.from([0.5, 2.5]), 0, 9),
    ];
    const expected = [Float64Array.from([]), Float64Array.from([4]), Float64Array.from([9, 2.5])];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a.length` is the number of the elements of the typed array `a`. */
  it('floatArraySize', () => {
    const actual = [
      Float64Array.of(),
      Float64Array.from(globalThis.Array.from(Float64Array.of()).concat([4])),
      Float64Array.from([-0, 2.5]),
    ].map(
      (
        floats: Float64Array,
      ): readonly [
        number,
        readonly [
          number,
          readonly [
            number,
            readonly [number, readonly [number, readonly [number, readonly [number, number]]]],
          ],
        ],
      ] =>
        [
          floats.length,
          [
            Float64Array.from(globalThis.Array.from(floats).concat([7]))[0] ?? 0,
            [
              Float64Array.from(globalThis.Array.from(floats).concat([7]))[floats.length] ?? 0,
              [
                ((array: Float64Array, index: number, value: number): Float64Array => {
                  if (index < array.length) {
                    const copy = array.slice();
                    copy[index] = value;
                    return copy;
                  } else {
                    return array;
                  }
                })(floats, 0, 9)[0] ?? 0,
                [
                  floats[0] ?? 0,
                  [
                    floats[floats.length] ?? 0,
                    [
                      ((array: Float64Array, index: number, value: number): Float64Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(floats, floats.length, 9).length,
                      ((array: Float64Array, index: number, value: number): Float64Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(floats, floats.length, 9)[0] ?? 0,
                    ] as const,
                  ] as const,
                ] as const,
              ] as const,
            ] as const,
          ] as const,
        ] as const,
    );
    const expected = [
      [0, [7, [7, [0, [0, [0, [0, 0]]]]]]],
      [1, [4, [7, [9, [4, [0, [1, 4]]]]]]],
      [2, [-0, [7, [9, [-0, [0, [2, -0]]]]]]],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a[i] ?? 0` is the element of the typed array `a` at `i`, and 0 where `i` lies beyond its end. */
  it('floatArrayGet', () => {
    const actual = [
      Float64Array.of(),
      Float64Array.from(globalThis.Array.from(Float64Array.of()).concat([4])),
      Float64Array.from([-0, 2.5]),
    ].map(
      (
        floats: Float64Array,
      ): readonly [
        number,
        readonly [
          number,
          readonly [
            number,
            readonly [number, readonly [number, readonly [number, readonly [number, number]]]],
          ],
        ],
      ] =>
        [
          floats.length,
          [
            Float64Array.from(globalThis.Array.from(floats).concat([7]))[0] ?? 0,
            [
              Float64Array.from(globalThis.Array.from(floats).concat([7]))[floats.length] ?? 0,
              [
                ((array: Float64Array, index: number, value: number): Float64Array => {
                  if (index < array.length) {
                    const copy = array.slice();
                    copy[index] = value;
                    return copy;
                  } else {
                    return array;
                  }
                })(floats, 0, 9)[0] ?? 0,
                [
                  floats[0] ?? 0,
                  [
                    floats[floats.length] ?? 0,
                    [
                      ((array: Float64Array, index: number, value: number): Float64Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(floats, floats.length, 9).length,
                      ((array: Float64Array, index: number, value: number): Float64Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(floats, floats.length, 9)[0] ?? 0,
                    ] as const,
                  ] as const,
                ] as const,
              ] as const,
            ] as const,
          ] as const,
        ] as const,
    );
    const expected = [
      [0, [7, [7, [0, [0, [0, [0, 0]]]]]]],
      [1, [4, [7, [9, [4, [0, [1, 4]]]]]]],
      [2, [-0, [7, [9, [-0, [0, [2, -0]]]]]]],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Float64Array.from(Array.from(a).concat([b]))` holds the elements of `a` followed by `b`. */
  it('floatArrayPush', () => {
    const actual = [
      Float64Array.of(),
      Float64Array.from(globalThis.Array.from(Float64Array.of()).concat([4])),
      Float64Array.from([-0, 2.5]),
    ].map(
      (
        floats: Float64Array,
      ): readonly [
        number,
        readonly [
          number,
          readonly [
            number,
            readonly [number, readonly [number, readonly [number, readonly [number, number]]]],
          ],
        ],
      ] =>
        [
          floats.length,
          [
            Float64Array.from(globalThis.Array.from(floats).concat([7]))[0] ?? 0,
            [
              Float64Array.from(globalThis.Array.from(floats).concat([7]))[floats.length] ?? 0,
              [
                ((array: Float64Array, index: number, value: number): Float64Array => {
                  if (index < array.length) {
                    const copy = array.slice();
                    copy[index] = value;
                    return copy;
                  } else {
                    return array;
                  }
                })(floats, 0, 9)[0] ?? 0,
                [
                  floats[0] ?? 0,
                  [
                    floats[floats.length] ?? 0,
                    [
                      ((array: Float64Array, index: number, value: number): Float64Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(floats, floats.length, 9).length,
                      ((array: Float64Array, index: number, value: number): Float64Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(floats, floats.length, 9)[0] ?? 0,
                    ] as const,
                  ] as const,
                ] as const,
              ] as const,
            ] as const,
          ] as const,
        ] as const,
    );
    const expected = [
      [0, [7, [7, [0, [0, [0, [0, 0]]]]]]],
      [1, [4, [7, [9, [4, [0, [1, 4]]]]]]],
      [2, [-0, [7, [9, [-0, [0, [2, -0]]]]]]],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Float64Array.from(Array.from(a).concat([b]))` holds the elements of `a` followed by `b`. */
  it('floatArrayPush', () => {
    const actual = [
      Float64Array.of(),
      Float64Array.from(globalThis.Array.from(Float64Array.of()).concat([4])),
      ((array: Float64Array, index: number, value: number): Float64Array => {
        if (index < array.length) {
          const copy = array.slice();
          copy[index] = value;
          return copy;
        } else {
          return array;
        }
      })(Float64Array.from([0.5, 2.5]), 0, 9),
    ];
    const expected = [Float64Array.from([]), Float64Array.from([4]), Float64Array.from([9, 2.5])];
    expect(actual).toEqual(expected);
  });

  /** Checks that a copy of `a` via `slice()` with `copy[i] = c` holds `c` at `i` when `i < a.length`, and `a` where `i` lies beyond its end. */
  it('floatArraySet', () => {
    const actual = [
      Float64Array.of(),
      Float64Array.from(globalThis.Array.from(Float64Array.of()).concat([4])),
      Float64Array.from([-0, 2.5]),
    ].map(
      (
        floats: Float64Array,
      ): readonly [
        number,
        readonly [
          number,
          readonly [
            number,
            readonly [number, readonly [number, readonly [number, readonly [number, number]]]],
          ],
        ],
      ] =>
        [
          floats.length,
          [
            Float64Array.from(globalThis.Array.from(floats).concat([7]))[0] ?? 0,
            [
              Float64Array.from(globalThis.Array.from(floats).concat([7]))[floats.length] ?? 0,
              [
                ((array: Float64Array, index: number, value: number): Float64Array => {
                  if (index < array.length) {
                    const copy = array.slice();
                    copy[index] = value;
                    return copy;
                  } else {
                    return array;
                  }
                })(floats, 0, 9)[0] ?? 0,
                [
                  floats[0] ?? 0,
                  [
                    floats[floats.length] ?? 0,
                    [
                      ((array: Float64Array, index: number, value: number): Float64Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(floats, floats.length, 9).length,
                      ((array: Float64Array, index: number, value: number): Float64Array => {
                        if (index < array.length) {
                          const copy = array.slice();
                          copy[index] = value;
                          return copy;
                        } else {
                          return array;
                        }
                      })(floats, floats.length, 9)[0] ?? 0,
                    ] as const,
                  ] as const,
                ] as const,
              ] as const,
            ] as const,
          ] as const,
        ] as const,
    );
    const expected = [
      [0, [7, [7, [0, [0, [0, [0, 0]]]]]]],
      [1, [4, [7, [9, [4, [0, [1, 4]]]]]]],
      [2, [-0, [7, [9, [-0, [0, [2, -0]]]]]]],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that a copy of `a` via `slice()` with `copy[i] = c` holds `c` at `i` when `i < a.length`, and `a` where `i` lies beyond its end. */
  it('floatArraySet', () => {
    const actual = [
      Float64Array.of(),
      Float64Array.from(globalThis.Array.from(Float64Array.of()).concat([4])),
      ((array: Float64Array, index: number, value: number): Float64Array => {
        if (index < array.length) {
          const copy = array.slice();
          copy[index] = value;
          return copy;
        } else {
          return array;
        }
      })(Float64Array.from([0.5, 2.5]), 0, 9),
    ];
    const expected = [Float64Array.from([]), Float64Array.from([4]), Float64Array.from([9, 2.5])];
    expect(actual).toEqual(expected);
  });

  /** Checks that `xs[i] ?? d` is the element of the array `xs` at `i`, where no element is `null` or `undefined`, and the default `d` of its elements where `i` lies beyond its end. */
  it('arrayGet', () => {
    const actual = [[0, 2, 3], [4]].map(
      (
        numbers: ReadonlyArray<number>,
      ): readonly [number, readonly [number, readonly [number, number]]] =>
        [
          (numbers[0] ?? 0) + 1,
          [
            numbers.length,
            [Option.getOrElse(Array.get(numbers, 1), () => 9), numbers[1] ?? 0] as const,
          ] as const,
        ] as const,
    );
    const expected = [
      [1, [3, [2, 2]]],
      [5, [1, [9, 0]]],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `Array.get(xs, i)` holds the element of `xs` at `i`, and none where `i` lies beyond its end. */
  it('arrayGetOption', () => {
    const actual = [[0, 2, 3], [4]].map(
      (
        numbers: ReadonlyArray<number>,
      ): readonly [number, readonly [number, readonly [number, number]]] =>
        [
          (numbers[0] ?? 0) + 1,
          [
            numbers.length,
            [Option.getOrElse(Array.get(numbers, 1), () => 9), numbers[1] ?? 0] as const,
          ] as const,
        ] as const,
    );
    const expected = [
      [1, [3, [2, 2]]],
      [5, [1, [9, 0]]],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that `a.length` is the number of the elements of the array `a`. */
  it('arraySize', () => {
    const actual = [[0, 2, 3], [4]].map(
      (
        numbers: ReadonlyArray<number>,
      ): readonly [number, readonly [number, readonly [number, number]]] =>
        [
          (numbers[0] ?? 0) + 1,
          [
            numbers.length,
            [Option.getOrElse(Array.get(numbers, 1), () => 9), numbers[1] ?? 0] as const,
          ] as const,
        ] as const,
    );
    const expected = [
      [1, [3, [2, 2]]],
      [5, [1, [9, 0]]],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that Math.fround. */
  it('floatFround', () => {
    const actual = [
      0,
      -0,
      1.0000000596046448,
      16777217,
      0.0000000000000000000000000000000000000000000001,
      1e39,
      0 / 0,
    ].map((x: number) => Math.fround(x));
    const expected = [0, -0, 1, 16777216, 0, Number.POSITIVE_INFINITY, Number.NaN];
    expect(actual).toEqual(expected);
  });

  /** Checks that Math.trunc. */
  it('floatTrunc', () => {
    const actual = [-0, -0.25, 1.5, 9007199254740991, 9007199254740992, 1 / 0, 0 / 0].map(
      (x: number) =>
        Math.trunc(x) +
        (Number.isFinite(x)
          ? Number.isInteger(x)
            ? Number.isSafeInteger(x)
              ? 10
              : 20
            : 30
          : 40),
    );
    const expected = [
      10,
      30,
      31,
      Number(9007199254741000n),
      Number(9007199254741012n),
      Number.POSITIVE_INFINITY,
      Number.NaN,
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that Number.isFinite. */
  it('floatIsFinite', () => {
    const actual = [-0, -0.25, 1.5, 9007199254740991, 9007199254740992, 1 / 0, 0 / 0].map(
      (x: number) =>
        Math.trunc(x) +
        (Number.isFinite(x)
          ? Number.isInteger(x)
            ? Number.isSafeInteger(x)
              ? 10
              : 20
            : 30
          : 40),
    );
    const expected = [
      10,
      30,
      31,
      Number(9007199254741000n),
      Number(9007199254741012n),
      Number.POSITIVE_INFINITY,
      Number.NaN,
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that Number.isInteger. */
  it('floatIsInteger', () => {
    const actual = [-0, -0.25, 1.5, 9007199254740991, 9007199254740992, 1 / 0, 0 / 0].map(
      (x: number) =>
        Math.trunc(x) +
        (Number.isFinite(x)
          ? Number.isInteger(x)
            ? Number.isSafeInteger(x)
              ? 10
              : 20
            : 30
          : 40),
    );
    const expected = [
      10,
      30,
      31,
      Number(9007199254741000n),
      Number(9007199254741012n),
      Number.POSITIVE_INFINITY,
      Number.NaN,
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that Number.isSafeInteger. */
  it('floatIsSafeInteger', () => {
    const actual = [-0, -0.25, 1.5, 9007199254740991, 9007199254740992, 1 / 0, 0 / 0].map(
      (x: number) =>
        Math.trunc(x) +
        (Number.isFinite(x)
          ? Number.isInteger(x)
            ? Number.isSafeInteger(x)
              ? 10
              : 20
            : 30
          : 40),
    );
    const expected = [
      10,
      30,
      31,
      Number(9007199254741000n),
      Number(9007199254741012n),
      Number.POSITIVE_INFINITY,
      Number.NaN,
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that Math.clz32. */
  it('uint32Clz', () => {
    const actual = [
      [0, 31] as const,
      [4294967295, 0] as const,
      [2147483648, 1] as const,
      [65537, 65537] as const,
    ].map(([x, y]: readonly [number, number]) => {
      const a = x | 0;
      const b = y | 0;
      return [a & b, a | b, a ^ b, a << b, ~a, Math.imul(a, b), a >>> 0, Math.clz32(x)];
    });
    const expected = [
      [0, 31, 31, 0, -1, 0, 0, 32],
      [0, -1, -1, -1, 0, 0, 4294967295, 0],
      [0, -2147483647, -2147483647, 0, 2147483647, -2147483648, 2147483648, 0],
      [65537, 65537, 0, 131074, -65538, 131073, 65537, 15],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that Math.fround. */
  it('floatToFloat32', () => {
    const actual = [0, 1, 2].map((i: number) => {
      const xs = (() => {
        const $k0_n = 2;
        const $k0_out = new Float64Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = $k0_i + 16777216;
        }
        return $k0_out;
      })();
      const ys = (() => {
        const $k0_n = 2;
        const $k0_out = new Float32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = Math.fround(xs[$k0_i] ?? 0);
        }
        return $k0_out;
      })();
      return (ys[i] ?? 0) + ys.length;
    });
    const expected = [16777218, 16777218, 2];
    expect(actual).toEqual(expected);
  });

  /** Checks that Exact widening to binary64. */
  it('float32ToFloat', () => {
    const actual = [0, 1, 2].map((i: number) => {
      const xs = (() => {
        const $k0_n = 2;
        const $k0_out = new Float64Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = $k0_i + 16777216;
        }
        return $k0_out;
      })();
      const ys = (() => {
        const $k0_n = 2;
        const $k0_out = new Float32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = Math.fround(xs[$k0_i] ?? 0);
        }
        return $k0_out;
      })();
      return (ys[i] ?? 0) + ys.length;
    });
    const expected = [16777218, 16777218, 2];
    expect(actual).toEqual(expected);
  });

  /** Checks that Interpret a word with sign. */
  it('uint32ToInt32', () => {
    const actual = [
      [0, 31] as const,
      [4294967295, 0] as const,
      [2147483648, 1] as const,
      [65537, 65537] as const,
    ].map(([x, y]: readonly [number, number]) => {
      const a = x | 0;
      const b = y | 0;
      return [a & b, a | b, a ^ b, a << b, ~a, Math.imul(a, b), a >>> 0, Math.clz32(x)];
    });
    const expected = [
      [0, 31, 31, 0, -1, 0, 0, 32],
      [0, -1, -1, -1, 0, 0, 4294967295, 0],
      [0, -2147483647, -2147483647, 0, 2147483647, -2147483648, 2147483648, 0],
      [65537, 65537, 0, 131074, -65538, 131073, 65537, 15],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that Interpret a word without sign. */
  it('int32ToUInt32', () => {
    const actual = [
      [0, 31] as const,
      [4294967295, 0] as const,
      [2147483648, 1] as const,
      [65537, 65537] as const,
    ].map(([x, y]: readonly [number, number]) => {
      const a = x | 0;
      const b = y | 0;
      return [a & b, a | b, a ^ b, a << b, ~a, Math.imul(a, b), a >>> 0, Math.clz32(x)];
    });
    const expected = [
      [0, 31, 31, 0, -1, 0, 0, 32],
      [0, -1, -1, -1, 0, 0, 4294967295, 0],
      [0, -2147483647, -2147483647, 0, 2147483647, -2147483648, 2147483648, 0],
      [65537, 65537, 0, 131074, -65538, 131073, 65537, 15],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that The signed integer value. */
  it('int32ToInt', () => {
    const actual = [
      [0, 31] as const,
      [4294967295, 0] as const,
      [2147483648, 1] as const,
      [65537, 65537] as const,
    ].map(([x, y]: readonly [number, number]) => {
      const a = x | 0;
      const b = y | 0;
      return [a & b, a | b, a ^ b, a << b, ~a, Math.imul(a, b), a >>> 0, Math.clz32(x)];
    });
    const expected = [
      [0, 31, 31, 0, -1, 0, 0, 32],
      [0, -1, -1, -1, 0, 0, 4294967295, 0],
      [0, -2147483647, -2147483647, 0, 2147483647, -2147483648, 2147483648, 0],
      [65537, 65537, 0, 131074, -65538, 131073, 65537, 15],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that Signed 32-bit And. */
  it('int32And', () => {
    const actual = [
      [0, 31] as const,
      [4294967295, 0] as const,
      [2147483648, 1] as const,
      [65537, 65537] as const,
    ].map(([x, y]: readonly [number, number]) => {
      const a = x | 0;
      const b = y | 0;
      return [a & b, a | b, a ^ b, a << b, ~a, Math.imul(a, b), a >>> 0, Math.clz32(x)];
    });
    const expected = [
      [0, 31, 31, 0, -1, 0, 0, 32],
      [0, -1, -1, -1, 0, 0, 4294967295, 0],
      [0, -2147483647, -2147483647, 0, 2147483647, -2147483648, 2147483648, 0],
      [65537, 65537, 0, 131074, -65538, 131073, 65537, 15],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that Signed 32-bit Or. */
  it('int32Or', () => {
    const actual = [
      [0, 31] as const,
      [4294967295, 0] as const,
      [2147483648, 1] as const,
      [65537, 65537] as const,
    ].map(([x, y]: readonly [number, number]) => {
      const a = x | 0;
      const b = y | 0;
      return [a & b, a | b, a ^ b, a << b, ~a, Math.imul(a, b), a >>> 0, Math.clz32(x)];
    });
    const expected = [
      [0, 31, 31, 0, -1, 0, 0, 32],
      [0, -1, -1, -1, 0, 0, 4294967295, 0],
      [0, -2147483647, -2147483647, 0, 2147483647, -2147483648, 2147483648, 0],
      [65537, 65537, 0, 131074, -65538, 131073, 65537, 15],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that Signed 32-bit Xor. */
  it('int32Xor', () => {
    const actual = [
      [0, 31] as const,
      [4294967295, 0] as const,
      [2147483648, 1] as const,
      [65537, 65537] as const,
    ].map(([x, y]: readonly [number, number]) => {
      const a = x | 0;
      const b = y | 0;
      return [a & b, a | b, a ^ b, a << b, ~a, Math.imul(a, b), a >>> 0, Math.clz32(x)];
    });
    const expected = [
      [0, 31, 31, 0, -1, 0, 0, 32],
      [0, -1, -1, -1, 0, 0, 4294967295, 0],
      [0, -2147483647, -2147483647, 0, 2147483647, -2147483648, 2147483648, 0],
      [65537, 65537, 0, 131074, -65538, 131073, 65537, 15],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that Signed 32-bit ShiftLeft. */
  it('int32ShiftLeft', () => {
    const actual = [
      [0, 31] as const,
      [4294967295, 0] as const,
      [2147483648, 1] as const,
      [65537, 65537] as const,
    ].map(([x, y]: readonly [number, number]) => {
      const a = x | 0;
      const b = y | 0;
      return [a & b, a | b, a ^ b, a << b, ~a, Math.imul(a, b), a >>> 0, Math.clz32(x)];
    });
    const expected = [
      [0, 31, 31, 0, -1, 0, 0, 32],
      [0, -1, -1, -1, 0, 0, 4294967295, 0],
      [0, -2147483647, -2147483647, 0, 2147483647, -2147483648, 2147483648, 0],
      [65537, 65537, 0, 131074, -65538, 131073, 65537, 15],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that Signed 32-bit Mul. */
  it('int32Mul', () => {
    const actual = [
      [0, 31] as const,
      [4294967295, 0] as const,
      [2147483648, 1] as const,
      [65537, 65537] as const,
    ].map(([x, y]: readonly [number, number]) => {
      const a = x | 0;
      const b = y | 0;
      return [a & b, a | b, a ^ b, a << b, ~a, Math.imul(a, b), a >>> 0, Math.clz32(x)];
    });
    const expected = [
      [0, 31, 31, 0, -1, 0, 0, 32],
      [0, -1, -1, -1, 0, 0, 4294967295, 0],
      [0, -2147483647, -2147483647, 0, 2147483647, -2147483648, 2147483648, 0],
      [65537, 65537, 0, 131074, -65538, 131073, 65537, 15],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that Signed bitwise complement. */
  it('int32Complement', () => {
    const actual = [
      [0, 31] as const,
      [4294967295, 0] as const,
      [2147483648, 1] as const,
      [65537, 65537] as const,
    ].map(([x, y]: readonly [number, number]) => {
      const a = x | 0;
      const b = y | 0;
      return [a & b, a | b, a ^ b, a << b, ~a, Math.imul(a, b), a >>> 0, Math.clz32(x)];
    });
    const expected = [
      [0, 31, 31, 0, -1, 0, 0, 32],
      [0, -1, -1, -1, 0, 0, 4294967295, 0],
      [0, -2147483647, -2147483647, 0, 2147483647, -2147483648, 2147483648, 0],
      [65537, 65537, 0, 131074, -65538, 131073, 65537, 15],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that Find a byte from an offset. */
  it('byteArrayIndexOf', () => {
    const bytes = Uint8Array.from([11, 22, 11, 33]).subarray(1, 9);
    const actual = [0, 1, 2, 3, 9].map((i: number) => bytes.indexOf(11, i));
    const expected = [1, 1, -1, -1, -1];
    expect(actual).toEqual(expected);
  });

  /** Checks that View the half-open interval without copying. */
  it('byteArraySubview', () => {
    const bytes = Uint8Array.from([11, 22, 11, 33]).subarray(1, 9);
    const actual = [0, 1, 2, 3, 9].map((i: number) => bytes.indexOf(11, i));
    const expected = [1, 1, -1, -1, -1];
    expect(actual).toEqual(expected);
  });

  /** Checks that Read with zero outside the bounds. */
  it('int32ArrayGet', () => {
    const actual = [0, 1, 3].map((i: number) => {
      const us = (() => {
        const $k0_n = 2;
        const $k0_out = new Uint32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (($k0_i >>> 0) + 4294967295) >>> 0;
        }
        return $k0_out;
      })();
      const ss = (() => {
        const $k0_n = us.length;
        const $k0_out = new Int32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (us[$k0_i] ?? 0) | 0;
        }
        return $k0_out;
      })();
      const bs = (() => {
        const $k0_n = ss.length;
        const $k0_out = new Uint8Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (us[$k0_i] ?? 0) & 255;
        }
        return $k0_out;
      })();
      return (ss[i] ?? 0) + (bs[i] ?? 0);
    });
    const expected = [254, 0, 0];
    expect(actual).toEqual(expected);
  });

  /** Checks that Number of elements. */
  it('int32ArraySize', () => {
    const actual = [0, 1, 3].map((i: number) => {
      const us = (() => {
        const $k0_n = 2;
        const $k0_out = new Uint32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (($k0_i >>> 0) + 4294967295) >>> 0;
        }
        return $k0_out;
      })();
      const ss = (() => {
        const $k0_n = us.length;
        const $k0_out = new Int32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (us[$k0_i] ?? 0) | 0;
        }
        return $k0_out;
      })();
      const bs = (() => {
        const $k0_n = ss.length;
        const $k0_out = new Uint8Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (us[$k0_i] ?? 0) & 255;
        }
        return $k0_out;
      })();
      return (ss[i] ?? 0) + (bs[i] ?? 0);
    });
    const expected = [254, 0, 0];
    expect(actual).toEqual(expected);
  });

  /** Checks that Copy the elements into a new Int32Array. */
  it('int32ArrayOfArray', () => {
    const ss = Int32Array.from([-2147483648, 2147483647]);
    const us = Uint32Array.from([4294967295, 1]);
    const actual = [0, 1, 2].map((i: number) => (ss[i] ?? 0) + (us[i] ?? 0));
    const expected = [2147483647, 2147483648, 0];
    expect(actual).toEqual(expected);
  });

  /** Checks that Read with zero outside the bounds. */
  it('uint32ArrayGet', () => {
    const actual = [0, 1, 3].map((i: number) => {
      const us = (() => {
        const $k0_n = 2;
        const $k0_out = new Uint32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (($k0_i >>> 0) + 4294967295) >>> 0;
        }
        return $k0_out;
      })();
      const ss = (() => {
        const $k0_n = us.length;
        const $k0_out = new Int32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (us[$k0_i] ?? 0) | 0;
        }
        return $k0_out;
      })();
      const bs = (() => {
        const $k0_n = ss.length;
        const $k0_out = new Uint8Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (us[$k0_i] ?? 0) & 255;
        }
        return $k0_out;
      })();
      return (ss[i] ?? 0) + (bs[i] ?? 0);
    });
    const expected = [254, 0, 0];
    expect(actual).toEqual(expected);
  });

  /** Checks that Number of elements. */
  it('uint32ArraySize', () => {
    const actual = [0, 1, 3].map((i: number) => {
      const us = (() => {
        const $k0_n = 2;
        const $k0_out = new Uint32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (($k0_i >>> 0) + 4294967295) >>> 0;
        }
        return $k0_out;
      })();
      const ss = (() => {
        const $k0_n = us.length;
        const $k0_out = new Int32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (us[$k0_i] ?? 0) | 0;
        }
        return $k0_out;
      })();
      const bs = (() => {
        const $k0_n = ss.length;
        const $k0_out = new Uint8Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (us[$k0_i] ?? 0) & 255;
        }
        return $k0_out;
      })();
      return (ss[i] ?? 0) + (bs[i] ?? 0);
    });
    const expected = [254, 0, 0];
    expect(actual).toEqual(expected);
  });

  /** Checks that Copy the elements into a new Uint32Array. */
  it('uint32ArrayOfArray', () => {
    const ss = Int32Array.from([-2147483648, 2147483647]);
    const us = Uint32Array.from([4294967295, 1]);
    const actual = [0, 1, 2].map((i: number) => (ss[i] ?? 0) + (us[i] ?? 0));
    const expected = [2147483647, 2147483648, 0];
    expect(actual).toEqual(expected);
  });

  /** Checks that Read with zero outside the bounds. */
  it('float32ArrayGet', () => {
    const actual = [0, 1, 2].map((i: number) => {
      const xs = (() => {
        const $k0_n = 2;
        const $k0_out = new Float64Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = $k0_i + 16777216;
        }
        return $k0_out;
      })();
      const ys = (() => {
        const $k0_n = 2;
        const $k0_out = new Float32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = Math.fround(xs[$k0_i] ?? 0);
        }
        return $k0_out;
      })();
      return (ys[i] ?? 0) + ys.length;
    });
    const expected = [16777218, 16777218, 2];
    expect(actual).toEqual(expected);
  });

  /** Checks that Number of elements. */
  it('float32ArraySize', () => {
    const actual = [0, 1, 2].map((i: number) => {
      const xs = (() => {
        const $k0_n = 2;
        const $k0_out = new Float64Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = $k0_i + 16777216;
        }
        return $k0_out;
      })();
      const ys = (() => {
        const $k0_n = 2;
        const $k0_out = new Float32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = Math.fround(xs[$k0_i] ?? 0);
        }
        return $k0_out;
      })();
      return (ys[i] ?? 0) + ys.length;
    });
    const expected = [16777218, 16777218, 2];
    expect(actual).toEqual(expected);
  });

  /** Checks that Copy the elements into a new Float32Array. */
  it('float32ArrayOfArray', () => {
    const xs = Float32Array.from([Math.fround(16777217), Math.fround(-0)]);
    const actual = [0, 1, 2].map((i: number) => xs[i] ?? 0);
    const expected = [16777216, -0, 0];
    expect(actual).toEqual(expected);
  });

  /** Checks that the loop computes the bounded forRangeFold in index order. */
  it('forRangeFold', () => {
    const actual = [
      [0, [0, 1] as const] as const,
      [1, [10, 8] as const] as const,
      [2, [11, 3] as const] as const,
      [1, [5, 0] as const] as const,
    ].map(([a, [b, d]]: readonly [number, readonly [number, number]]): readonly [number, number] =>
      (() => {
        const $k0_start = a;
        const $k0_stop = b;
        const $k0_stride = d;
        let $k0_s_0 = 1;
        let $k0_s_1 = 2;
        for (let $k0_i = $k0_start; $k0_i < (0 < $k0_stride ? $k0_stop : 0); $k0_i += $k0_stride) {
          const $k0_s_0$next = $k0_s_1;
          const $k0_s_1$next = $k0_s_0 + $k0_i;
          $k0_s_0 = $k0_s_0$next;
          $k0_s_1 = $k0_s_1$next;
        }
        return [$k0_s_0, $k0_s_1] as const;
      })(),
    );
    const expected = [
      [1, 2],
      [2, 11],
      [7, 11],
      [1, 2],
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that the loop computes the bounded whileState in index order. */
  it('whileState', () => {
    const actual = [0, 2, 8].map((fuel: number) =>
      (() => {
        let $k0_fuel = fuel;
        let $k0_s = 1;
        while (0 < $k0_fuel && $k0_s < 5) {
          $k0_fuel = $k0_fuel - 1;
          const $k0_s$next = $k0_s + 2;
          $k0_s = $k0_s$next;
        }
        return $k0_s;
      })(),
    );
    const expected = [1, 5, 5];
    expect(actual).toEqual(expected);
  });

  /** Checks that the loop computes the bounded buildUint8Array in index order. */
  it('buildUint8Array', () => {
    const actual = [0, 1, 3].map((i: number) => {
      const us = (() => {
        const $k0_n = 2;
        const $k0_out = new Uint32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (($k0_i >>> 0) + 4294967295) >>> 0;
        }
        return $k0_out;
      })();
      const ss = (() => {
        const $k0_n = us.length;
        const $k0_out = new Int32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (us[$k0_i] ?? 0) | 0;
        }
        return $k0_out;
      })();
      const bs = (() => {
        const $k0_n = ss.length;
        const $k0_out = new Uint8Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (us[$k0_i] ?? 0) & 255;
        }
        return $k0_out;
      })();
      return (ss[i] ?? 0) + (bs[i] ?? 0);
    });
    const expected = [254, 0, 0];
    expect(actual).toEqual(expected);
  });

  /** Checks that the loop computes the bounded buildFloat64Array in index order. */
  it('buildFloat64Array', () => {
    const actual = [0, 1, 2].map((i: number) => {
      const xs = (() => {
        const $k0_n = 2;
        const $k0_out = new Float64Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = $k0_i + 16777216;
        }
        return $k0_out;
      })();
      const ys = (() => {
        const $k0_n = 2;
        const $k0_out = new Float32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = Math.fround(xs[$k0_i] ?? 0);
        }
        return $k0_out;
      })();
      return (ys[i] ?? 0) + ys.length;
    });
    const expected = [16777218, 16777218, 2];
    expect(actual).toEqual(expected);
  });

  /** Checks that the loop computes the bounded buildInt32Array in index order. */
  it('buildInt32Array', () => {
    const actual = [0, 1, 3].map((i: number) => {
      const us = (() => {
        const $k0_n = 2;
        const $k0_out = new Uint32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (($k0_i >>> 0) + 4294967295) >>> 0;
        }
        return $k0_out;
      })();
      const ss = (() => {
        const $k0_n = us.length;
        const $k0_out = new Int32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (us[$k0_i] ?? 0) | 0;
        }
        return $k0_out;
      })();
      const bs = (() => {
        const $k0_n = ss.length;
        const $k0_out = new Uint8Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (us[$k0_i] ?? 0) & 255;
        }
        return $k0_out;
      })();
      return (ss[i] ?? 0) + (bs[i] ?? 0);
    });
    const expected = [254, 0, 0];
    expect(actual).toEqual(expected);
  });

  /** Checks that the loop computes the bounded buildUint32Array in index order. */
  it('buildUint32Array', () => {
    const actual = [0, 1, 3].map((i: number) => {
      const us = (() => {
        const $k0_n = 2;
        const $k0_out = new Uint32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (($k0_i >>> 0) + 4294967295) >>> 0;
        }
        return $k0_out;
      })();
      const ss = (() => {
        const $k0_n = us.length;
        const $k0_out = new Int32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (us[$k0_i] ?? 0) | 0;
        }
        return $k0_out;
      })();
      const bs = (() => {
        const $k0_n = ss.length;
        const $k0_out = new Uint8Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = (us[$k0_i] ?? 0) & 255;
        }
        return $k0_out;
      })();
      return (ss[i] ?? 0) + (bs[i] ?? 0);
    });
    const expected = [254, 0, 0];
    expect(actual).toEqual(expected);
  });

  /** Checks that the loop computes the bounded buildFloat32Array in index order. */
  it('buildFloat32Array', () => {
    const actual = [0, 1, 2].map((i: number) => {
      const xs = (() => {
        const $k0_n = 2;
        const $k0_out = new Float64Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = $k0_i + 16777216;
        }
        return $k0_out;
      })();
      const ys = (() => {
        const $k0_n = 2;
        const $k0_out = new Float32Array($k0_n);
        for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
          $k0_out[$k0_i] = Math.fround(xs[$k0_i] ?? 0);
        }
        return $k0_out;
      })();
      return (ys[i] ?? 0) + ys.length;
    });
    const expected = [16777218, 16777218, 2];
    expect(actual).toEqual(expected);
  });

  /** Checks that the observer reads the final state of a bounded while loop. */
  it('whileResult', () => {
    const actual = [0, 1, 3].map((fuel: number) =>
      (() => {
        let $k0_fuel = fuel;
        let $k0_s_0 = 1;
        let $k0_s_1 = 2;
        while (0 < $k0_fuel && $k0_s_0 < 5) {
          $k0_fuel = $k0_fuel - 1;
          const $k0_s_0$next = $k0_s_1;
          const $k0_s_1$next = $k0_s_0 + $k0_s_1;
          $k0_s_0 = $k0_s_0$next;
          $k0_s_1 = $k0_s_1$next;
        }
        return $k0_s_1;
      })(),
    );
    const expected = [2, 3, 8];
    expect(actual).toEqual(expected);
  });

  /** Checks that grouped indexed updates modify only a fresh Int32Array. */
  it('scatterInt32', () => {
    const actual = [0, 1, 3].map((n: number) =>
      (() => {
        const $k0_out = new Int32Array(n);
        const $k0_groups = 4;
        const $k0_budget = 2;
        let $k0_s_0 = 0;
        let $k0_s_1 = 0;
        for (let $k0_i = 0; $k0_i < $k0_groups; $k0_i += 1) {
          {
            const $k0_s_0$next = $k0_i % 2;
            const $k0_s_1$next = $k0_s_1;
            $k0_s_0 = $k0_s_0$next;
            $k0_s_1 = $k0_s_1$next;
          }
          let $k0_fuel = $k0_budget;
          while (0 < $k0_fuel && $k0_s_0 < 3) {
            $k0_fuel = $k0_fuel - 1;
            const $k0_addr = $k0_s_0;
            const $k0_old = $k0_out[$k0_addr] ?? 0;
            const $k0_word = $k0_old ^ 3;
            const $k0_s_0$next = $k0_s_0 + 1;
            const $k0_s_1$next = $k0_s_1 + 1;
            $k0_s_0 = $k0_s_0$next;
            $k0_s_1 = $k0_s_1$next;
            $k0_out[$k0_addr] = $k0_word;
          }
        }
        return ($k0_out[0] ?? 0) + ($k0_out[1] ?? 0) + $k0_s_1;
      })(),
    );
    const expected = [8, 8, 8];
    expect(actual).toEqual(expected);
  });

  /** Checks that each row updates only the current lane of a fresh Float64Array. */
  it('foldFloat64Rows', () => {
    const actual = [[0, 3] as const, [1, 0] as const, [4, 3] as const].map(
      ([n, m]: readonly [number, number]) => {
        const out = (() => {
          const $k0_n = n;
          const $k0_rows = m;
          const $k0_initial = 2;
          const $k0_out = new Float64Array($k0_n);
          for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
            $k0_out[$k0_i] = $k0_initial;
          }
          for (let $k0_row = 0; $k0_row < $k0_rows; $k0_row += 1) {
            const $k0_arg_0 = $k0_row;
            const $k0_arg_1 = [3, 1][$k0_row] ?? 2;
            for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
              $k0_out[$k0_i] =
                $k0_arg_0 < 2
                  ? ($k0_out[$k0_i] ?? 0) * 2
                  : ($k0_out[$k0_i] ?? 0) + ($k0_arg_1 + $k0_i);
            }
          }
          return $k0_out;
        })();
        return 2 < out.length ? (out[2] ?? 0) : 0;
      },
    );
    const expected = [0, 0, 12];
    expect(actual).toEqual(expected);
  });

  /** Checks that indexOf skips precisely the bytes on which the state transition is the identity. */
  it('foldByteExits', () => {
    const actual = [0, 1, 5, 7].map((n: number) => {
      const bytes = Uint8Array.from([0, 2, 1, 0, 1, 1, 0]).subarray(0, n);
      return (() => {
        const $k0_bytes = bytes;
        const $k0_end = $k0_bytes.length;
        let $k0_cursor = 0;
        let $k0_s_0 = 0;
        let $k0_s_1 = 0;
        while ($k0_cursor < $k0_end) {
          const $k0_found = $k0_bytes.indexOf(($k0_s_0 % 2) & 255, $k0_cursor);
          if ($k0_found < 0) {
            $k0_cursor = $k0_end;
          } else {
            {
              const $k0_s_0$next = $k0_s_0 + 1;
              const $k0_s_1$next = $k0_found;
              $k0_s_0 = $k0_s_0$next;
              $k0_s_1 = $k0_s_1$next;
            }
            $k0_cursor = $k0_found + 1;
          }
        }
        return $k0_s_0 + $k0_s_1;
      })();
    });
    const expected = [0, 1, 8, 11];
    expect(actual).toEqual(expected);
  });

  /** Checks that a binary64 array is a read-only sample view. */
  it('samplesOfArray', () => {
    const actual = [0, 1].map((i: number) => {
      const src = Float64Array.from([4294967296.5, -1]);
      const op = (() => {
        const $k0_rows = 1;
        const $k0_width = 2;
        return (
          $k0_source: Float32Array | Float64Array,
          $k0_out: Float64Array,
          $k0_scratch: Float64Array,
          $k0_report: ((reason: string, operand: number) => void) | undefined,
        ) => {
          if (
            !globalThis.ArrayBuffer.isView($k0_source) ||
            globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_source.buffer)
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('fixed ordinary buffer');
            }
            return $k0_report('fixed ordinary buffer', 0);
          }
          if (
            !globalThis.ArrayBuffer.isView($k0_out) ||
            globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_out.buffer)
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('fixed ordinary buffer');
            }
            return $k0_report('fixed ordinary buffer', 0);
          }
          if (
            !(
              0 <= $k0_rows &&
              Number.isSafeInteger($k0_rows) &&
              0 <= $k0_width &&
              Number.isSafeInteger($k0_width) &&
              Number.isSafeInteger($k0_rows * $k0_width) &&
              $k0_rows * $k0_width <= $k0_out.length
            )
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('output capacity');
            }
            return $k0_report('output capacity', 0);
          }
          if (
            $k0_source.buffer === $k0_out.buffer &&
            $k0_source.byteLength &&
            $k0_out.byteLength &&
            $k0_source.byteOffset < $k0_out.byteOffset + $k0_out.byteLength &&
            $k0_out.byteOffset < $k0_source.byteOffset + $k0_source.byteLength
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('overlapping views');
            }
            return $k0_report('overlapping views', 0);
          }
          for (let $k0_row = 0; $k0_row < $k0_rows; $k0_row += 1) {
            const $k0_base = $k0_row * $k0_width;
            const $k0_extent = 2;
            const $k0_count = Math.trunc($k0_extent);
            if (!(0 <= $k0_count && $k0_count <= $k0_width)) {
              if ($k0_report === undefined) {
                throw new globalThis.RangeError('invalid extent');
              }
              return $k0_report('invalid extent', $k0_extent);
            }
            for (let $k0_i = 0; $k0_i < $k0_count; $k0_i += 1) {
              const $k0_delta = $k0_source[$k0_i] ?? 0;
              const $k0_cell = $k0_delta;
              if (!(0 <= $k0_delta)) {
                if ($k0_report === undefined) {
                  throw new globalThis.RangeError('invalid cell');
                }
                return $k0_report('invalid cell', $k0_cell);
              }
              $k0_out[$k0_base + $k0_i] = $k0_cell;
            }
            if ($k0_count < $k0_width) {
              $k0_out.fill(0, $k0_base + $k0_count, $k0_base + $k0_width);
            }
          }
        };
      })();
      return (
        (() => {
          const $k0_writer = op;
          const $k0_source = src;
          const $k0_out = new Float64Array(2);
          const $k0_work = new Float64Array(0);
          $k0_writer($k0_source, $k0_out, $k0_work, () => {});
          return $k0_out;
        })()[i] ?? 0
      );
    });
    const expected = [4294967296.5, 0];
    expect(actual).toEqual(expected);
  });

  /** Checks that a missing sample reads as zero. */
  it('sampleGet', () => {
    const actual = [0, 1].map((i: number) => {
      const src = Float64Array.from([4294967296.5, -1]);
      const op = (() => {
        const $k0_rows = 1;
        const $k0_width = 2;
        return (
          $k0_source: Float32Array | Float64Array,
          $k0_out: Float64Array,
          $k0_scratch: Float64Array,
          $k0_report: ((reason: string, operand: number) => void) | undefined,
        ) => {
          if (
            !globalThis.ArrayBuffer.isView($k0_source) ||
            globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_source.buffer)
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('fixed ordinary buffer');
            }
            return $k0_report('fixed ordinary buffer', 0);
          }
          if (
            !globalThis.ArrayBuffer.isView($k0_out) ||
            globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_out.buffer)
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('fixed ordinary buffer');
            }
            return $k0_report('fixed ordinary buffer', 0);
          }
          if (
            !(
              0 <= $k0_rows &&
              Number.isSafeInteger($k0_rows) &&
              0 <= $k0_width &&
              Number.isSafeInteger($k0_width) &&
              Number.isSafeInteger($k0_rows * $k0_width) &&
              $k0_rows * $k0_width <= $k0_out.length
            )
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('output capacity');
            }
            return $k0_report('output capacity', 0);
          }
          if (
            $k0_source.buffer === $k0_out.buffer &&
            $k0_source.byteLength &&
            $k0_out.byteLength &&
            $k0_source.byteOffset < $k0_out.byteOffset + $k0_out.byteLength &&
            $k0_out.byteOffset < $k0_source.byteOffset + $k0_source.byteLength
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('overlapping views');
            }
            return $k0_report('overlapping views', 0);
          }
          for (let $k0_row = 0; $k0_row < $k0_rows; $k0_row += 1) {
            const $k0_base = $k0_row * $k0_width;
            const $k0_extent = 2;
            const $k0_count = Math.trunc($k0_extent);
            if (!(0 <= $k0_count && $k0_count <= $k0_width)) {
              if ($k0_report === undefined) {
                throw new globalThis.RangeError('invalid extent');
              }
              return $k0_report('invalid extent', $k0_extent);
            }
            for (let $k0_i = 0; $k0_i < $k0_count; $k0_i += 1) {
              const $k0_delta = $k0_source[$k0_i] ?? 0;
              const $k0_cell = $k0_delta;
              if (!(0 <= $k0_delta)) {
                if ($k0_report === undefined) {
                  throw new globalThis.RangeError('invalid cell');
                }
                return $k0_report('invalid cell', $k0_cell);
              }
              $k0_out[$k0_base + $k0_i] = $k0_cell;
            }
            if ($k0_count < $k0_width) {
              $k0_out.fill(0, $k0_base + $k0_count, $k0_base + $k0_width);
            }
          }
        };
      })();
      return (
        (() => {
          const $k0_writer = op;
          const $k0_source = src;
          const $k0_out = new Float64Array(2);
          const $k0_work = new Float64Array(0);
          $k0_writer($k0_source, $k0_out, $k0_work, () => {});
          return $k0_out;
        })()[i] ?? 0
      );
    });
    const expected = [4294967296.5, 0];
    expect(actual).toEqual(expected);
  });

  /** Checks that a cached search finds the earliest active byte or the final position. */
  it('foldByteSet', () => {
    const actual = [0, 1, 2, 9].map((n: number) => {
      const bytes = Uint8Array.from([9, 4, 2, 3, 4, 1, 2, 0]).subarray(1, n);
      return (() => {
        const $k0_bytes = bytes;
        const $k0_probe = 2;
        const $k0_end = $k0_bytes.length;
        const $k0_last = $k0_end - 1;
        const $k0_fits = $k0_end < 4294967295;
        let $k0_memo: Uint32Array | undefined = undefined;
        let $k0_marks: Uint32Array | undefined = undefined;
        let $k0_stamp = 0;
        let $k0_markSet: ReadonlyArray<number> | undefined = undefined;
        let $k0_pos = 0;
        let $k0_s = 0;
        while ($k0_pos < $k0_end) {
          if ($k0_pos < $k0_last) {
            const $k0_set = $k0_s < 1 ? [2, 4] : [1, 3];
            const $k0_setLen = $k0_set.length;
            const $k0_nextLimit = $k0_pos + $k0_probe;
            const $k0_limit = $k0_nextLimit < $k0_last ? $k0_nextLimit : $k0_last;
            if ($k0_setLen === 3) {
              const $k0_key0 = $k0_set[0] ?? 0;
              const $k0_key1 = $k0_set[1] ?? 0;
              const $k0_key2 = $k0_set[2] ?? 0;
              while (
                $k0_pos < $k0_limit &&
                $k0_bytes[$k0_pos] !== $k0_key0 &&
                $k0_bytes[$k0_pos] !== $k0_key1 &&
                $k0_bytes[$k0_pos] !== $k0_key2
              ) {
                $k0_pos = $k0_pos + 1;
              }
              if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                if ($k0_memo === undefined) {
                  $k0_memo = new Uint32Array(256);
                }
                let $k0_least = $k0_last;
                let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
                if ($k0_hit0 <= $k0_pos) {
                  const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
                  $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
                  $k0_memo[$k0_key0] = $k0_fits ? $k0_hit0 : $k0_hit0 <= 4294967295 ? $k0_hit0 : 0;
                }
                if ($k0_hit0 - 1 < $k0_least) {
                  $k0_least = $k0_hit0 - 1;
                }
                let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
                if ($k0_hit1 <= $k0_pos) {
                  const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
                  $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
                  $k0_memo[$k0_key1] = $k0_fits ? $k0_hit1 : $k0_hit1 <= 4294967295 ? $k0_hit1 : 0;
                }
                if ($k0_hit1 - 1 < $k0_least) {
                  $k0_least = $k0_hit1 - 1;
                }
                let $k0_hit2 = $k0_memo[$k0_key2] ?? 0;
                if ($k0_hit2 <= $k0_pos) {
                  const $k0_found2 = $k0_bytes.indexOf($k0_key2, $k0_pos);
                  $k0_hit2 = ($k0_found2 < 0 ? $k0_end : $k0_found2) + 1;
                  $k0_memo[$k0_key2] = $k0_fits ? $k0_hit2 : $k0_hit2 <= 4294967295 ? $k0_hit2 : 0;
                }
                if ($k0_hit2 - 1 < $k0_least) {
                  $k0_least = $k0_hit2 - 1;
                }
                $k0_pos = $k0_least;
              }
            } else {
              if ($k0_setLen === 2) {
                const $k0_key0 = $k0_set[0] ?? 0;
                const $k0_key1 = $k0_set[1] ?? 0;
                while (
                  $k0_pos < $k0_limit &&
                  $k0_bytes[$k0_pos] !== $k0_key0 &&
                  $k0_bytes[$k0_pos] !== $k0_key1
                ) {
                  $k0_pos = $k0_pos + 1;
                }
                if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                  if ($k0_memo === undefined) {
                    $k0_memo = new Uint32Array(256);
                  }
                  let $k0_least = $k0_last;
                  let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
                  if ($k0_hit0 <= $k0_pos) {
                    const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
                    $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
                    $k0_memo[$k0_key0] = $k0_fits
                      ? $k0_hit0
                      : $k0_hit0 <= 4294967295
                        ? $k0_hit0
                        : 0;
                  }
                  if ($k0_hit0 - 1 < $k0_least) {
                    $k0_least = $k0_hit0 - 1;
                  }
                  let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
                  if ($k0_hit1 <= $k0_pos) {
                    const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
                    $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
                    $k0_memo[$k0_key1] = $k0_fits
                      ? $k0_hit1
                      : $k0_hit1 <= 4294967295
                        ? $k0_hit1
                        : 0;
                  }
                  if ($k0_hit1 - 1 < $k0_least) {
                    $k0_least = $k0_hit1 - 1;
                  }
                  $k0_pos = $k0_least;
                }
              } else {
                if ($k0_setLen === 1) {
                  const $k0_key0 = $k0_set[0] ?? 0;
                  while ($k0_pos < $k0_limit && $k0_bytes[$k0_pos] !== $k0_key0) {
                    $k0_pos = $k0_pos + 1;
                  }
                  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                    const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
                    $k0_pos = $k0_found0 < 0 || $k0_last < $k0_found0 ? $k0_last : $k0_found0;
                  }
                } else {
                  if ($k0_setLen === 4) {
                    const $k0_key0 = $k0_set[0] ?? 0;
                    const $k0_key1 = $k0_set[1] ?? 0;
                    const $k0_key2 = $k0_set[2] ?? 0;
                    const $k0_key3 = $k0_set[3] ?? 0;
                    while (
                      $k0_pos < $k0_limit &&
                      $k0_bytes[$k0_pos] !== $k0_key0 &&
                      $k0_bytes[$k0_pos] !== $k0_key1 &&
                      $k0_bytes[$k0_pos] !== $k0_key2 &&
                      $k0_bytes[$k0_pos] !== $k0_key3
                    ) {
                      $k0_pos = $k0_pos + 1;
                    }
                    if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                      if ($k0_memo === undefined) {
                        $k0_memo = new Uint32Array(256);
                      }
                      let $k0_least = $k0_last;
                      let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
                      if ($k0_hit0 <= $k0_pos) {
                        const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
                        $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
                        $k0_memo[$k0_key0] = $k0_fits
                          ? $k0_hit0
                          : $k0_hit0 <= 4294967295
                            ? $k0_hit0
                            : 0;
                      }
                      if ($k0_hit0 - 1 < $k0_least) {
                        $k0_least = $k0_hit0 - 1;
                      }
                      let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
                      if ($k0_hit1 <= $k0_pos) {
                        const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
                        $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
                        $k0_memo[$k0_key1] = $k0_fits
                          ? $k0_hit1
                          : $k0_hit1 <= 4294967295
                            ? $k0_hit1
                            : 0;
                      }
                      if ($k0_hit1 - 1 < $k0_least) {
                        $k0_least = $k0_hit1 - 1;
                      }
                      let $k0_hit2 = $k0_memo[$k0_key2] ?? 0;
                      if ($k0_hit2 <= $k0_pos) {
                        const $k0_found2 = $k0_bytes.indexOf($k0_key2, $k0_pos);
                        $k0_hit2 = ($k0_found2 < 0 ? $k0_end : $k0_found2) + 1;
                        $k0_memo[$k0_key2] = $k0_fits
                          ? $k0_hit2
                          : $k0_hit2 <= 4294967295
                            ? $k0_hit2
                            : 0;
                      }
                      if ($k0_hit2 - 1 < $k0_least) {
                        $k0_least = $k0_hit2 - 1;
                      }
                      let $k0_hit3 = $k0_memo[$k0_key3] ?? 0;
                      if ($k0_hit3 <= $k0_pos) {
                        const $k0_found3 = $k0_bytes.indexOf($k0_key3, $k0_pos);
                        $k0_hit3 = ($k0_found3 < 0 ? $k0_end : $k0_found3) + 1;
                        $k0_memo[$k0_key3] = $k0_fits
                          ? $k0_hit3
                          : $k0_hit3 <= 4294967295
                            ? $k0_hit3
                            : 0;
                      }
                      if ($k0_hit3 - 1 < $k0_least) {
                        $k0_least = $k0_hit3 - 1;
                      }
                      $k0_pos = $k0_least;
                    }
                  } else {
                    if ($k0_setLen === 0) {
                      $k0_pos = $k0_last;
                    } else {
                      if ($k0_marks === undefined) {
                        $k0_marks = new Uint32Array(256);
                      }
                      if ($k0_set !== $k0_markSet) {
                        $k0_stamp = ($k0_stamp + 1) >>> 0;
                        if ($k0_stamp === 0) {
                          $k0_marks.fill(0);
                          $k0_stamp = 1;
                        }
                        for (let $k0_j = 0; $k0_j < $k0_setLen; $k0_j += 1) {
                          $k0_marks[$k0_set[$k0_j] ?? 0] = $k0_stamp;
                        }
                        $k0_markSet = $k0_set;
                      }
                      while (
                        $k0_pos < $k0_limit &&
                        $k0_marks[$k0_bytes[$k0_pos] ?? 0] !== $k0_stamp
                      ) {
                        $k0_pos = $k0_pos + 1;
                      }
                      if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                        if ($k0_memo === undefined) {
                          $k0_memo = new Uint32Array(256);
                        }
                        let $k0_least = $k0_last;
                        for (let $k0_j = 0; $k0_j < $k0_setLen; $k0_j += 1) {
                          const $k0_key = $k0_set[$k0_j] ?? 0;
                          let $k0_hit = $k0_memo[$k0_key] ?? 0;
                          if ($k0_hit <= $k0_pos) {
                            const $k0_found = $k0_bytes.indexOf($k0_key, $k0_pos);
                            $k0_hit = ($k0_found < 0 ? $k0_end : $k0_found) + 1;
                            $k0_memo[$k0_key] = $k0_fits
                              ? $k0_hit
                              : $k0_hit <= 4294967295
                                ? $k0_hit
                                : 0;
                          }
                          if ($k0_hit - 1 < $k0_least) {
                            $k0_least = $k0_hit - 1;
                          }
                        }
                        $k0_pos = $k0_least;
                      }
                    }
                  }
                }
              }
            }
          }
          const $k0_byte = $k0_bytes[$k0_pos] ?? 0;
          {
            const $k0_s$next = $k0_s + $k0_pos + $k0_byte;
            $k0_s = $k0_s$next;
          }
          $k0_pos = $k0_pos + 1;
        }
        return $k0_s;
      })();
    });
    const expected = [0, 0, 4, 20];
    expect(actual).toEqual(expected);
  });

  /** Checks that at most three owned words are appended per visited byte. */
  it('byteRecords', () => {
    const actual = [0, 1, 3, 7].map((n: number) => {
      const bytes = Uint8Array.from([9, 1, 0, 1, 2, 3, 7]).subarray(0, n);
      const out = (() => {
        const $k0_bytes = bytes;
        const $k0_probe = 0;
        const $k0_end = $k0_bytes.length;
        const $k0_last = $k0_end - 1;
        const $k0_fits = $k0_end < 4294967295;
        let $k0_memo: Uint32Array | undefined = undefined;
        let $k0_marks: Uint32Array | undefined = undefined;
        let $k0_stamp = 0;
        let $k0_markSet: ReadonlyArray<number> | undefined = undefined;
        let $k0_pos = 0;
        let $k0_s = 0;
        const $k0_out = new Uint32Array($k0_end * 3);
        let $k0_used = 0;
        while ($k0_pos < $k0_end) {
          if ($k0_pos < $k0_last) {
            const $k0_set = [1, 2];
            const $k0_setLen = $k0_set.length;
            const $k0_nextLimit = $k0_pos + $k0_probe;
            const $k0_limit = $k0_nextLimit < $k0_last ? $k0_nextLimit : $k0_last;
            if ($k0_setLen === 3) {
              const $k0_key0 = $k0_set[0] ?? 0;
              const $k0_key1 = $k0_set[1] ?? 0;
              const $k0_key2 = $k0_set[2] ?? 0;
              while (
                $k0_pos < $k0_limit &&
                $k0_bytes[$k0_pos] !== $k0_key0 &&
                $k0_bytes[$k0_pos] !== $k0_key1 &&
                $k0_bytes[$k0_pos] !== $k0_key2
              ) {
                $k0_pos = $k0_pos + 1;
              }
              if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                if ($k0_memo === undefined) {
                  $k0_memo = new Uint32Array(256);
                }
                let $k0_least = $k0_last;
                let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
                if ($k0_hit0 <= $k0_pos) {
                  const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
                  $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
                  $k0_memo[$k0_key0] = $k0_fits ? $k0_hit0 : $k0_hit0 <= 4294967295 ? $k0_hit0 : 0;
                }
                if ($k0_hit0 - 1 < $k0_least) {
                  $k0_least = $k0_hit0 - 1;
                }
                let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
                if ($k0_hit1 <= $k0_pos) {
                  const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
                  $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
                  $k0_memo[$k0_key1] = $k0_fits ? $k0_hit1 : $k0_hit1 <= 4294967295 ? $k0_hit1 : 0;
                }
                if ($k0_hit1 - 1 < $k0_least) {
                  $k0_least = $k0_hit1 - 1;
                }
                let $k0_hit2 = $k0_memo[$k0_key2] ?? 0;
                if ($k0_hit2 <= $k0_pos) {
                  const $k0_found2 = $k0_bytes.indexOf($k0_key2, $k0_pos);
                  $k0_hit2 = ($k0_found2 < 0 ? $k0_end : $k0_found2) + 1;
                  $k0_memo[$k0_key2] = $k0_fits ? $k0_hit2 : $k0_hit2 <= 4294967295 ? $k0_hit2 : 0;
                }
                if ($k0_hit2 - 1 < $k0_least) {
                  $k0_least = $k0_hit2 - 1;
                }
                $k0_pos = $k0_least;
              }
            } else {
              if ($k0_setLen === 2) {
                const $k0_key0 = $k0_set[0] ?? 0;
                const $k0_key1 = $k0_set[1] ?? 0;
                while (
                  $k0_pos < $k0_limit &&
                  $k0_bytes[$k0_pos] !== $k0_key0 &&
                  $k0_bytes[$k0_pos] !== $k0_key1
                ) {
                  $k0_pos = $k0_pos + 1;
                }
                if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                  if ($k0_memo === undefined) {
                    $k0_memo = new Uint32Array(256);
                  }
                  let $k0_least = $k0_last;
                  let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
                  if ($k0_hit0 <= $k0_pos) {
                    const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
                    $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
                    $k0_memo[$k0_key0] = $k0_fits
                      ? $k0_hit0
                      : $k0_hit0 <= 4294967295
                        ? $k0_hit0
                        : 0;
                  }
                  if ($k0_hit0 - 1 < $k0_least) {
                    $k0_least = $k0_hit0 - 1;
                  }
                  let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
                  if ($k0_hit1 <= $k0_pos) {
                    const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
                    $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
                    $k0_memo[$k0_key1] = $k0_fits
                      ? $k0_hit1
                      : $k0_hit1 <= 4294967295
                        ? $k0_hit1
                        : 0;
                  }
                  if ($k0_hit1 - 1 < $k0_least) {
                    $k0_least = $k0_hit1 - 1;
                  }
                  $k0_pos = $k0_least;
                }
              } else {
                if ($k0_setLen === 1) {
                  const $k0_key0 = $k0_set[0] ?? 0;
                  while ($k0_pos < $k0_limit && $k0_bytes[$k0_pos] !== $k0_key0) {
                    $k0_pos = $k0_pos + 1;
                  }
                  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                    const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
                    $k0_pos = $k0_found0 < 0 || $k0_last < $k0_found0 ? $k0_last : $k0_found0;
                  }
                } else {
                  if ($k0_setLen === 4) {
                    const $k0_key0 = $k0_set[0] ?? 0;
                    const $k0_key1 = $k0_set[1] ?? 0;
                    const $k0_key2 = $k0_set[2] ?? 0;
                    const $k0_key3 = $k0_set[3] ?? 0;
                    while (
                      $k0_pos < $k0_limit &&
                      $k0_bytes[$k0_pos] !== $k0_key0 &&
                      $k0_bytes[$k0_pos] !== $k0_key1 &&
                      $k0_bytes[$k0_pos] !== $k0_key2 &&
                      $k0_bytes[$k0_pos] !== $k0_key3
                    ) {
                      $k0_pos = $k0_pos + 1;
                    }
                    if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                      if ($k0_memo === undefined) {
                        $k0_memo = new Uint32Array(256);
                      }
                      let $k0_least = $k0_last;
                      let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
                      if ($k0_hit0 <= $k0_pos) {
                        const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
                        $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
                        $k0_memo[$k0_key0] = $k0_fits
                          ? $k0_hit0
                          : $k0_hit0 <= 4294967295
                            ? $k0_hit0
                            : 0;
                      }
                      if ($k0_hit0 - 1 < $k0_least) {
                        $k0_least = $k0_hit0 - 1;
                      }
                      let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
                      if ($k0_hit1 <= $k0_pos) {
                        const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
                        $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
                        $k0_memo[$k0_key1] = $k0_fits
                          ? $k0_hit1
                          : $k0_hit1 <= 4294967295
                            ? $k0_hit1
                            : 0;
                      }
                      if ($k0_hit1 - 1 < $k0_least) {
                        $k0_least = $k0_hit1 - 1;
                      }
                      let $k0_hit2 = $k0_memo[$k0_key2] ?? 0;
                      if ($k0_hit2 <= $k0_pos) {
                        const $k0_found2 = $k0_bytes.indexOf($k0_key2, $k0_pos);
                        $k0_hit2 = ($k0_found2 < 0 ? $k0_end : $k0_found2) + 1;
                        $k0_memo[$k0_key2] = $k0_fits
                          ? $k0_hit2
                          : $k0_hit2 <= 4294967295
                            ? $k0_hit2
                            : 0;
                      }
                      if ($k0_hit2 - 1 < $k0_least) {
                        $k0_least = $k0_hit2 - 1;
                      }
                      let $k0_hit3 = $k0_memo[$k0_key3] ?? 0;
                      if ($k0_hit3 <= $k0_pos) {
                        const $k0_found3 = $k0_bytes.indexOf($k0_key3, $k0_pos);
                        $k0_hit3 = ($k0_found3 < 0 ? $k0_end : $k0_found3) + 1;
                        $k0_memo[$k0_key3] = $k0_fits
                          ? $k0_hit3
                          : $k0_hit3 <= 4294967295
                            ? $k0_hit3
                            : 0;
                      }
                      if ($k0_hit3 - 1 < $k0_least) {
                        $k0_least = $k0_hit3 - 1;
                      }
                      $k0_pos = $k0_least;
                    }
                  } else {
                    if ($k0_setLen === 0) {
                      $k0_pos = $k0_last;
                    } else {
                      if ($k0_marks === undefined) {
                        $k0_marks = new Uint32Array(256);
                      }
                      if ($k0_set !== $k0_markSet) {
                        $k0_stamp = ($k0_stamp + 1) >>> 0;
                        if ($k0_stamp === 0) {
                          $k0_marks.fill(0);
                          $k0_stamp = 1;
                        }
                        for (let $k0_j = 0; $k0_j < $k0_setLen; $k0_j += 1) {
                          $k0_marks[$k0_set[$k0_j] ?? 0] = $k0_stamp;
                        }
                        $k0_markSet = $k0_set;
                      }
                      while (
                        $k0_pos < $k0_limit &&
                        $k0_marks[$k0_bytes[$k0_pos] ?? 0] !== $k0_stamp
                      ) {
                        $k0_pos = $k0_pos + 1;
                      }
                      if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                        if ($k0_memo === undefined) {
                          $k0_memo = new Uint32Array(256);
                        }
                        let $k0_least = $k0_last;
                        for (let $k0_j = 0; $k0_j < $k0_setLen; $k0_j += 1) {
                          const $k0_key = $k0_set[$k0_j] ?? 0;
                          let $k0_hit = $k0_memo[$k0_key] ?? 0;
                          if ($k0_hit <= $k0_pos) {
                            const $k0_found = $k0_bytes.indexOf($k0_key, $k0_pos);
                            $k0_hit = ($k0_found < 0 ? $k0_end : $k0_found) + 1;
                            $k0_memo[$k0_key] = $k0_fits
                              ? $k0_hit
                              : $k0_hit <= 4294967295
                                ? $k0_hit
                                : 0;
                          }
                          if ($k0_hit - 1 < $k0_least) {
                            $k0_least = $k0_hit - 1;
                          }
                        }
                        $k0_pos = $k0_least;
                      }
                    }
                  }
                }
              }
            }
          }
          const $k0_byte = $k0_bytes[$k0_pos] ?? 0;
          if (0 < $k0_byte) {
            const $k0_firstWord = $k0_s >>> 0;
            const $k0_secondWord = $k0_pos >>> 0;
            const $k0_thirdWord = $k0_byte;
            $k0_out[$k0_used] = $k0_firstWord;
            $k0_out[$k0_used + 1] = $k0_secondWord;
            $k0_out[$k0_used + 2] = $k0_thirdWord;
            $k0_used = $k0_used + 3;
          }
          {
            const $k0_s$next = $k0_s + 1;
            $k0_s = $k0_s$next;
          }
          $k0_pos = $k0_pos + 1;
        }
        return $k0_out.subarray(0, $k0_used);
      })();
      return out.length + (out[1] ?? 0) + (out[5] ?? 0);
    });
    const expected = [0, 3, 4, 14];
    expect(actual).toEqual(expected);
  });

  /** Checks that disjoint row writes preserve binary64 cells and stop at the first fault. */
  it('denseRows', () => {
    const actual = [0, 1].map((i: number) => {
      const src = Float64Array.from([4294967296.5, -1]);
      const op = (() => {
        const $k0_rows = 1;
        const $k0_width = 2;
        return (
          $k0_source: Float32Array | Float64Array,
          $k0_out: Float64Array,
          $k0_scratch: Float64Array,
          $k0_report: ((reason: string, operand: number) => void) | undefined,
        ) => {
          if (
            !globalThis.ArrayBuffer.isView($k0_source) ||
            globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_source.buffer)
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('fixed ordinary buffer');
            }
            return $k0_report('fixed ordinary buffer', 0);
          }
          if (
            !globalThis.ArrayBuffer.isView($k0_out) ||
            globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_out.buffer)
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('fixed ordinary buffer');
            }
            return $k0_report('fixed ordinary buffer', 0);
          }
          if (
            !(
              0 <= $k0_rows &&
              Number.isSafeInteger($k0_rows) &&
              0 <= $k0_width &&
              Number.isSafeInteger($k0_width) &&
              Number.isSafeInteger($k0_rows * $k0_width) &&
              $k0_rows * $k0_width <= $k0_out.length
            )
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('output capacity');
            }
            return $k0_report('output capacity', 0);
          }
          if (
            $k0_source.buffer === $k0_out.buffer &&
            $k0_source.byteLength &&
            $k0_out.byteLength &&
            $k0_source.byteOffset < $k0_out.byteOffset + $k0_out.byteLength &&
            $k0_out.byteOffset < $k0_source.byteOffset + $k0_source.byteLength
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('overlapping views');
            }
            return $k0_report('overlapping views', 0);
          }
          for (let $k0_row = 0; $k0_row < $k0_rows; $k0_row += 1) {
            const $k0_base = $k0_row * $k0_width;
            const $k0_extent = 2;
            const $k0_count = Math.trunc($k0_extent);
            if (!(0 <= $k0_count && $k0_count <= $k0_width)) {
              if ($k0_report === undefined) {
                throw new globalThis.RangeError('invalid extent');
              }
              return $k0_report('invalid extent', $k0_extent);
            }
            for (let $k0_i = 0; $k0_i < $k0_count; $k0_i += 1) {
              const $k0_delta = $k0_source[$k0_i] ?? 0;
              const $k0_cell = $k0_delta;
              if (!(0 <= $k0_delta)) {
                if ($k0_report === undefined) {
                  throw new globalThis.RangeError('invalid cell');
                }
                return $k0_report('invalid cell', $k0_cell);
              }
              $k0_out[$k0_base + $k0_i] = $k0_cell;
            }
            if ($k0_count < $k0_width) {
              $k0_out.fill(0, $k0_base + $k0_count, $k0_base + $k0_width);
            }
          }
        };
      })();
      return (
        (() => {
          const $k0_writer = op;
          const $k0_source = src;
          const $k0_out = new Float64Array(2);
          const $k0_work = new Float64Array(0);
          $k0_writer($k0_source, $k0_out, $k0_work, () => {});
          return $k0_out;
        })()[i] ?? 0
      );
    });
    const expected = [4294967296.5, 0];
    expect(actual).toEqual(expected);
  });

  /** Checks that checked scatter updates reuse disjoint scratch and preserve the fault prefix. */
  it('scatterRows', () => {
    const actual = [0, 1, 2, 3].map((i: number) => {
      const src = Float64Array.from([0.25, 1.5]);
      const op = (() => {
        const $k0_rows = 2;
        const $k0_width = 2;
        const $k0_work = 3;
        const $k0_updates = 2;
        return (
          $k0_source: Float32Array | Float64Array,
          $k0_out: Float64Array,
          $k0_scratch: Float64Array,
          $k0_report: ((reason: string, operand: number) => void) | undefined,
        ) => {
          if (
            !globalThis.ArrayBuffer.isView($k0_source) ||
            globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_source.buffer)
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('fixed ordinary buffer');
            }
            return $k0_report('fixed ordinary buffer', 0);
          }
          if (
            !globalThis.ArrayBuffer.isView($k0_out) ||
            globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_out.buffer)
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('fixed ordinary buffer');
            }
            return $k0_report('fixed ordinary buffer', 0);
          }
          if (
            !(
              0 <= $k0_rows &&
              Number.isSafeInteger($k0_rows) &&
              0 <= $k0_width &&
              Number.isSafeInteger($k0_width) &&
              Number.isSafeInteger($k0_rows * $k0_width) &&
              $k0_rows * $k0_width <= $k0_out.length
            )
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('output capacity');
            }
            return $k0_report('output capacity', 0);
          }
          if (
            $k0_source.buffer === $k0_out.buffer &&
            $k0_source.byteLength &&
            $k0_out.byteLength &&
            $k0_source.byteOffset < $k0_out.byteOffset + $k0_out.byteLength &&
            $k0_out.byteOffset < $k0_source.byteOffset + $k0_source.byteLength
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('overlapping views');
            }
            return $k0_report('overlapping views', 0);
          }
          if (
            !globalThis.ArrayBuffer.isView($k0_scratch) ||
            globalThis.Reflect.get(
              globalThis.ArrayBuffer.prototype,
              'resizable',
              $k0_scratch.buffer,
            )
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('fixed ordinary buffer');
            }
            return $k0_report('fixed ordinary buffer', 0);
          }
          if (
            !(
              0 <= $k0_work &&
              Number.isSafeInteger($k0_work) &&
              $k0_width <= $k0_work &&
              $k0_work <= $k0_scratch.length
            )
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('scratch capacity');
            }
            return $k0_report('scratch capacity', 0);
          }
          if (
            ($k0_source.buffer === $k0_scratch.buffer &&
              $k0_source.byteLength &&
              $k0_scratch.byteLength &&
              $k0_source.byteOffset < $k0_scratch.byteOffset + $k0_scratch.byteLength &&
              $k0_scratch.byteOffset < $k0_source.byteOffset + $k0_source.byteLength) ||
            ($k0_out.buffer === $k0_scratch.buffer &&
              $k0_out.byteLength &&
              $k0_scratch.byteLength &&
              $k0_out.byteOffset < $k0_scratch.byteOffset + $k0_scratch.byteLength &&
              $k0_scratch.byteOffset < $k0_out.byteOffset + $k0_out.byteLength)
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('overlapping views');
            }
            return $k0_report('overlapping views', 0);
          }
          for (let $k0_row = 0; $k0_row < $k0_rows; $k0_row += 1) {
            const $k0_base = $k0_row * $k0_width;
            $k0_scratch.fill(0, 0, $k0_work);
            for (let $k0_j = 0; $k0_j < $k0_updates; $k0_j += 1) {
              const $k0_slot = Math.floor($k0_row);
              if (!(0 <= $k0_slot && $k0_slot < $k0_work)) {
                if ($k0_report === undefined) {
                  throw new globalThis.RangeError('invalid slot');
                }
                return $k0_report('invalid slot', 0);
              }
              $k0_scratch[$k0_slot] = ($k0_scratch[$k0_slot] ?? 0) + ($k0_source[$k0_j] ?? 0);
            }
            let $k0_acc = 0;
            for (let $k0_i = 0; $k0_i < $k0_width; $k0_i += 1) {
              const $k0_delta = $k0_scratch[$k0_i] ?? 0;
              const $k0_next = $k0_acc + $k0_delta;
              const $k0_cell = $k0_acc + $k0_delta;
              $k0_acc = $k0_next;
              $k0_out[$k0_base + $k0_i] = $k0_cell;
            }
          }
        };
      })();
      return (
        (() => {
          const $k0_writer = op;
          const $k0_source = src;
          const $k0_out = new Float64Array(4);
          const $k0_work = new Float64Array(3);
          $k0_writer($k0_source, $k0_out, $k0_work, () => {});
          return $k0_out;
        })()[i] ?? 0
      );
    });
    const expected = [1.75, 1.75, 0, 1.75];
    expect(actual).toEqual(expected);
  });

  /** Checks that the fresh destination contains the completed writes before the first fault. */
  it('writtenCells', () => {
    const actual = [0, 1].map((i: number) => {
      const src = Float64Array.from([4294967296.5, -1]);
      const op = (() => {
        const $k0_rows = 1;
        const $k0_width = 2;
        return (
          $k0_source: Float32Array | Float64Array,
          $k0_out: Float64Array,
          $k0_scratch: Float64Array,
          $k0_report: ((reason: string, operand: number) => void) | undefined,
        ) => {
          if (
            !globalThis.ArrayBuffer.isView($k0_source) ||
            globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_source.buffer)
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('fixed ordinary buffer');
            }
            return $k0_report('fixed ordinary buffer', 0);
          }
          if (
            !globalThis.ArrayBuffer.isView($k0_out) ||
            globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_out.buffer)
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('fixed ordinary buffer');
            }
            return $k0_report('fixed ordinary buffer', 0);
          }
          if (
            !(
              0 <= $k0_rows &&
              Number.isSafeInteger($k0_rows) &&
              0 <= $k0_width &&
              Number.isSafeInteger($k0_width) &&
              Number.isSafeInteger($k0_rows * $k0_width) &&
              $k0_rows * $k0_width <= $k0_out.length
            )
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('output capacity');
            }
            return $k0_report('output capacity', 0);
          }
          if (
            $k0_source.buffer === $k0_out.buffer &&
            $k0_source.byteLength &&
            $k0_out.byteLength &&
            $k0_source.byteOffset < $k0_out.byteOffset + $k0_out.byteLength &&
            $k0_out.byteOffset < $k0_source.byteOffset + $k0_source.byteLength
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('overlapping views');
            }
            return $k0_report('overlapping views', 0);
          }
          for (let $k0_row = 0; $k0_row < $k0_rows; $k0_row += 1) {
            const $k0_base = $k0_row * $k0_width;
            const $k0_extent = 2;
            const $k0_count = Math.trunc($k0_extent);
            if (!(0 <= $k0_count && $k0_count <= $k0_width)) {
              if ($k0_report === undefined) {
                throw new globalThis.RangeError('invalid extent');
              }
              return $k0_report('invalid extent', $k0_extent);
            }
            for (let $k0_i = 0; $k0_i < $k0_count; $k0_i += 1) {
              const $k0_delta = $k0_source[$k0_i] ?? 0;
              const $k0_cell = $k0_delta;
              if (!(0 <= $k0_delta)) {
                if ($k0_report === undefined) {
                  throw new globalThis.RangeError('invalid cell');
                }
                return $k0_report('invalid cell', $k0_cell);
              }
              $k0_out[$k0_base + $k0_i] = $k0_cell;
            }
            if ($k0_count < $k0_width) {
              $k0_out.fill(0, $k0_base + $k0_count, $k0_base + $k0_width);
            }
          }
        };
      })();
      return (
        (() => {
          const $k0_writer = op;
          const $k0_source = src;
          const $k0_out = new Float64Array(2);
          const $k0_work = new Float64Array(0);
          $k0_writer($k0_source, $k0_out, $k0_work, () => {});
          return $k0_out;
        })()[i] ?? 0
      );
    });
    const expected = [4294967296.5, 0];
    expect(actual).toEqual(expected);
  });

  /** Checks that a disjoint sink receives only complete checked triples in input order. */
  it('recordWriter', () => {
    const actual = [0, 1, 2, 3, 4].map((i: number) => {
      const op = (() => {
        return (
          $k0_input: Uint8Array,
          $k0_sink: Uint32Array,
          $k0_report: ((reason: string) => void) | undefined,
        ) => {
          const $k0_bytes = $k0_input;
          const $k0_probe = 2;
          const $k0_end = $k0_bytes.length;
          const $k0_last = $k0_end - 1;
          const $k0_fits = $k0_end < 4294967295;
          let $k0_memo: Uint32Array | undefined = undefined;
          let $k0_marks: Uint32Array | undefined = undefined;
          let $k0_stamp = 0;
          let $k0_markSet: ReadonlyArray<number> | undefined = undefined;
          let $k0_pos = 0;
          let $k0_s = 0;
          const $k0_out = $k0_sink;
          let $k0_used = 0;
          if (
            !globalThis.ArrayBuffer.isView($k0_bytes) ||
            globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_bytes.buffer)
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('fixed ordinary buffer');
            }
            $k0_report('fixed ordinary buffer');
            return [$k0_used / 3, ($k0_s + 1) >>> 0] as const;
          }
          if (
            !globalThis.ArrayBuffer.isView($k0_out) ||
            globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_out.buffer)
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('fixed ordinary buffer');
            }
            $k0_report('fixed ordinary buffer');
            return [$k0_used / 3, ($k0_s + 1) >>> 0] as const;
          }
          if (
            $k0_bytes.buffer === $k0_out.buffer &&
            $k0_bytes.byteLength &&
            $k0_out.byteLength &&
            $k0_bytes.byteOffset < $k0_out.byteOffset + $k0_out.byteLength &&
            $k0_out.byteOffset < $k0_bytes.byteOffset + $k0_bytes.byteLength
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('overlapping views');
            }
            $k0_report('overlapping views');
            return [$k0_used / 3, ($k0_s + 1) >>> 0] as const;
          }
          const $k0_outLen = $k0_out.length;
          while ($k0_pos < $k0_end) {
            if ($k0_pos < $k0_last) {
              const $k0_set = [3, 1];
              const $k0_setLen = $k0_set.length;
              const $k0_nextLimit = $k0_pos + $k0_probe;
              const $k0_limit = $k0_nextLimit < $k0_last ? $k0_nextLimit : $k0_last;
              if ($k0_setLen === 3) {
                const $k0_key0 = $k0_set[0] ?? 0;
                const $k0_key1 = $k0_set[1] ?? 0;
                const $k0_key2 = $k0_set[2] ?? 0;
                while (
                  $k0_pos < $k0_limit &&
                  $k0_bytes[$k0_pos] !== $k0_key0 &&
                  $k0_bytes[$k0_pos] !== $k0_key1 &&
                  $k0_bytes[$k0_pos] !== $k0_key2
                ) {
                  $k0_pos = $k0_pos + 1;
                }
                if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                  if ($k0_memo === undefined) {
                    $k0_memo = new Uint32Array(256);
                  }
                  let $k0_least = $k0_last;
                  let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
                  if ($k0_hit0 <= $k0_pos) {
                    const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
                    $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
                    $k0_memo[$k0_key0] = $k0_fits
                      ? $k0_hit0
                      : $k0_hit0 <= 4294967295
                        ? $k0_hit0
                        : 0;
                  }
                  if ($k0_hit0 - 1 < $k0_least) {
                    $k0_least = $k0_hit0 - 1;
                  }
                  let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
                  if ($k0_hit1 <= $k0_pos) {
                    const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
                    $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
                    $k0_memo[$k0_key1] = $k0_fits
                      ? $k0_hit1
                      : $k0_hit1 <= 4294967295
                        ? $k0_hit1
                        : 0;
                  }
                  if ($k0_hit1 - 1 < $k0_least) {
                    $k0_least = $k0_hit1 - 1;
                  }
                  let $k0_hit2 = $k0_memo[$k0_key2] ?? 0;
                  if ($k0_hit2 <= $k0_pos) {
                    const $k0_found2 = $k0_bytes.indexOf($k0_key2, $k0_pos);
                    $k0_hit2 = ($k0_found2 < 0 ? $k0_end : $k0_found2) + 1;
                    $k0_memo[$k0_key2] = $k0_fits
                      ? $k0_hit2
                      : $k0_hit2 <= 4294967295
                        ? $k0_hit2
                        : 0;
                  }
                  if ($k0_hit2 - 1 < $k0_least) {
                    $k0_least = $k0_hit2 - 1;
                  }
                  $k0_pos = $k0_least;
                }
              } else {
                if ($k0_setLen === 2) {
                  const $k0_key0 = $k0_set[0] ?? 0;
                  const $k0_key1 = $k0_set[1] ?? 0;
                  while (
                    $k0_pos < $k0_limit &&
                    $k0_bytes[$k0_pos] !== $k0_key0 &&
                    $k0_bytes[$k0_pos] !== $k0_key1
                  ) {
                    $k0_pos = $k0_pos + 1;
                  }
                  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                    if ($k0_memo === undefined) {
                      $k0_memo = new Uint32Array(256);
                    }
                    let $k0_least = $k0_last;
                    let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
                    if ($k0_hit0 <= $k0_pos) {
                      const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
                      $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
                      $k0_memo[$k0_key0] = $k0_fits
                        ? $k0_hit0
                        : $k0_hit0 <= 4294967295
                          ? $k0_hit0
                          : 0;
                    }
                    if ($k0_hit0 - 1 < $k0_least) {
                      $k0_least = $k0_hit0 - 1;
                    }
                    let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
                    if ($k0_hit1 <= $k0_pos) {
                      const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
                      $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
                      $k0_memo[$k0_key1] = $k0_fits
                        ? $k0_hit1
                        : $k0_hit1 <= 4294967295
                          ? $k0_hit1
                          : 0;
                    }
                    if ($k0_hit1 - 1 < $k0_least) {
                      $k0_least = $k0_hit1 - 1;
                    }
                    $k0_pos = $k0_least;
                  }
                } else {
                  if ($k0_setLen === 1) {
                    const $k0_key0 = $k0_set[0] ?? 0;
                    while ($k0_pos < $k0_limit && $k0_bytes[$k0_pos] !== $k0_key0) {
                      $k0_pos = $k0_pos + 1;
                    }
                    if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                      const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
                      $k0_pos = $k0_found0 < 0 || $k0_last < $k0_found0 ? $k0_last : $k0_found0;
                    }
                  } else {
                    if ($k0_setLen === 4) {
                      const $k0_key0 = $k0_set[0] ?? 0;
                      const $k0_key1 = $k0_set[1] ?? 0;
                      const $k0_key2 = $k0_set[2] ?? 0;
                      const $k0_key3 = $k0_set[3] ?? 0;
                      while (
                        $k0_pos < $k0_limit &&
                        $k0_bytes[$k0_pos] !== $k0_key0 &&
                        $k0_bytes[$k0_pos] !== $k0_key1 &&
                        $k0_bytes[$k0_pos] !== $k0_key2 &&
                        $k0_bytes[$k0_pos] !== $k0_key3
                      ) {
                        $k0_pos = $k0_pos + 1;
                      }
                      if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                        if ($k0_memo === undefined) {
                          $k0_memo = new Uint32Array(256);
                        }
                        let $k0_least = $k0_last;
                        let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
                        if ($k0_hit0 <= $k0_pos) {
                          const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
                          $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
                          $k0_memo[$k0_key0] = $k0_fits
                            ? $k0_hit0
                            : $k0_hit0 <= 4294967295
                              ? $k0_hit0
                              : 0;
                        }
                        if ($k0_hit0 - 1 < $k0_least) {
                          $k0_least = $k0_hit0 - 1;
                        }
                        let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
                        if ($k0_hit1 <= $k0_pos) {
                          const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
                          $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
                          $k0_memo[$k0_key1] = $k0_fits
                            ? $k0_hit1
                            : $k0_hit1 <= 4294967295
                              ? $k0_hit1
                              : 0;
                        }
                        if ($k0_hit1 - 1 < $k0_least) {
                          $k0_least = $k0_hit1 - 1;
                        }
                        let $k0_hit2 = $k0_memo[$k0_key2] ?? 0;
                        if ($k0_hit2 <= $k0_pos) {
                          const $k0_found2 = $k0_bytes.indexOf($k0_key2, $k0_pos);
                          $k0_hit2 = ($k0_found2 < 0 ? $k0_end : $k0_found2) + 1;
                          $k0_memo[$k0_key2] = $k0_fits
                            ? $k0_hit2
                            : $k0_hit2 <= 4294967295
                              ? $k0_hit2
                              : 0;
                        }
                        if ($k0_hit2 - 1 < $k0_least) {
                          $k0_least = $k0_hit2 - 1;
                        }
                        let $k0_hit3 = $k0_memo[$k0_key3] ?? 0;
                        if ($k0_hit3 <= $k0_pos) {
                          const $k0_found3 = $k0_bytes.indexOf($k0_key3, $k0_pos);
                          $k0_hit3 = ($k0_found3 < 0 ? $k0_end : $k0_found3) + 1;
                          $k0_memo[$k0_key3] = $k0_fits
                            ? $k0_hit3
                            : $k0_hit3 <= 4294967295
                              ? $k0_hit3
                              : 0;
                        }
                        if ($k0_hit3 - 1 < $k0_least) {
                          $k0_least = $k0_hit3 - 1;
                        }
                        $k0_pos = $k0_least;
                      }
                    } else {
                      if ($k0_setLen === 0) {
                        $k0_pos = $k0_last;
                      } else {
                        if ($k0_marks === undefined) {
                          $k0_marks = new Uint32Array(256);
                        }
                        if ($k0_set !== $k0_markSet) {
                          $k0_stamp = ($k0_stamp + 1) >>> 0;
                          if ($k0_stamp === 0) {
                            $k0_marks.fill(0);
                            $k0_stamp = 1;
                          }
                          for (let $k0_j = 0; $k0_j < $k0_setLen; $k0_j += 1) {
                            $k0_marks[$k0_set[$k0_j] ?? 0] = $k0_stamp;
                          }
                          $k0_markSet = $k0_set;
                        }
                        while (
                          $k0_pos < $k0_limit &&
                          $k0_marks[$k0_bytes[$k0_pos] ?? 0] !== $k0_stamp
                        ) {
                          $k0_pos = $k0_pos + 1;
                        }
                        if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                          if ($k0_memo === undefined) {
                            $k0_memo = new Uint32Array(256);
                          }
                          let $k0_least = $k0_last;
                          for (let $k0_j = 0; $k0_j < $k0_setLen; $k0_j += 1) {
                            const $k0_key = $k0_set[$k0_j] ?? 0;
                            let $k0_hit = $k0_memo[$k0_key] ?? 0;
                            if ($k0_hit <= $k0_pos) {
                              const $k0_found = $k0_bytes.indexOf($k0_key, $k0_pos);
                              $k0_hit = ($k0_found < 0 ? $k0_end : $k0_found) + 1;
                              $k0_memo[$k0_key] = $k0_fits
                                ? $k0_hit
                                : $k0_hit <= 4294967295
                                  ? $k0_hit
                                  : 0;
                            }
                            if ($k0_hit - 1 < $k0_least) {
                              $k0_least = $k0_hit - 1;
                            }
                          }
                          $k0_pos = $k0_least;
                        }
                      }
                    }
                  }
                }
              }
            }
            const $k0_byte = $k0_bytes[$k0_pos] ?? 0;
            const $k0_event = $k0_byte;
            if ($k0_outLen < $k0_used + 3) {
              if ($k0_report === undefined) {
                throw new globalThis.RangeError('record capacity');
              }
              $k0_report('record capacity');
              return [$k0_used / 3, ($k0_s + 1) >>> 0] as const;
            }
            const $k0_firstWord = ($k0_s + 2) >>> 0;
            const $k0_secondWord = $k0_pos >>> 0;
            const $k0_thirdWord = $k0_event;
            $k0_out[$k0_used] = $k0_firstWord;
            $k0_out[$k0_used + 1] = $k0_secondWord;
            $k0_out[$k0_used + 2] = $k0_thirdWord;
            $k0_used = $k0_used + 3;
            {
              const $k0_s$next = $k0_s + 1;
              $k0_s = $k0_s$next;
            }
            $k0_pos = $k0_pos + 1;
          }
          return [$k0_used / 3, ($k0_s + 1) >>> 0] as const;
        };
      })();
      const words = (() => {
        const $k0_writer = op;
        const $k0_input = Uint8Array.from([0, 3, 1, 2]);
        const $k0_sink = new Uint32Array(5);
        $k0_writer($k0_input, $k0_sink, () => {});
        return $k0_sink;
      })();
      return words[i] ?? 0;
    });
    const expected = [2, 1, 3, 0, 0];
    expect(actual).toEqual(expected);
  });

  /** Checks that fresh word storage exposes the prefix written before a capacity fault. */
  it('writtenWords', () => {
    const actual = [0, 1, 2, 3, 4].map((i: number) => {
      const op = (() => {
        return (
          $k0_input: Uint8Array,
          $k0_sink: Uint32Array,
          $k0_report: ((reason: string) => void) | undefined,
        ) => {
          const $k0_bytes = $k0_input;
          const $k0_probe = 2;
          const $k0_end = $k0_bytes.length;
          const $k0_last = $k0_end - 1;
          const $k0_fits = $k0_end < 4294967295;
          let $k0_memo: Uint32Array | undefined = undefined;
          let $k0_marks: Uint32Array | undefined = undefined;
          let $k0_stamp = 0;
          let $k0_markSet: ReadonlyArray<number> | undefined = undefined;
          let $k0_pos = 0;
          let $k0_s = 0;
          const $k0_out = $k0_sink;
          let $k0_used = 0;
          if (
            !globalThis.ArrayBuffer.isView($k0_bytes) ||
            globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_bytes.buffer)
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('fixed ordinary buffer');
            }
            $k0_report('fixed ordinary buffer');
            return [$k0_used / 3, ($k0_s + 1) >>> 0] as const;
          }
          if (
            !globalThis.ArrayBuffer.isView($k0_out) ||
            globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_out.buffer)
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('fixed ordinary buffer');
            }
            $k0_report('fixed ordinary buffer');
            return [$k0_used / 3, ($k0_s + 1) >>> 0] as const;
          }
          if (
            $k0_bytes.buffer === $k0_out.buffer &&
            $k0_bytes.byteLength &&
            $k0_out.byteLength &&
            $k0_bytes.byteOffset < $k0_out.byteOffset + $k0_out.byteLength &&
            $k0_out.byteOffset < $k0_bytes.byteOffset + $k0_bytes.byteLength
          ) {
            if ($k0_report === undefined) {
              throw new globalThis.RangeError('overlapping views');
            }
            $k0_report('overlapping views');
            return [$k0_used / 3, ($k0_s + 1) >>> 0] as const;
          }
          const $k0_outLen = $k0_out.length;
          while ($k0_pos < $k0_end) {
            if ($k0_pos < $k0_last) {
              const $k0_set = [3, 1];
              const $k0_setLen = $k0_set.length;
              const $k0_nextLimit = $k0_pos + $k0_probe;
              const $k0_limit = $k0_nextLimit < $k0_last ? $k0_nextLimit : $k0_last;
              if ($k0_setLen === 3) {
                const $k0_key0 = $k0_set[0] ?? 0;
                const $k0_key1 = $k0_set[1] ?? 0;
                const $k0_key2 = $k0_set[2] ?? 0;
                while (
                  $k0_pos < $k0_limit &&
                  $k0_bytes[$k0_pos] !== $k0_key0 &&
                  $k0_bytes[$k0_pos] !== $k0_key1 &&
                  $k0_bytes[$k0_pos] !== $k0_key2
                ) {
                  $k0_pos = $k0_pos + 1;
                }
                if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                  if ($k0_memo === undefined) {
                    $k0_memo = new Uint32Array(256);
                  }
                  let $k0_least = $k0_last;
                  let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
                  if ($k0_hit0 <= $k0_pos) {
                    const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
                    $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
                    $k0_memo[$k0_key0] = $k0_fits
                      ? $k0_hit0
                      : $k0_hit0 <= 4294967295
                        ? $k0_hit0
                        : 0;
                  }
                  if ($k0_hit0 - 1 < $k0_least) {
                    $k0_least = $k0_hit0 - 1;
                  }
                  let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
                  if ($k0_hit1 <= $k0_pos) {
                    const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
                    $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
                    $k0_memo[$k0_key1] = $k0_fits
                      ? $k0_hit1
                      : $k0_hit1 <= 4294967295
                        ? $k0_hit1
                        : 0;
                  }
                  if ($k0_hit1 - 1 < $k0_least) {
                    $k0_least = $k0_hit1 - 1;
                  }
                  let $k0_hit2 = $k0_memo[$k0_key2] ?? 0;
                  if ($k0_hit2 <= $k0_pos) {
                    const $k0_found2 = $k0_bytes.indexOf($k0_key2, $k0_pos);
                    $k0_hit2 = ($k0_found2 < 0 ? $k0_end : $k0_found2) + 1;
                    $k0_memo[$k0_key2] = $k0_fits
                      ? $k0_hit2
                      : $k0_hit2 <= 4294967295
                        ? $k0_hit2
                        : 0;
                  }
                  if ($k0_hit2 - 1 < $k0_least) {
                    $k0_least = $k0_hit2 - 1;
                  }
                  $k0_pos = $k0_least;
                }
              } else {
                if ($k0_setLen === 2) {
                  const $k0_key0 = $k0_set[0] ?? 0;
                  const $k0_key1 = $k0_set[1] ?? 0;
                  while (
                    $k0_pos < $k0_limit &&
                    $k0_bytes[$k0_pos] !== $k0_key0 &&
                    $k0_bytes[$k0_pos] !== $k0_key1
                  ) {
                    $k0_pos = $k0_pos + 1;
                  }
                  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                    if ($k0_memo === undefined) {
                      $k0_memo = new Uint32Array(256);
                    }
                    let $k0_least = $k0_last;
                    let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
                    if ($k0_hit0 <= $k0_pos) {
                      const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
                      $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
                      $k0_memo[$k0_key0] = $k0_fits
                        ? $k0_hit0
                        : $k0_hit0 <= 4294967295
                          ? $k0_hit0
                          : 0;
                    }
                    if ($k0_hit0 - 1 < $k0_least) {
                      $k0_least = $k0_hit0 - 1;
                    }
                    let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
                    if ($k0_hit1 <= $k0_pos) {
                      const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
                      $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
                      $k0_memo[$k0_key1] = $k0_fits
                        ? $k0_hit1
                        : $k0_hit1 <= 4294967295
                          ? $k0_hit1
                          : 0;
                    }
                    if ($k0_hit1 - 1 < $k0_least) {
                      $k0_least = $k0_hit1 - 1;
                    }
                    $k0_pos = $k0_least;
                  }
                } else {
                  if ($k0_setLen === 1) {
                    const $k0_key0 = $k0_set[0] ?? 0;
                    while ($k0_pos < $k0_limit && $k0_bytes[$k0_pos] !== $k0_key0) {
                      $k0_pos = $k0_pos + 1;
                    }
                    if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                      const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
                      $k0_pos = $k0_found0 < 0 || $k0_last < $k0_found0 ? $k0_last : $k0_found0;
                    }
                  } else {
                    if ($k0_setLen === 4) {
                      const $k0_key0 = $k0_set[0] ?? 0;
                      const $k0_key1 = $k0_set[1] ?? 0;
                      const $k0_key2 = $k0_set[2] ?? 0;
                      const $k0_key3 = $k0_set[3] ?? 0;
                      while (
                        $k0_pos < $k0_limit &&
                        $k0_bytes[$k0_pos] !== $k0_key0 &&
                        $k0_bytes[$k0_pos] !== $k0_key1 &&
                        $k0_bytes[$k0_pos] !== $k0_key2 &&
                        $k0_bytes[$k0_pos] !== $k0_key3
                      ) {
                        $k0_pos = $k0_pos + 1;
                      }
                      if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                        if ($k0_memo === undefined) {
                          $k0_memo = new Uint32Array(256);
                        }
                        let $k0_least = $k0_last;
                        let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
                        if ($k0_hit0 <= $k0_pos) {
                          const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
                          $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
                          $k0_memo[$k0_key0] = $k0_fits
                            ? $k0_hit0
                            : $k0_hit0 <= 4294967295
                              ? $k0_hit0
                              : 0;
                        }
                        if ($k0_hit0 - 1 < $k0_least) {
                          $k0_least = $k0_hit0 - 1;
                        }
                        let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
                        if ($k0_hit1 <= $k0_pos) {
                          const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
                          $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
                          $k0_memo[$k0_key1] = $k0_fits
                            ? $k0_hit1
                            : $k0_hit1 <= 4294967295
                              ? $k0_hit1
                              : 0;
                        }
                        if ($k0_hit1 - 1 < $k0_least) {
                          $k0_least = $k0_hit1 - 1;
                        }
                        let $k0_hit2 = $k0_memo[$k0_key2] ?? 0;
                        if ($k0_hit2 <= $k0_pos) {
                          const $k0_found2 = $k0_bytes.indexOf($k0_key2, $k0_pos);
                          $k0_hit2 = ($k0_found2 < 0 ? $k0_end : $k0_found2) + 1;
                          $k0_memo[$k0_key2] = $k0_fits
                            ? $k0_hit2
                            : $k0_hit2 <= 4294967295
                              ? $k0_hit2
                              : 0;
                        }
                        if ($k0_hit2 - 1 < $k0_least) {
                          $k0_least = $k0_hit2 - 1;
                        }
                        let $k0_hit3 = $k0_memo[$k0_key3] ?? 0;
                        if ($k0_hit3 <= $k0_pos) {
                          const $k0_found3 = $k0_bytes.indexOf($k0_key3, $k0_pos);
                          $k0_hit3 = ($k0_found3 < 0 ? $k0_end : $k0_found3) + 1;
                          $k0_memo[$k0_key3] = $k0_fits
                            ? $k0_hit3
                            : $k0_hit3 <= 4294967295
                              ? $k0_hit3
                              : 0;
                        }
                        if ($k0_hit3 - 1 < $k0_least) {
                          $k0_least = $k0_hit3 - 1;
                        }
                        $k0_pos = $k0_least;
                      }
                    } else {
                      if ($k0_setLen === 0) {
                        $k0_pos = $k0_last;
                      } else {
                        if ($k0_marks === undefined) {
                          $k0_marks = new Uint32Array(256);
                        }
                        if ($k0_set !== $k0_markSet) {
                          $k0_stamp = ($k0_stamp + 1) >>> 0;
                          if ($k0_stamp === 0) {
                            $k0_marks.fill(0);
                            $k0_stamp = 1;
                          }
                          for (let $k0_j = 0; $k0_j < $k0_setLen; $k0_j += 1) {
                            $k0_marks[$k0_set[$k0_j] ?? 0] = $k0_stamp;
                          }
                          $k0_markSet = $k0_set;
                        }
                        while (
                          $k0_pos < $k0_limit &&
                          $k0_marks[$k0_bytes[$k0_pos] ?? 0] !== $k0_stamp
                        ) {
                          $k0_pos = $k0_pos + 1;
                        }
                        if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
                          if ($k0_memo === undefined) {
                            $k0_memo = new Uint32Array(256);
                          }
                          let $k0_least = $k0_last;
                          for (let $k0_j = 0; $k0_j < $k0_setLen; $k0_j += 1) {
                            const $k0_key = $k0_set[$k0_j] ?? 0;
                            let $k0_hit = $k0_memo[$k0_key] ?? 0;
                            if ($k0_hit <= $k0_pos) {
                              const $k0_found = $k0_bytes.indexOf($k0_key, $k0_pos);
                              $k0_hit = ($k0_found < 0 ? $k0_end : $k0_found) + 1;
                              $k0_memo[$k0_key] = $k0_fits
                                ? $k0_hit
                                : $k0_hit <= 4294967295
                                  ? $k0_hit
                                  : 0;
                            }
                            if ($k0_hit - 1 < $k0_least) {
                              $k0_least = $k0_hit - 1;
                            }
                          }
                          $k0_pos = $k0_least;
                        }
                      }
                    }
                  }
                }
              }
            }
            const $k0_byte = $k0_bytes[$k0_pos] ?? 0;
            const $k0_event = $k0_byte;
            if ($k0_outLen < $k0_used + 3) {
              if ($k0_report === undefined) {
                throw new globalThis.RangeError('record capacity');
              }
              $k0_report('record capacity');
              return [$k0_used / 3, ($k0_s + 1) >>> 0] as const;
            }
            const $k0_firstWord = ($k0_s + 2) >>> 0;
            const $k0_secondWord = $k0_pos >>> 0;
            const $k0_thirdWord = $k0_event;
            $k0_out[$k0_used] = $k0_firstWord;
            $k0_out[$k0_used + 1] = $k0_secondWord;
            $k0_out[$k0_used + 2] = $k0_thirdWord;
            $k0_used = $k0_used + 3;
            {
              const $k0_s$next = $k0_s + 1;
              $k0_s = $k0_s$next;
            }
            $k0_pos = $k0_pos + 1;
          }
          return [$k0_used / 3, ($k0_s + 1) >>> 0] as const;
        };
      })();
      const words = (() => {
        const $k0_writer = op;
        const $k0_input = Uint8Array.from([0, 3, 1, 2]);
        const $k0_sink = new Uint32Array(5);
        $k0_writer($k0_input, $k0_sink, () => {});
        return $k0_sink;
      })();
      return words[i] ?? 0;
    });
    const expected = [2, 1, 3, 0, 0];
    expect(actual).toEqual(expected);
  });

  /** Checks that unsigned shift by zero selects the low word of the truncated binary64 operand. */
  it('wordOfFloat', () => {
    const actual = [0, -1.5, 4294967297.75, 2147483648, -2147483648, 1 / 0, 0 / 0].map(
      (x: number) => (x >>> 0) + ((x | 0) === x ? 1 : 0),
    );
    const expected = [1, 4294967295, 1, 2147483648, 2147483649, 0, 0];
    expect(actual).toEqual(expected);
  });

  /** Checks that signed word conversion preserves exactly the signed 32-bit integers. */
  it('floatIsInt32', () => {
    const actual = [0, -1.5, 4294967297.75, 2147483648, -2147483648, 1 / 0, 0 / 0].map(
      (x: number) => (x >>> 0) + ((x | 0) === x ? 1 : 0),
    );
    const expected = [1, 4294967295, 1, 2147483648, 2147483649, 0, 0];
    expect(actual).toEqual(expected);
  });
});

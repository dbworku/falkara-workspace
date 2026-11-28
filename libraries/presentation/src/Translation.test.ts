// Written by the translator from the vectors of its rules, so every change by hand is lost when the translator runs.
import { describe, expect, it } from '@effect/vitest';
import { Effect, Function, Option, Rational, Result, Stream } from 'effect';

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

  /** Checks that `Stream.mapAccum(s, Function.constant(state), Function.flow(f, ([output, next]) => [next, [output]] as const))` gives the first component of the pair that `f` gives from the state upon every element of `s`, in order, each from the second component of the pair before, from `state` on. */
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
            Function.constant(Rational.fromBigInt(0n)),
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

  /** Checks that `Stream.scan(s, Function.constant(state), f)` gives `state` and then the state that `f` gives from the state before upon every element of `s`, in order. */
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
            Function.constant(Rational.fromBigInt(1n)),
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
});

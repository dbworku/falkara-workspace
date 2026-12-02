import { describe, expect, it } from '@effect/vitest';
import { Effect, Option, Rational, Schema } from 'effect';

import type * as Palette from '#src/Palette';
import * as Value from '#src/Value';

describe('isValueType', () => {
  it('takes a rational number, a boolean, a pair of values, and a stream of values, and nothing else', () => {
    const rational: Palette.Type = { _tag: 'Rational' };
    const pair: Palette.Type = { _tag: 'Product', first: rational, second: rational };
    const types: ReadonlyArray<Palette.Type> = [
      rational,
      pair,
      { _tag: 'Stream', element: pair },
      { _tag: 'Stream', element: { _tag: 'Stream', element: rational } },
      { _tag: 'Product', first: rational, second: { _tag: 'Stream', element: rational } },
      { _tag: 'Variable', name: 'Value' },
      { _tag: 'Boolean' },
      { _tag: 'Function', parameters: [rational], result: rational },
    ];

    expect(types.map(Value.isValueType)).toStrictEqual([
      true,
      true,
      true,
      false,
      false,
      false,
      true,
      false,
    ]);
  });
});

describe('Value', () => {
  it.effect('reads a boolean of a design file as itself and writes it back as JSON writes it', () =>
    Effect.gen(function* () {
      const value = { first: true, second: { numerator: '-3', denominator: '2' } };

      const decoded = yield* Schema.decodeEffect(Value.Value)(value);

      expect(decoded).toStrictEqual({ first: true, second: Rational.makeUnsafe(-3n, 2n) });
      expect(yield* Schema.encodeEffect(Value.Value)(decoded)).toStrictEqual(value);
    }),
  );
});

describe('initialOf', () => {
  it('starts a stream of pairs with no opening, going on with the pair of zeros', () => {
    expect(
      Value.initialOf({
        _tag: 'Stream',
        element: { _tag: 'Product', first: { _tag: 'Rational' }, second: { _tag: 'Rational' } },
      }),
    ).toStrictEqual(
      Option.some({
        opening: [],
        rest: { first: Rational.fromBigInt(0n), second: Rational.fromBigInt(0n) },
      }),
    );
  });

  it('starts no value of a type that takes none', () => {
    expect(Value.initialOf({ _tag: 'Variable', name: 'Value' })).toStrictEqual(Option.none());
  });
});

describe('write', () => {
  /** A stream that opens with a pair and goes on with another. */
  const stream: Value.Value = {
    opening: [{ first: Rational.fromBigInt(1n), second: Rational.fromBigInt(2n) }],
    rest: { first: Rational.fromBigInt(0n), second: Rational.fromBigInt(0n) },
  };

  it('writes the part at a path and keeps the rest, in lowest terms', () => {
    expect(
      Option.flatMap(
        Value.write(stream, ['opening', '0', 'second', 'numerator'], ' 6 '),
        (written) => Value.write(written, ['opening', '0', 'second', 'denominator'], '4'),
      ),
    ).toStrictEqual(
      Option.some({
        opening: [{ first: Rational.fromBigInt(1n), second: Rational.makeUnsafe(3n, 2n) }],
        rest: stream.rest,
      }),
    );
  });

  it('writes a boolean at its path as JSON writes it, and nothing for any other text', () => {
    const booleans: Value.Value = { opening: [false], rest: false };

    expect(Value.write(booleans, ['opening', '0'], 'true')).toStrictEqual(
      Option.some({ opening: [true], rest: false }),
    );
    expect(Value.write(booleans, ['rest'], 'yes')).toStrictEqual(Option.none());
  });

  it.each([
    ['a denominator of zero', ['rest', 'first', 'denominator'], '0'],
    ['a text that is no integer', ['rest', 'first', 'numerator'], '1.5'],
    ['an index past the opening', ['opening', '1', 'first', 'numerator'], '1'],
    ['a path past a number', ['rest', 'first', 'numerator', 'numerator'], '1'],
    ['a part a pair has not', ['rest', 'third', 'numerator'], '1'],
  ])('writes nothing for %s', (_, path, text) => {
    expect(Value.write(stream, path, text)).toStrictEqual(Option.none());
  });
});

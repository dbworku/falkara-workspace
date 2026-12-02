// Written by the design program from `Translator.Schema.value`, so every change by hand is lost when the design program runs.
import { Rational, Schema, SchemaTransformation } from 'effect';

/** A value of a parameter of a box or of an output of a diagram of signals: a rational number, a boolean, a pair of two values, or a stream, which opens with values and goes on with one value forever. */
export type Value =
  | Rational.Rational
  | boolean
  | {
      /** The first component of the pair. */
      readonly first: Value;
      /** The second component of the pair. */
      readonly second: Value;
    }
  | {
      /** The values that the stream opens with, in their order. */
      readonly opening: ReadonlyArray<Value>;
      /** The value that the stream goes on with forever after its opening. */
      readonly rest: Value;
    };

/** The JSON of a value of `Value`, which its schema decodes. */
export type ValueEncoded =
  | {
      /** The numerator, an integer, in decimal digits after its sign. */
      readonly numerator: string;
      /** The denominator, a positive integer, in decimal digits. */
      readonly denominator: string;
    }
  | boolean
  | {
      /** The first component of the pair. */
      readonly first: ValueEncoded;
      /** The second component of the pair. */
      readonly second: ValueEncoded;
    }
  | {
      /** The values that the stream opens with, in their order. */
      readonly opening: ReadonlyArray<ValueEncoded>;
      /** The value that the stream goes on with forever after its opening. */
      readonly rest: ValueEncoded;
    };

/** A value of a parameter of a box or of an output of a diagram of signals: a rational number, a boolean, a pair of two values, or a stream, which opens with values and goes on with one value forever. */
export const Value: Schema.Codec<Value, ValueEncoded> = Schema.Union([
  Schema.Struct({
    /** The numerator, an integer. */
    numerator: Schema.BigIntFromString,
    /** The denominator, a positive integer. */
    denominator: Schema.BigIntFromString.check(Schema.isGreaterThanBigInt(0n)),
  }).pipe(
    Schema.decodeTo(
      Schema.Rational,
      SchemaTransformation.transform({
        decode: ({ numerator, denominator }) => Rational.makeUnsafe(numerator, denominator),
        encode: (rational) => ({
          numerator: rational.numerator,
          denominator: rational.denominator,
        }),
      }),
    ),
  ),
  Schema.Boolean,
  Schema.Struct({
    first: Schema.suspend((): Schema.Codec<Value, ValueEncoded> => Value),
    second: Schema.suspend((): Schema.Codec<Value, ValueEncoded> => Value),
  }),
  Schema.Struct({
    opening: Schema.Array(Schema.suspend((): Schema.Codec<Value, ValueEncoded> => Value)),
    rest: Schema.suspend((): Schema.Codec<Value, ValueEncoded> => Value),
  }),
]);

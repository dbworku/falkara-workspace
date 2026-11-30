import {
  Array,
  BigInt,
  Effect,
  Option,
  Rational,
  Schema,
  SchemaIssue,
  SchemaTransformation,
} from 'effect';

import type * as Palette from '#src/Palette';

/** A value of a parameter of a box, as the checker of the theory reads it: a rational number, a pair of two values, or a stream, which opens with values and goes on with one value forever. A stream is only ever the inputs of a diagram of signals, so no value holds one. */
export type Value =
  | Rational.Rational
  | {
      /** The first component of the pair. */
      readonly first: Value;
      /** The second component of the pair. */
      readonly second: Value;
    }
  | {
      /** The values the stream opens with, in their order. */
      readonly opening: ReadonlyArray<Value>;
      /** The value the stream goes on with forever after its opening. */
      readonly rest: Value;
    };

/** A value as its JSON writes it: a rational number by its numerator and its denominator, each in decimal digits, a pair by its components, and a stream by its opening and its rest. */
export type Encoded =
  | { readonly numerator: string; readonly denominator: string }
  | { readonly first: Encoded; readonly second: Encoded }
  | { readonly opening: ReadonlyArray<Encoded>; readonly rest: Encoded };

/**
 * A schema of a value as the design file and the diagnostics write it, `{ "numerator": "-3", "denominator": "2" }`, `{ "first": …, "second": … }` and `{ "opening": [ … ], "rest": … }`, as the checker reads and writes it in `theory/Checker/Value.lean`.
 *
 * A rational number is read as Effect keeps one, in lowest terms with its sign on the numerator, and written in that form, so that a fraction written otherwise is written back reduced, as Lean reads it alike. Its numerator is an integer and its denominator a positive integer, each in decimal digits alone.
 */
export const Value: Schema.Codec<Value, Encoded> = Schema.Union([
  Schema.Struct({
    numerator: Schema.String.check(Schema.isPattern(/^-?\d+$/)),
    denominator: Schema.String.check(Schema.isPattern(/^\d+$/)),
  }).pipe(
    Schema.decodeTo(
      Schema.Rational,
      SchemaTransformation.transformEffect({
        decode: (written, options) =>
          Effect.fromOption(
            Option.flatMap(
              Option.all([
                BigInt.fromString(written.numerator),
                BigInt.fromString(written.denominator),
              ]),
              ([numerator, denominator]) => Rational.make(numerator, denominator),
            ),
          ).pipe(
            Effect.mapError(
              () =>
                new SchemaIssue.InvalidValue(
                  { message: 'Expected a rational number with a positive denominator' },
                  written,
                  options,
                ),
            ),
          ),
        encode: (rational) =>
          Effect.succeed({
            numerator: `${rational.numerator}`,
            denominator: `${rational.denominator}`,
          }),
      }),
    ),
  ),
  Schema.Struct({
    first: Schema.suspend((): Schema.Codec<Value, Encoded> => Value),
    second: Schema.suspend((): Schema.Codec<Value, Encoded> => Value),
  }),
  Schema.Struct({
    opening: Schema.Array(Schema.suspend((): Schema.Codec<Value, Encoded> => Value)),
    rest: Schema.suspend((): Schema.Codec<Value, Encoded> => Value),
  }),
]);

/** Tells whether a parameter of a type takes a value that a person writes in fields of their own, as the checker reads it: a rational number, a pair of two such values, or a stream of them, which only a parameter is. */
export const isValueType = (type: Palette.Type): boolean =>
  type._tag === 'Stream' ? isComponentType(type.element) : isComponentType(type);

/** Tells whether a type is one of a value that a stream or a pair holds: a rational number, or a pair of two such values. */
const isComponentType = (type: Palette.Type): boolean =>
  type._tag === 'Rational' ||
  (type._tag === 'Product' && isComponentType(type.first) && isComponentType(type.second));

/** The value a parameter of a type starts from as a person writes a part of it: zero, a pair of the values its components start from, and a stream of no opening that goes on with the value its elements start from; or none for a type that takes no value. */
export const initialOf = (type: Palette.Type): Option.Option<Value> =>
  type._tag === 'Rational'
    ? Option.some(Rational.fromBigInt(0n))
    : type._tag === 'Product'
      ? Option.map(
          Option.all([initialOf(type.first), initialOf(type.second)]),
          ([first, second]) => ({
            first,
            second,
          }),
        )
      : type._tag === 'Stream'
        ? Option.map(initialOf(type.element), (rest) => ({ opening: [], rest }))
        : Option.none();

/**
 * The value with the part at a path written anew from a text, the path the names of the parts down to a numerator or a denominator, as `["opening", "0", "first", "numerator"]`; or none where the path leads to no such part, or the text is no integer, or no positive integer for a denominator.
 *
 * The rational number takes the text as its numerator or its denominator and keeps the other, in lowest terms, as Effect keeps every rational number.
 */
export const write = (
  value: Value,
  path: ReadonlyArray<string>,
  text: string,
): Option.Option<Value> => {
  const [part, ...rest] = path;
  return Rational.isRational(value)
    ? rest.length !== 0
      ? Option.none()
      : part === 'numerator'
        ? Option.flatMap(BigInt.fromString(text.trim()), (numerator) =>
            Rational.make(numerator, value.denominator),
          )
        : part === 'denominator'
          ? Option.flatMap(
              Option.filter(BigInt.fromString(text.trim()), (denominator) => denominator > 0n),
              (denominator) => Rational.make(value.numerator, denominator),
            )
          : Option.none()
    : 'first' in value
      ? part === 'first'
        ? Option.map(write(value.first, rest, text), (first) => ({ first, second: value.second }))
        : part === 'second'
          ? Option.map(write(value.second, rest, text), (second) => ({
              first: value.first,
              second,
            }))
          : Option.none()
      : part === 'rest'
        ? Option.map(write(value.rest, rest, text), (written) => ({
            opening: value.opening,
            rest: written,
          }))
        : part === 'opening'
          ? Option.flatMap(
              Option.filter(
                Option.map(Option.fromNullishOr(rest[0]), Number),
                Number.isSafeInteger,
              ),
              (at) =>
                Option.flatMap(Array.get(value.opening, at), (element) =>
                  Option.flatMap(write(element, rest.slice(1), text), (written) =>
                    Option.map(Array.replace(value.opening, at, written), (opening) => ({
                      opening,
                      rest: value.rest,
                    })),
                  ),
                ),
            )
          : Option.none();
};

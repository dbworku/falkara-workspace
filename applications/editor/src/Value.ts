import { Array, BigInt, Option, Predicate, Rational } from 'effect';

import type * as Palette from '#src/Palette';
import type * as Theory from '#src/Value.theory';

/**
 * A schema of a value of a parameter of a box, or of an output of a diagram of signals, as the design file and the diagnostics write it, `{ "numerator": "-3", "denominator": "2" }`, `true` or `false`, `{ "first": …, "second": … }` and `{ "opening": [ … ], "rest": … }`, with its type: a rational number, a boolean, a pair of two values, or a stream, which opens with values and goes on with one value forever. A stream is only ever the inputs of a diagram of signals, so no value holds one.
 *
 * The theory states the form once, in `theory/Design/Schema.lean`, against which the checker reads and writes it in `theory/Checker/Value.lean`, and the program `design` writes its schema into `Value.theory.ts`, `lake exe design schemas ../applications/editor/src` from `theory`. A rational number is read as Effect keeps one, in lowest terms with its sign on the numerator, and written in that form, so that a fraction written otherwise is written back reduced, as Lean reads it alike. Its numerator is an integer and its denominator a positive integer, each in decimal digits alone.
 */
export { Value } from '#src/Value.theory';

/** Tells whether a parameter of a type takes a value that a person writes in fields of their own, as the checker reads it: a rational number, a boolean, a pair of two such values, or a stream of them, which only a parameter is. */
export const isValueType = (type: Palette.Type): boolean =>
  type._tag === 'Stream' ? isComponentType(type.element) : isComponentType(type);

/** Tells whether a type is one of a value that a stream or a pair holds: a rational number, a boolean, or a pair of two such values. */
const isComponentType = (type: Palette.Type): boolean =>
  type._tag === 'Rational' ||
  type._tag === 'Boolean' ||
  (type._tag === 'Product' && isComponentType(type.first) && isComponentType(type.second));

/** The value a parameter of a type starts from as a person writes a part of it: zero, false, a pair of the values its components start from, and a stream of no opening that goes on with the value its elements start from; or none for a type that takes no value. */
export const initialOf = (type: Palette.Type): Option.Option<Theory.Value> =>
  type._tag === 'Rational'
    ? Option.some(Rational.fromBigInt(0n))
    : type._tag === 'Boolean'
      ? Option.some(false)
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
 * The value with the part at a path written anew from a text, the path the names of the parts down to a numerator or a denominator, as `["opening", "0", "first", "numerator"]`, or down to a boolean itself, as `["opening", "0"]`; or none where the path leads to no such part, or the text is no integer, or no positive integer for a denominator, or neither `true` nor `false` for a boolean.
 *
 * The rational number takes the text as its numerator or its denominator and keeps the other, in lowest terms, as Effect keeps every rational number; the boolean takes the text as JSON writes a boolean.
 */
export const write = (
  value: Theory.Value,
  path: ReadonlyArray<string>,
  text: string,
): Option.Option<Theory.Value> => {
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
    : Predicate.isBoolean(value)
      ? path.length === 0 && (text === 'true' || text === 'false')
        ? Option.some(text === 'true')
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

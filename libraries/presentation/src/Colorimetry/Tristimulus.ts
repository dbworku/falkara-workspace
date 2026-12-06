// Written by the translator from `Falkara.Presentation.Colorimetry.Tristimulus`, so every change by hand is lost when the translator runs.
import { Brand, Rational, Schema } from 'effect';

/**
 * A schema that decodes tristimulus values from their amounts $X$, $Y$, and $Z$.
 *
 * @see https://cie.co.at/eilvterm/17-23-045
 */
export const Tristimulus = Schema.Struct({
  /**
   * The amount of the reference color stimulus $[X]$.
   *
   * @see https://cie.co.at/eilvterm/17-23-038
   */
  X: Schema.Rational,
  /**
   * The amount of the reference color stimulus $[Y]$.
   *
   * @see https://cie.co.at/eilvterm/17-23-038
   */
  Y: Schema.Rational,
  /**
   * The amount of the reference color stimulus $[Z]$.
   *
   * @see https://cie.co.at/eilvterm/17-23-038
   */
  Z: Schema.Rational,
}).pipe(Schema.brand('Tristimulus'));

/**
 * A triple of the amounts $X$, $Y$, and $Z$ that match the color of a color stimulus by the reference color stimuli $[X]$, $[Y]$, and $[Z]$ of the CIE 1931 standard colorimetric system.
 *
 * @see https://cie.co.at/eilvterm/17-23-045
 */
export type Tristimulus = typeof Tristimulus.Type;

/**
 * Creates tristimulus values from their amounts $X$, $Y$, and $Z$ without checking them.
 *
 * @see https://cie.co.at/eilvterm/17-23-045
 */
export const make = Brand.nominal<Tristimulus>();

/**
 * Gives the tristimulus values of the additive mixture of two color stimuli as the sums of their amounts, $X_1 + X_2$, $Y_1 + Y_2$, and $Z_1 + Z_2$.
 *
 * @see https://cie.co.at/eilvterm/17-23-040
 */
export function add(first: Tristimulus, second: Tristimulus): Tristimulus;
export function add(second: Tristimulus): (first: Tristimulus) => Tristimulus;
export function add(
  ...args: readonly [Tristimulus, Tristimulus] | readonly [Tristimulus]
): Tristimulus | ((first: Tristimulus) => Tristimulus) {
  if (args.length === 1) {
    const second = args[0];
    return (piped) => add(piped, second);
  } else {
    const first = args[0];
    const second = args[1];
    return make({
      X: Rational.sum(first.X, second.X),
      Y: Rational.sum(first.Y, second.Y),
      Z: Rational.sum(first.Z, second.Z),
    });
  }
}

/**
 * Gives the tristimulus values of a factor $c$ of units of a color stimulus as the products of the factor and its amounts, $cX$, $cY$, and $cZ$.
 *
 * @see https://cie.co.at/eilvterm/17-23-040
 */
export function scale(tristimulus: Tristimulus, factor: Rational.Rational): Tristimulus;
export function scale(factor: Rational.Rational): (tristimulus: Tristimulus) => Tristimulus;
export function scale(
  ...args: readonly [Tristimulus, Rational.Rational] | readonly [Rational.Rational]
): Tristimulus | ((tristimulus: Tristimulus) => Tristimulus) {
  if (args.length === 1) {
    const factor = args[0];
    return (piped) => scale(piped, factor);
  } else {
    const tristimulus = args[0];
    const factor = args[1];
    return make({
      X: Rational.multiply(factor, tristimulus.X),
      Y: Rational.multiply(factor, tristimulus.Y),
      Z: Rational.multiply(factor, tristimulus.Z),
    });
  }
}

/**
 * The tristimulus values of the white, those of CIE standard illuminant D65 scaled so that their luminance factor $Y$ is 1, $X = \sum_{\lambda} S(\lambda)\,\bar{x}(\lambda) / \sum_{\lambda} S(\lambda)\,\bar{y}(\lambda)$, $Y = 1$, and $Z = \sum_{\lambda} S(\lambda)\,\bar{z}(\lambda) / \sum_{\lambda} S(\lambda)\,\bar{y}(\lambda)$.
 *
 * @see https://cie.co.at/eilvterm/17-23-081
 */
export const white: Tristimulus = make({
  X: Rational.makeUnsafe(71740714395483087745n, 75479154764200873016n),
  Y: Rational.fromBigInt(1n),
  Z: Rational.makeUnsafe(10272984088266781770n, 9434894345525109127n),
});

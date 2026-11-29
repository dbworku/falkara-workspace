// Written by the translator from `Falkara.Presentation.Colorimetry.Chromaticity`, so every change by hand is lost when the translator runs.
import { Brand, Option, Rational, Schema } from 'effect';

import type * as Tristimulus from '#src/Colorimetry/Tristimulus';

/**
 * A schema that decodes a chromaticity from its coordinates $x$ and $y$.
 *
 * @see https://cie.co.at/eilvterm/17-23-052
 */
export const Chromaticity = Schema.Struct({
  /**
   * The quotient of the tristimulus value $X$ and the sum $X + Y + Z$.
   *
   * @see https://cie.co.at/eilvterm/17-23-053
   */
  x: Schema.Rational,
  /**
   * The quotient of the tristimulus value $Y$ and the sum $X + Y + Z$.
   *
   * @see https://cie.co.at/eilvterm/17-23-053
   */
  y: Schema.Rational,
}).pipe(Schema.brand('Chromaticity'));

/**
 * A property of a color stimulus that its chromaticity coordinates $x$ and $y$ define.
 *
 * @see https://cie.co.at/eilvterm/17-23-052
 */
export type Chromaticity = typeof Chromaticity.Type;

/**
 * Creates a chromaticity from its coordinates $x$ and $y$ without checking them.
 *
 * @see https://cie.co.at/eilvterm/17-23-052
 */
export const make = Brand.nominal<Chromaticity>();

/**
 * Gives the chromaticity coordinate $z$ of the chromaticity, $z = 1 - x - y$.
 *
 * @see https://cie.co.at/eilvterm/17-23-053
 */
export const z = (chromaticity: Chromaticity): Rational.Rational =>
  Rational.subtract(Rational.subtract(Rational.fromBigInt(1n), chromaticity.x), chromaticity.y);

/**
 * Gives `none` where $X + Y + Z = 0$ and otherwise the chromaticity of the tristimulus values, $x = X / (X + Y + Z)$ and $y = Y / (X + Y + Z)$.
 *
 * @see https://cie.co.at/eilvterm/17-23-053
 */
export const ofTristimulus = (tristimulus: Tristimulus.Tristimulus): Option.Option<Chromaticity> =>
  Option.zipWith(
    Rational.divide(
      tristimulus.X,
      Rational.sum(Rational.sum(tristimulus.X, tristimulus.Y), tristimulus.Z),
    ),
    Rational.divide(
      tristimulus.Y,
      Rational.sum(Rational.sum(tristimulus.X, tristimulus.Y), tristimulus.Z),
    ),
    (x, y) => make({ x: x, y: y }),
  );

/**
 * The chromaticity coordinates of the white, the quotients of its tristimulus values $X$ and $Y$ and their sum.
 *
 * @see https://cie.co.at/eilvterm/17-23-053
 */
export const white: Chromaticity = make({
  x: Rational.makeUnsafe(71740714395483087745n, 229403741865818214921n),
  y: Rational.makeUnsafe(75479154764200873016n, 229403741865818214921n),
});

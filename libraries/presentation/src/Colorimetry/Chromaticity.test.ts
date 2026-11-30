// Written by the translator from `Falkara.Presentation.Colorimetry.Chromaticity`, so every change by hand is lost when the translator runs.
import { describe, expect, it } from '@effect/vitest';
import { Equal, Function, Option, Rational, Schema } from 'effect';

import * as Chromaticity from '#src/Colorimetry/Chromaticity';
import * as Tristimulus from '#src/Colorimetry/Tristimulus';

describe('Colorimetry/Chromaticity', () => {
  /**
   * The chromaticity of the tristimulus values of the white is the white.
   *
   * @see https://cie.co.at/eilvterm/17-23-053
   */
  it('Chromaticity.ofTristimulus_white', () => {
    const actual = Chromaticity.ofTristimulus(Tristimulus.white);
    const expected = Option.some(Chromaticity.white);
    expect(actual).toEqual(expected);
  });

  /**
   * The chromaticity of a factor $c \neq 0$ of units of a color stimulus is the chromaticity of the stimulus, as the chromaticity coordinates are quotients of the tristimulus values and their sum, $c\,X / (c\,X + c\,Y + c\,Z) = X / (X + Y + Z)$ and likewise for $y$.
   *
   * @see https://cie.co.at/eilvterm/17-23-053
   */
  it.prop(
    'Chromaticity.ofTristimulus_scale',
    { tristimulus: Tristimulus.Tristimulus, factor: Schema.Rational },
    ({ tristimulus, factor }) => {
      if (Equal.equals(factor, Rational.fromBigInt(0n))) {
        return;
      }
      const actual = Chromaticity.ofTristimulus(Tristimulus.scale(tristimulus, factor));
      const expected = Chromaticity.ofTristimulus(tristimulus);
      expect(actual).toEqual(expected);
    },
  );

  /** Checks the value that the kernel of Lean computes for the coordinate $z$ of a chromaticity whose coordinates differ. */
  it('z', () => {
    const actual = Chromaticity.z(
      Chromaticity.make({
        x: Rational.fromBigInt(2n),
        y: Rational.negate(Rational.fromBigInt(5n)),
      }),
    );
    const expected = Rational.fromBigInt(4n);
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the chromaticity of tristimulus values of three different amounts. */
  it('ofTristimulus', () => {
    const actual = Option.getOrElse(
      Chromaticity.ofTristimulus(
        Tristimulus.make({
          X: Rational.fromBigInt(1n),
          Y: Rational.fromBigInt(2n),
          Z: Rational.fromBigInt(3n),
        }),
      ),
      Function.constant(
        Chromaticity.make({ x: Rational.fromBigInt(7n), y: Rational.fromBigInt(7n) }),
      ),
    );
    const expected = Chromaticity.make({
      x: Rational.makeUnsafe(1n, 6n),
      y: Rational.makeUnsafe(1n, 3n),
    });
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for the default of the chromaticity of tristimulus values that sum to 0, which is none. */
  it('ofTristimulusZero', () => {
    const actual = Option.getOrElse(
      Chromaticity.ofTristimulus(
        Tristimulus.make({
          X: Rational.fromBigInt(1n),
          Y: Rational.negate(Rational.fromBigInt(3n)),
          Z: Rational.fromBigInt(2n),
        }),
      ),
      Function.constant(
        Chromaticity.make({ x: Rational.fromBigInt(7n), y: Rational.fromBigInt(7n) }),
      ),
    );
    const expected = Chromaticity.make({ x: Rational.fromBigInt(7n), y: Rational.fromBigInt(7n) });
    expect(actual).toEqual(expected);
  });
});

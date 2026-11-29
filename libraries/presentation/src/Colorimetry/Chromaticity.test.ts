// Written by the translator from `Falkara.Presentation.Colorimetry.Chromaticity`, so every change by hand is lost when the translator runs.
import { describe, expect, it } from '@effect/vitest';
import { Equal, Option, Rational, Schema } from 'effect';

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
});

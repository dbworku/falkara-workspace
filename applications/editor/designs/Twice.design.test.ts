// Written by the design program from the design `Twice`, so every change by hand is lost when the design program runs.
import { describe, expect, it } from '@effect/vitest';
import { Effect, Rational, Stream } from 'effect';

import * as Design from './Twice.design';

describe('Twice', () => {
  /** Checks that the box `box-5` gives the first elements that the kernel of Lean computes for its term, which checks the chain from the design to the program and not the correctness of the program, as a prefix of a stream is no proof of the stream. */
  it('box-5', () => {
    const actual = Effect.runSync(Stream.runCollect(Stream.take(Design.box5, 5)));
    const expected = [
      Rational.fromBigInt(2n),
      Rational.fromBigInt(8n),
      Rational.fromBigInt(18n),
      Rational.fromBigInt(32n),
      Rational.fromBigInt(50n),
    ];
    expect(actual).toEqual(expected);
  });
});

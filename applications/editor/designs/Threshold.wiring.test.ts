// Written by the design program from the design `Threshold`, so every change by hand is lost when the design program runs.
import { describe, expect, it } from '@effect/vitest';
import { Effect, Rational, Stream } from 'effect';

import * as Design from './Threshold.wiring';

describe('Threshold', () => {
  /** Checks that the box `inputs` gives the first elements that the kernel of Lean computes for its term, which checks the chain from the design to the program and not the correctness of the program, as a prefix of a stream is no proof of the stream. */
  it('inputs', () => {
    const actual = Effect.runSync(Stream.runCollect(Stream.take(Design.inputs, 5)));
    const expected = [
      Rational.fromBigInt(1n),
      Rational.fromBigInt(2n),
      Rational.fromBigInt(2n),
      Rational.fromBigInt(2n),
      Rational.fromBigInt(2n),
    ];
    expect(actual).toEqual(expected);
  });

  /** Checks that the box `outputs` gives the first elements that the kernel of Lean computes for its term, which checks the chain from the design to the program and not the correctness of the program, as a prefix of a stream is no proof of the stream. */
  it('outputs', () => {
    const actual = Effect.runSync(Stream.runCollect(Stream.take(Design.outputs, 5)));
    const expected = [
      Rational.fromBigInt(1n),
      Rational.fromBigInt(3n),
      Rational.fromBigInt(5n),
      Rational.fromBigInt(0n),
      Rational.fromBigInt(2n),
    ];
    expect(actual).toEqual(expected);
  });
});

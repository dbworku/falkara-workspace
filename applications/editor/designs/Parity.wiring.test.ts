// Written by the design program from the design `Parity`, so every change by hand is lost when the design program runs.
import { describe, expect, it } from '@effect/vitest';
import { Effect, Stream } from 'effect';

import * as Design from './Parity.wiring';

describe('Parity', () => {
  /** Checks that the box `inputs` gives the first elements that the kernel of Lean computes for its term, which checks the chain from the design to the program and not the correctness of the program, as a prefix of a stream is no proof of the stream. */
  it('inputs', () => {
    const actual = Effect.runSync(Stream.runCollect(Stream.take(Design.inputs, 5)));
    const expected = [false, true, true, false, true];
    expect(actual).toEqual(expected);
  });

  /** Checks that the box `outputs` gives the first elements that the kernel of Lean computes for its term, which checks the chain from the design to the program and not the correctness of the program, as a prefix of a stream is no proof of the stream. */
  it('outputs', () => {
    const actual = Effect.runSync(Stream.runCollect(Stream.take(Design.outputs, 5)));
    const expected = [true, false, true, true, false];
    expect(actual).toEqual(expected);
  });
});

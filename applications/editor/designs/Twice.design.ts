// Written by the design program from the design `Twice`, so every change by hand is lost when the design program runs.
import { MealyMachine } from '@falkara/simulation';
import { Rational, Stream } from 'effect';

/** The term of the box `box-1` of the design, which the kernel of Lean checks. */
export const box1 = MealyMachine.make({
  structure: (state: Rational.Rational) => (input: Rational.Rational) => ({
    output: Rational.sum(state, input),
    next: Rational.sum(state, input),
  }),
});

/** The term of the box `box-2` of the design, which the kernel of Lean checks. */
export const box2 = MealyMachine.make({
  structure: (state: Rational.Rational) => (input: Rational.Rational) => ({
    output: Rational.sum(state, input),
    next: Rational.sum(state, input),
  }),
});

/** The term of the box `box-3` of the design, which the kernel of Lean checks. */
export const box3 = MealyMachine.mapOutput(box2, (total: Rational.Rational) =>
  Rational.multiply(total, Rational.fromBigInt(2n)),
);

/** The term of the box `box-4` of the design, which the kernel of Lean checks. */
export const box4 = MealyMachine.series(box1, box3);

/** The term of the box `box-5` of the design, which the kernel of Lean checks. */
export const box5 = MealyMachine.behavior(
  box4,
  [Rational.fromBigInt(0n), Rational.fromBigInt(0n)] as const,
  Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(2n))), [
    Rational.fromBigInt(1n),
  ]),
);

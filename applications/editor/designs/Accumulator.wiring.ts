// Written by the design program from the design `Accumulator`, so every change by hand is lost when the design program runs.
import { MealyMachine } from '@falkara/simulation';
import { Rational, Stream } from 'effect';

/** The term of the box `box-4` of the design, which the kernel of Lean checks. */
export const box4 = MealyMachine.add();

/** The term of the box `machine` of the design, which the kernel of Lean checks. */
export const machine = MealyMachine.feedback(
  MealyMachine.series(
    MealyMachine.series(
      MealyMachine.ofFunction(
        (value: readonly [Rational.Rational, Rational.Rational]) =>
          [value, [value[0], value[1]] as const] as const,
      ),
      MealyMachine.parallel(MealyMachine.identity(), box4),
    ),
    MealyMachine.ofFunction(
      (value: readonly [readonly [Rational.Rational, Rational.Rational], Rational.Rational]) =>
        [value[1], value[1]] as const,
    ),
  ),
);

/** The term of the box `state` of the design, which the kernel of Lean checks. */
export const state = [
  [[undefined, [undefined, undefined] as const] as const, undefined] as const,
  Rational.fromBigInt(0n),
] as const;

/** The term of the box `inputs` of the design, which the kernel of Lean checks. */
export const inputs = Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(2n))), [
  Rational.fromBigInt(1n),
]);

/** The term of the box `outputs` of the design, which the kernel of Lean checks. */
export const outputs = MealyMachine.behavior(machine, state, inputs);

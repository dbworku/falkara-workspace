// Written by the design program from the design `Twice`, so every change by hand is lost when the design program runs.
import { MealyMachine } from '@falkara/simulation';
import { Rational, Stream } from 'effect';

/** The term of the box `box-3` of the design, which the kernel of Lean checks. */
export const box3 = MealyMachine.ofFunction(
  (operands: readonly [Rational.Rational, Rational.Rational]) =>
    Rational.sum(operands[0], operands[1]),
);

/** The term of the box `box-5` of the design, which the kernel of Lean checks. */
export const box5 = MealyMachine.ofFunction(
  (operands: readonly [Rational.Rational, Rational.Rational]) =>
    Rational.sum(operands[0], operands[1]),
);

/** The term of the box `box-6` of the design, which the kernel of Lean checks. */
export const box6 = MealyMachine.ofFunction(
  (operands: readonly [Rational.Rational, Rational.Rational]) =>
    Rational.multiply(operands[0], operands[1]),
);

/** The term of the box `machine` of the design, which the kernel of Lean checks. */
export const machine = MealyMachine.feedback(
  MealyMachine.series(
    MealyMachine.series(
      MealyMachine.ofFunction(
        (value: readonly [Rational.Rational, readonly [Rational.Rational, Rational.Rational]]) =>
          [value, [value[0], value[1][0]] as const] as const,
      ),
      MealyMachine.parallel(MealyMachine.identity(), box3),
    ),
    MealyMachine.series(
      MealyMachine.series(
        MealyMachine.ofFunction(
          (
            value: readonly [
              readonly [Rational.Rational, readonly [Rational.Rational, Rational.Rational]],
              Rational.Rational,
            ],
          ) => [value, [value[1], value[0][1][1]] as const] as const,
        ),
        MealyMachine.parallel(MealyMachine.identity(), box5),
      ),
      MealyMachine.series(
        MealyMachine.series(
          MealyMachine.ofFunction(
            (
              value: readonly [
                readonly [
                  readonly [Rational.Rational, readonly [Rational.Rational, Rational.Rational]],
                  Rational.Rational,
                ],
                Rational.Rational,
              ],
            ) => [value, [value[1], Rational.fromBigInt(2n)] as const] as const,
          ),
          MealyMachine.parallel(MealyMachine.identity(), box6),
        ),
        MealyMachine.ofFunction(
          (
            value: readonly [
              readonly [
                readonly [
                  readonly [Rational.Rational, readonly [Rational.Rational, Rational.Rational]],
                  Rational.Rational,
                ],
                Rational.Rational,
              ],
              Rational.Rational,
            ],
          ) => [value[1], [value[0][0][1], value[0][1]] as const] as const,
        ),
      ),
    ),
  ),
);

/** The term of the box `state` of the design, which the kernel of Lean checks. */
export const state = [
  [
    [undefined, [undefined, undefined] as const] as const,
    [
      [undefined, [undefined, undefined] as const] as const,
      [[undefined, [undefined, undefined] as const] as const, undefined] as const,
    ] as const,
  ] as const,
  [Rational.fromBigInt(0n), Rational.fromBigInt(0n)] as const,
] as const;

/** The term of the box `inputs` of the design, which the kernel of Lean checks. */
export const inputs = Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(2n))), [
  Rational.fromBigInt(1n),
]);

/** The term of the box `outputs` of the design, which the kernel of Lean checks. */
export const outputs = MealyMachine.behavior(machine, state, inputs);

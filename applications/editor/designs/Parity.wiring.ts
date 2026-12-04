// Written by the design program from the design `Parity`, so every change by hand is lost when the design program runs.
import { MealyMachine } from '@falkara/simulation';
import { Stream } from 'effect';

/** The term of the box `box-3` of the design, which the kernel of Lean checks. */
export const box3 = MealyMachine.ofFunction((operands: boolean) => !operands);

/** The term of the box `box-4-negation` of the design, which the kernel of Lean checks. */
export const box4Negation = MealyMachine.ofFunction((operands: boolean) => !operands);

/** The term of the box `box-4-chosen` of the design, which the kernel of Lean checks. */
export const box4Chosen = MealyMachine.ofFunction(
  (operands: readonly [boolean, boolean]) => operands[0] && operands[1],
);

/** The term of the box `box-4-otherwise` of the design, which the kernel of Lean checks. */
export const box4Otherwise = MealyMachine.ofFunction(
  (operands: readonly [boolean, boolean]) => operands[0] && operands[1],
);

/** The term of the box `box-4-or` of the design, which the kernel of Lean checks. */
export const box4Or = MealyMachine.ofFunction(
  (operands: readonly [boolean, boolean]) => operands[0] || operands[1],
);

/** The term of the box `box-7-negation` of the design, which the kernel of Lean checks. */
export const box7Negation = MealyMachine.ofFunction((operands: boolean) => !operands);

/** The term of the box `box-7-chosen` of the design, which the kernel of Lean checks. */
export const box7Chosen = MealyMachine.ofFunction(
  (operands: readonly [boolean, boolean]) => operands[0] && operands[1],
);

/** The term of the box `box-7-otherwise` of the design, which the kernel of Lean checks. */
export const box7Otherwise = MealyMachine.ofFunction(
  (operands: readonly [boolean, boolean]) => operands[0] && operands[1],
);

/** The term of the box `box-7-or` of the design, which the kernel of Lean checks. */
export const box7Or = MealyMachine.ofFunction(
  (operands: readonly [boolean, boolean]) => operands[0] || operands[1],
);

/** The term of the box `machine` of the design, which the kernel of Lean checks. */
export const machine = MealyMachine.feedback(
  MealyMachine.series(
    MealyMachine.series(
      MealyMachine.ofFunction(
        (
          value: readonly [boolean, readonly [boolean, boolean]],
        ): readonly [readonly [boolean, readonly [boolean, boolean]], boolean] =>
          [value, value[1][0]] as const,
      ),
      MealyMachine.parallel(MealyMachine.identity(), box3),
    ),
    MealyMachine.series(
      MealyMachine.series(
        MealyMachine.ofFunction(
          (
            value: readonly [readonly [boolean, readonly [boolean, boolean]], boolean],
          ): readonly [
            readonly [readonly [boolean, readonly [boolean, boolean]], boolean],
            boolean,
          ] => [value, value[0][0]] as const,
        ),
        MealyMachine.parallel(MealyMachine.identity(), box4Negation),
      ),
      MealyMachine.series(
        MealyMachine.series(
          MealyMachine.ofFunction(
            (
              value: readonly [
                readonly [readonly [boolean, readonly [boolean, boolean]], boolean],
                boolean,
              ],
            ): readonly [
              readonly [
                readonly [readonly [boolean, readonly [boolean, boolean]], boolean],
                boolean,
              ],
              boolean,
            ] => [value, value[0][0][1][1]] as const,
          ),
          MealyMachine.parallel(MealyMachine.identity(), box7Negation),
        ),
        MealyMachine.series(
          MealyMachine.series(
            MealyMachine.ofFunction(
              (
                value: readonly [
                  readonly [
                    readonly [readonly [boolean, readonly [boolean, boolean]], boolean],
                    boolean,
                  ],
                  boolean,
                ],
              ): readonly [
                readonly [
                  readonly [
                    readonly [readonly [boolean, readonly [boolean, boolean]], boolean],
                    boolean,
                  ],
                  boolean,
                ],
                readonly [boolean, boolean],
              ] => [value, [value[0][0][0][0], value[0][0][1]] as const] as const,
            ),
            MealyMachine.parallel(MealyMachine.identity(), box4Chosen),
          ),
          MealyMachine.series(
            MealyMachine.series(
              MealyMachine.ofFunction(
                (
                  value: readonly [
                    readonly [
                      readonly [
                        readonly [readonly [boolean, readonly [boolean, boolean]], boolean],
                        boolean,
                      ],
                      boolean,
                    ],
                    boolean,
                  ],
                ): readonly [
                  readonly [boolean, readonly [boolean, boolean]],
                  readonly [boolean, boolean],
                ] =>
                  [
                    [value[1], [value[0][1], value[0][0][0][0][1][1]] as const] as const,
                    [value[0][0][1], value[0][0][0][0][1][0]] as const,
                  ] as const,
              ),
              MealyMachine.parallel(MealyMachine.identity(), box4Otherwise),
            ),
            MealyMachine.series(
              MealyMachine.series(
                MealyMachine.ofFunction(
                  (
                    value: readonly [readonly [boolean, readonly [boolean, boolean]], boolean],
                  ): readonly [
                    readonly [readonly [boolean, readonly [boolean, boolean]], boolean],
                    readonly [boolean, boolean],
                  ] => [value, [value[0][1][0], true] as const] as const,
                ),
                MealyMachine.parallel(MealyMachine.identity(), box7Otherwise),
              ),
              MealyMachine.series(
                MealyMachine.series(
                  MealyMachine.ofFunction(
                    (
                      value: readonly [
                        readonly [readonly [boolean, readonly [boolean, boolean]], boolean],
                        boolean,
                      ],
                    ): readonly [readonly [boolean, boolean], readonly [boolean, boolean]] =>
                      [
                        [value[1], value[0][0][1][1]] as const,
                        [value[0][0][0], value[0][1]] as const,
                      ] as const,
                  ),
                  MealyMachine.parallel(MealyMachine.identity(), box4Or),
                ),
                MealyMachine.series(
                  MealyMachine.series(
                    MealyMachine.ofFunction(
                      (
                        value: readonly [readonly [boolean, boolean], boolean],
                      ): readonly [boolean, readonly [boolean, boolean]] =>
                        [value[0][0], [value[0][1], value[1]] as const] as const,
                    ),
                    MealyMachine.parallel(MealyMachine.identity(), box7Chosen),
                  ),
                  MealyMachine.series(
                    MealyMachine.series(
                      MealyMachine.ofFunction(
                        (value: readonly [boolean, boolean]): readonly [boolean, boolean] =>
                          [value[1], value[0]] as const,
                      ),
                      box7Or,
                    ),
                    MealyMachine.ofFunction(
                      (value: boolean): readonly [boolean, readonly [boolean, boolean]] =>
                        [value, [value, true] as const] as const,
                    ),
                  ),
                ),
              ),
            ),
          ),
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
      [
        [undefined, [undefined, undefined] as const] as const,
        [
          [undefined, [undefined, undefined] as const] as const,
          [
            [undefined, [undefined, undefined] as const] as const,
            [
              [undefined, [undefined, undefined] as const] as const,
              [
                [undefined, [undefined, undefined] as const] as const,
                [
                  [undefined, [undefined, undefined] as const] as const,
                  [[undefined, undefined] as const, undefined] as const,
                ] as const,
              ] as const,
            ] as const,
          ] as const,
        ] as const,
      ] as const,
    ] as const,
  ] as const,
  [false, false] as const,
] as const;

/** The term of the box `inputs` of the design, which the kernel of Lean checks. */
export const inputs = Stream.prepend(
  Stream.prepend(
    Stream.prepend(
      Stream.prepend(Stream.prepend(Stream.forever(Stream.succeed(false)), [true]), [false]),
      [true],
    ),
    [true],
  ),
  [false],
);

/** The term of the box `outputs` of the design, which the kernel of Lean checks. */
export const outputs = MealyMachine.behavior(machine, state, inputs);

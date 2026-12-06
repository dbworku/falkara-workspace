// Written by the translator from `Falkara.Simulation.Coalgebra.MealyMachine`, so every change by hand is lost when the translator runs.
import { Effect, Function, type HKT, Stream } from 'effect';

import * as Coalgebra from '#src/Coalgebra';
import type * as Functor from '#src/Functor';
import type * as BinaryProductFunctor from '#src/Functor/BinaryProductFunctor';
import type * as EffectFunctor from '#src/Functor/EffectFunctor';
import type * as ExponentFunctor from '#src/Functor/ExponentFunctor';

/**
 * A Mealy machine, which gives from every state upon every input an output and the next state in a monad.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Exercise 2.3.2
 */
export interface MealyMachine<
  in Input,
  in out Output,
  in out State,
  out Monad extends HKT.TypeLambda = Functor.Id,
> extends Coalgebra.Coalgebra<
  Functor.Comp<
    Functor.Comp<BinaryProductFunctor.BinaryProductFunctor<Output>, Monad>,
    ExponentFunctor.ExponentFunctor<Input>
  >,
  State
> {
  /** The function that gives the next step of the system from a state. */
  readonly structure: (
    state: State,
  ) => (
    input: Input,
  ) => HKT.Kind<Monad, never, never, never, { readonly output: Output; readonly next: State }>;
}

/**
 * Creates a Mealy machine from the function that gives from every state upon every input an output and the next state.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Exercise 2.3.2
 */
export const make = <Input, Output, State>(fields: {
  /** The function that gives the next step of the system from a state. */
  readonly structure: (
    state: State,
  ) => (
    input: Input,
  ) => HKT.Kind<Functor.Id, never, never, never, { readonly output: Output; readonly next: State }>;
}): MealyMachine<Input, Output, State> => of(fields);

/**
 * Creates a system from its fields, as every other constructor and every combinator of the system does.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Exercise 2.3.2
 */
export const of = <Input, Output, State, Monad extends HKT.TypeLambda = Functor.Id>(fields: {
  /** The function that gives the next step of the system from a state. */
  readonly structure: (
    state: State,
  ) => (
    input: Input,
  ) => HKT.Kind<Monad, never, never, never, { readonly output: Output; readonly next: State }>;
}): MealyMachine<Input, Output, State, Monad> => ({
  structure: fields.structure,
  pipe: Coalgebra.pipeMethod,
  [Coalgebra.TypeId]: Coalgebra.TypeId,
});

/**
 * Creates a Mealy machine whose every step is an effect from the function that gives from every state upon every input the effect of an output and the next state, taking its types from the annotations of the parameters of the function and from the effects it gives.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Exercise 2.3.2
 */
export const makeEffect = <Input, Output, State, E, R>(fields: {
  /** The function that gives the next step of the system from a state. */
  readonly structure: (
    state: State,
  ) => (
    input: Input,
  ) => HKT.Kind<
    EffectFunctor.EffectFunctor<E, R>,
    never,
    never,
    never,
    { readonly output: Output; readonly next: State }
  >;
}): MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>> => of(fields);

/**
 * The behavior of a Mealy machine, which gives from every state upon a stream of inputs the stream of the outputs that the machine gives upon the inputs one after another.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export function behavior<Input, Output, State, E = never, R = never>(
  machine: MealyMachine<Input, Output, State>,
  state: State,
  inputs: Stream.Stream<Input, E, R>,
): Stream.Stream<Output, E, R>;
export function behavior<Input, Output, State>(
  machine: MealyMachine<Input, Output, State>,
  state: State,
): <E = never, R = never>(inputs: Stream.Stream<Input, E, R>) => Stream.Stream<Output, E, R>;
export function behavior<Input, Output, State, E, R>(
  machine: MealyMachine<Input, Output, State>,
  state: State,
  inputs?: Stream.Stream<Input, E, R>,
):
  | Stream.Stream<Output, E, R>
  | ((inputs: Stream.Stream<Input, E, R>) => Stream.Stream<Output, E, R>) {
  if (inputs === undefined) return (piped) => behavior(machine, state, piped);
  return Stream.mapAccum(
    inputs,
    () => state,
    Function.flow(
      (current: State, input: Input) => {
        const step = machine.structure(current);
        const result = step(input);
        return [result.output, result.next] as const;
      },
      ([output, next]) => [next, [output]] as const,
    ),
  );
}

/**
 * The steps of a Mealy machine, which gives from every state upon a stream of inputs the stream of the steps that the machine takes upon the inputs one after another, each an output with the next state, the behavior of the machine whose output is the whole step.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 generalizes Definition 2.3.1
 */
export function steps<Input, Output, State, E = never, R = never>(
  machine: MealyMachine<Input, Output, State>,
  state: State,
  inputs: Stream.Stream<Input, E, R>,
): Stream.Stream<{ readonly output: Output; readonly next: State }, E, R>;
export function steps<Input, Output, State>(
  machine: MealyMachine<Input, Output, State>,
  state: State,
): <E = never, R = never>(
  inputs: Stream.Stream<Input, E, R>,
) => Stream.Stream<{ readonly output: Output; readonly next: State }, E, R>;
export function steps<Input, Output, State, E, R>(
  machine: MealyMachine<Input, Output, State>,
  state: State,
  inputs?: Stream.Stream<Input, E, R>,
):
  | Stream.Stream<{ readonly output: Output; readonly next: State }, E, R>
  | ((
      inputs: Stream.Stream<Input, E, R>,
    ) => Stream.Stream<{ readonly output: Output; readonly next: State }, E, R>) {
  if (inputs === undefined) return (piped) => steps(machine, state, piped);
  return Stream.mapAccum(
    inputs,
    () => state,
    Function.flow(
      (current: State, input: Input) => {
        const step = machine.structure(current);
        const result = step(input);
        return [result, result.next] as const;
      },
      ([output, next]) => [next, [output]] as const,
    ),
  );
}

/**
 * The machine that maps every output of a Mealy machine by a function, upon the state space of the machine.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans
 */
export function mapOutput<Input, Output, MappedOutput, State>(
  machine: MealyMachine<Input, Output, State>,
  f: (output: Output) => MappedOutput,
): MealyMachine<Input, MappedOutput, State>;
export function mapOutput<Output, MappedOutput>(
  f: (output: Output) => MappedOutput,
): <Input, State>(
  machine: MealyMachine<Input, Output, State>,
) => MealyMachine<Input, MappedOutput, State>;
export function mapOutput<Input, Output, MappedOutput, State>(
  ...args:
    | readonly [MealyMachine<Input, Output, State>, (output: Output) => MappedOutput]
    | readonly [(output: Output) => MappedOutput]
):
  | MealyMachine<Input, MappedOutput, State>
  | ((machine: MealyMachine<Input, Output, State>) => MealyMachine<Input, MappedOutput, State>) {
  if (args.length === 1) {
    const f = args[0];
    return (piped) => mapOutput(piped, f);
  } else {
    const machine = args[0];
    const f = args[1];
    return of({
      structure: (state: State) => {
        const step = machine.structure(state);
        return (input: Input) => {
          const result = step(input);
          return { output: f(result.output), next: result.next };
        };
      },
    });
  }
}

/**
 * The machine that maps every output of a Mealy machine whose every step is an effect by a function, upon the state space of the machine.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans
 */
export function mapOutputEffect<Input, Output, MappedOutput, State, E, R>(
  machine: MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
  f: (output: Output) => MappedOutput,
): MealyMachine<Input, MappedOutput, State, EffectFunctor.EffectFunctor<E, R>>;
export function mapOutputEffect<Output, MappedOutput>(
  f: (output: Output) => MappedOutput,
): <Input, State, E, R>(
  machine: MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
) => MealyMachine<Input, MappedOutput, State, EffectFunctor.EffectFunctor<E, R>>;
export function mapOutputEffect<Input, Output, MappedOutput, State, E, R>(
  ...args:
    | readonly [
        MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
        (output: Output) => MappedOutput,
      ]
    | readonly [(output: Output) => MappedOutput]
):
  | MealyMachine<Input, MappedOutput, State, EffectFunctor.EffectFunctor<E, R>>
  | ((
      machine: MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
    ) => MealyMachine<Input, MappedOutput, State, EffectFunctor.EffectFunctor<E, R>>) {
  if (args.length === 1) {
    const f = args[0];
    return (piped) => mapOutputEffect(piped, f);
  } else {
    const machine = args[0];
    const f = args[1];
    return of({
      structure: (state: State) => {
        const step = machine.structure(state);
        return (input: Input) =>
          Effect.map(step(input), (result) => ({ output: f(result.output), next: result.next }));
      },
    });
  }
}

/**
 * The machine that maps every input by a function before a Mealy machine takes it, upon the state space of the machine.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans
 */
export function mapInput<Input, MappedInput, Output, State, Monad extends HKT.TypeLambda>(
  machine: MealyMachine<Input, Output, State, Monad>,
  f: (input: MappedInput) => Input,
): MealyMachine<MappedInput, Output, State, Monad>;
export function mapInput<Input, MappedInput>(
  f: (input: MappedInput) => Input,
): <Output, State, Monad extends HKT.TypeLambda>(
  machine: MealyMachine<Input, Output, State, Monad>,
) => MealyMachine<MappedInput, Output, State, Monad>;
export function mapInput<Input, MappedInput, Output, State, Monad extends HKT.TypeLambda>(
  ...args:
    | readonly [MealyMachine<Input, Output, State, Monad>, (input: MappedInput) => Input]
    | readonly [(input: MappedInput) => Input]
):
  | MealyMachine<MappedInput, Output, State, Monad>
  | ((
      machine: MealyMachine<Input, Output, State, Monad>,
    ) => MealyMachine<MappedInput, Output, State, Monad>) {
  if (args.length === 1) {
    const f = args[0];
    return (piped) => mapInput(piped, f);
  } else {
    const machine = args[0];
    const f = args[1];
    return of({
      structure: (state: State) => {
        const step = machine.structure(state);
        return (input: MappedInput) => step(f(input));
      },
    });
  }
}

/**
 * The machine that feeds every output of a Mealy machine into another as its input, upon the pairs of the states of the two machines.
 *
 * @see https://doi.org/10.1051/ita:2002009 Definition 2.4
 */
export function series<Input, Middle, Output, FirstState, SecondState>(
  first: MealyMachine<Input, Middle, FirstState>,
  second: MealyMachine<Middle, Output, SecondState>,
): MealyMachine<Input, Output, readonly [FirstState, SecondState]>;
export function series<Middle, Output, SecondState>(
  second: MealyMachine<Middle, Output, SecondState>,
): <Input, FirstState>(
  first: MealyMachine<Input, Middle, FirstState>,
) => MealyMachine<Input, Output, readonly [FirstState, SecondState]>;
export function series<Input, Middle, Output, FirstState, SecondState>(
  ...args:
    | readonly [MealyMachine<Input, Middle, FirstState>, MealyMachine<Middle, Output, SecondState>]
    | readonly [MealyMachine<Middle, Output, SecondState>]
):
  | MealyMachine<Input, Output, readonly [FirstState, SecondState]>
  | ((
      first: MealyMachine<Input, Middle, FirstState>,
    ) => MealyMachine<Input, Output, readonly [FirstState, SecondState]>) {
  if (args.length === 1) {
    const second = args[0];
    return (piped) => series(piped, second);
  } else {
    const first = args[0];
    const second = args[1];
    return of({
      structure: ([firstState, secondState]: readonly [FirstState, SecondState]) => {
        const firstStep = first.structure(firstState);
        const secondStep = second.structure(secondState);
        return (input: Input) => {
          const firstResult = firstStep(input);
          const secondResult = secondStep(firstResult.output);
          return {
            output: secondResult.output,
            next: [firstResult.next, secondResult.next] as const,
          };
        };
      },
    });
  }
}

/**
 * The machine that feeds every output of a Mealy machine whose every step is an effect into another as its input, upon the pairs of the states of the two machines, running the effect of the first machine before the effect of the second.
 *
 * @see https://doi.org/10.1051/ita:2002009 Definition 2.4
 */
export function seriesEffect<Input, Middle, Output, FirstState, SecondState, E, R, E2, R2>(
  first: MealyMachine<Input, Middle, FirstState, EffectFunctor.EffectFunctor<E, R>>,
  second: MealyMachine<Middle, Output, SecondState, EffectFunctor.EffectFunctor<E2, R2>>,
): MealyMachine<
  Input,
  Output,
  readonly [FirstState, SecondState],
  EffectFunctor.EffectFunctor<E | E2, R | R2>
>;
export function seriesEffect<Middle, Output, SecondState, E2, R2>(
  second: MealyMachine<Middle, Output, SecondState, EffectFunctor.EffectFunctor<E2, R2>>,
): <Input, FirstState, E, R>(
  first: MealyMachine<Input, Middle, FirstState, EffectFunctor.EffectFunctor<E, R>>,
) => MealyMachine<
  Input,
  Output,
  readonly [FirstState, SecondState],
  EffectFunctor.EffectFunctor<E | E2, R | R2>
>;
export function seriesEffect<Input, Middle, Output, FirstState, SecondState, E, R, E2, R2>(
  ...args:
    | readonly [
        MealyMachine<Input, Middle, FirstState, EffectFunctor.EffectFunctor<E, R>>,
        MealyMachine<Middle, Output, SecondState, EffectFunctor.EffectFunctor<E2, R2>>,
      ]
    | readonly [MealyMachine<Middle, Output, SecondState, EffectFunctor.EffectFunctor<E2, R2>>]
):
  | MealyMachine<
      Input,
      Output,
      readonly [FirstState, SecondState],
      EffectFunctor.EffectFunctor<E | E2, R | R2>
    >
  | ((
      first: MealyMachine<Input, Middle, FirstState, EffectFunctor.EffectFunctor<E, R>>,
    ) => MealyMachine<
      Input,
      Output,
      readonly [FirstState, SecondState],
      EffectFunctor.EffectFunctor<E | E2, R | R2>
    >) {
  if (args.length === 1) {
    const second = args[0];
    return (piped) => seriesEffect(piped, second);
  } else {
    const first = args[0];
    const second = args[1];
    return of({
      structure: ([firstState, secondState]: readonly [FirstState, SecondState]) => {
        const firstStep = first.structure(firstState);
        const secondStep = second.structure(secondState);
        return (input: Input) =>
          Effect.flatMap(firstStep(input), (firstResult) =>
            Effect.map(secondStep(firstResult.output), (secondResult) => ({
              output: secondResult.output,
              next: [firstResult.next, secondResult.next] as const,
            })),
          );
      },
    });
  }
}

/**
 * The machine that runs two Mealy machines side by side, each upon its part of every input, upon the pairs of the states of the two machines.
 *
 * @see https://doi.org/10.1051/ita:2002009 Definition 2.4
 */
export function parallel<
  FirstInput,
  FirstOutput,
  SecondInput,
  SecondOutput,
  FirstState,
  SecondState,
>(
  first: MealyMachine<FirstInput, FirstOutput, FirstState>,
  second: MealyMachine<SecondInput, SecondOutput, SecondState>,
): MealyMachine<
  readonly [FirstInput, SecondInput],
  readonly [FirstOutput, SecondOutput],
  readonly [FirstState, SecondState]
>;
export function parallel<SecondInput, SecondOutput, SecondState>(
  second: MealyMachine<SecondInput, SecondOutput, SecondState>,
): <FirstInput, FirstOutput, FirstState>(
  first: MealyMachine<FirstInput, FirstOutput, FirstState>,
) => MealyMachine<
  readonly [FirstInput, SecondInput],
  readonly [FirstOutput, SecondOutput],
  readonly [FirstState, SecondState]
>;
export function parallel<
  FirstInput,
  FirstOutput,
  SecondInput,
  SecondOutput,
  FirstState,
  SecondState,
>(
  ...args:
    | readonly [
        MealyMachine<FirstInput, FirstOutput, FirstState>,
        MealyMachine<SecondInput, SecondOutput, SecondState>,
      ]
    | readonly [MealyMachine<SecondInput, SecondOutput, SecondState>]
):
  | MealyMachine<
      readonly [FirstInput, SecondInput],
      readonly [FirstOutput, SecondOutput],
      readonly [FirstState, SecondState]
    >
  | ((
      first: MealyMachine<FirstInput, FirstOutput, FirstState>,
    ) => MealyMachine<
      readonly [FirstInput, SecondInput],
      readonly [FirstOutput, SecondOutput],
      readonly [FirstState, SecondState]
    >) {
  if (args.length === 1) {
    const second = args[0];
    return (piped) => parallel(piped, second);
  } else {
    const first = args[0];
    const second = args[1];
    return of({
      structure: ([firstState, secondState]: readonly [FirstState, SecondState]) => {
        const firstStep = first.structure(firstState);
        const secondStep = second.structure(secondState);
        return ([firstInput, secondInput]: readonly [FirstInput, SecondInput]) => {
          const firstResult = firstStep(firstInput);
          const secondResult = secondStep(secondInput);
          return {
            output: [firstResult.output, secondResult.output] as const,
            next: [firstResult.next, secondResult.next] as const,
          };
        };
      },
    });
  }
}

/**
 * The machine that runs two Mealy machines whose every step is an effect side by side, each upon its part of every input, upon the pairs of the states of the two machines, running the effect of the first machine before the effect of the second.
 *
 * @see https://doi.org/10.1051/ita:2002009 Definition 2.4
 */
export function parallelEffect<
  FirstInput,
  FirstOutput,
  SecondInput,
  SecondOutput,
  FirstState,
  SecondState,
  E,
  R,
  E2,
  R2,
>(
  first: MealyMachine<FirstInput, FirstOutput, FirstState, EffectFunctor.EffectFunctor<E, R>>,
  second: MealyMachine<SecondInput, SecondOutput, SecondState, EffectFunctor.EffectFunctor<E2, R2>>,
): MealyMachine<
  readonly [FirstInput, SecondInput],
  readonly [FirstOutput, SecondOutput],
  readonly [FirstState, SecondState],
  EffectFunctor.EffectFunctor<E | E2, R | R2>
>;
export function parallelEffect<SecondInput, SecondOutput, SecondState, E2, R2>(
  second: MealyMachine<SecondInput, SecondOutput, SecondState, EffectFunctor.EffectFunctor<E2, R2>>,
): <FirstInput, FirstOutput, FirstState, E, R>(
  first: MealyMachine<FirstInput, FirstOutput, FirstState, EffectFunctor.EffectFunctor<E, R>>,
) => MealyMachine<
  readonly [FirstInput, SecondInput],
  readonly [FirstOutput, SecondOutput],
  readonly [FirstState, SecondState],
  EffectFunctor.EffectFunctor<E | E2, R | R2>
>;
export function parallelEffect<
  FirstInput,
  FirstOutput,
  SecondInput,
  SecondOutput,
  FirstState,
  SecondState,
  E,
  R,
  E2,
  R2,
>(
  ...args:
    | readonly [
        MealyMachine<FirstInput, FirstOutput, FirstState, EffectFunctor.EffectFunctor<E, R>>,
        MealyMachine<SecondInput, SecondOutput, SecondState, EffectFunctor.EffectFunctor<E2, R2>>,
      ]
    | readonly [
        MealyMachine<SecondInput, SecondOutput, SecondState, EffectFunctor.EffectFunctor<E2, R2>>,
      ]
):
  | MealyMachine<
      readonly [FirstInput, SecondInput],
      readonly [FirstOutput, SecondOutput],
      readonly [FirstState, SecondState],
      EffectFunctor.EffectFunctor<E | E2, R | R2>
    >
  | ((
      first: MealyMachine<FirstInput, FirstOutput, FirstState, EffectFunctor.EffectFunctor<E, R>>,
    ) => MealyMachine<
      readonly [FirstInput, SecondInput],
      readonly [FirstOutput, SecondOutput],
      readonly [FirstState, SecondState],
      EffectFunctor.EffectFunctor<E | E2, R | R2>
    >) {
  if (args.length === 1) {
    const second = args[0];
    return (piped) => parallelEffect(piped, second);
  } else {
    const first = args[0];
    const second = args[1];
    return of({
      structure: ([firstState, secondState]: readonly [FirstState, SecondState]) => {
        const firstStep = first.structure(firstState);
        const secondStep = second.structure(secondState);
        return ([firstInput, secondInput]: readonly [FirstInput, SecondInput]) =>
          Effect.zipWith(
            firstStep(firstInput),
            secondStep(secondInput),
            (firstResult, secondResult) => ({
              output: [firstResult.output, secondResult.output] as const,
              next: [firstResult.next, secondResult.next] as const,
            }),
          );
      },
    });
  }
}

/**
 * The machine that gives upon every input the value of a function at the input, upon a state that holds nothing.
 *
 * @see https://doi.org/10.1051/ita:2002009 Section 2.2
 */
export const ofFunction = <Input, Output>(
  f: (input: Input) => Output,
): MealyMachine<Input, Output, void> =>
  of({ structure: (state: void) => (input: Input) => ({ output: f(input), next: state }) });

/**
 * The machine whose every step is an effect that gives upon every input the value of a function at the input and fails with nothing, upon a state that holds nothing.
 *
 * @see https://doi.org/10.1051/ita:2002009 Section 2.2
 */
export const ofFunctionEffect = <Input, Output, E = never, R = never>(
  f: (input: Input) => Output,
): MealyMachine<Input, Output, void, EffectFunctor.EffectFunctor<E, R>> =>
  of({
    structure: (state: void) => (input: Input) => Effect.succeed({ output: f(input), next: state }),
  });

/**
 * The machine that gives every input as its output, upon a state that holds nothing.
 *
 * @see https://doi.org/10.1051/ita:2002009 Definition 2.4
 */
export const identity = <Value>(): MealyMachine<Value, Value, void> =>
  ofFunction((value: Value) => value);

/**
 * The machine whose every step is an effect that gives every input as its output and fails with nothing, upon a state that holds nothing.
 *
 * @see https://doi.org/10.1051/ita:2002009 Definition 2.4
 */
export const identityEffect = <Value, E = never, R = never>(): MealyMachine<
  Value,
  Value,
  void,
  EffectFunctor.EffectFunctor<E, R>
> => ofFunctionEffect((value: Value) => value);

/**
 * The machine that feeds the second part of every output of a Mealy machine back as the second part of its next input, upon the pairs of a state of the machine and the value fed back, so the first value fed back is a part of the state that it starts from.
 *
 * @see https://doi.org/10.1051/ita:2002009 Proposition 2.5
 */
export const feedback = <Input, Output, Loop, State>(
  machine: MealyMachine<readonly [Input, Loop], readonly [Output, Loop], State>,
): MealyMachine<Input, Output, readonly [State, Loop]> =>
  of({
    structure: ([state, loop]: readonly [State, Loop]) => {
      const step = machine.structure(state);
      return (input: Input) => {
        const result = step([input, loop] as const);
        return { output: result.output[0], next: [result.next, result.output[1]] as const };
      };
    },
  });

/**
 * The machine that feeds the second part of every output of a Mealy machine whose every step is an effect back as the second part of its next input, upon the pairs of a state of the machine and the value fed back, so the first value fed back is a part of the state that it starts from.
 *
 * @see https://doi.org/10.1051/ita:2002009 Proposition 2.5
 */
export const feedbackEffect = <Input, Output, Loop, State, E, R>(
  machine: MealyMachine<
    readonly [Input, Loop],
    readonly [Output, Loop],
    State,
    EffectFunctor.EffectFunctor<E, R>
  >,
): MealyMachine<Input, Output, readonly [State, Loop], EffectFunctor.EffectFunctor<E, R>> =>
  of({
    structure: ([state, loop]: readonly [State, Loop]) => {
      const step = machine.structure(state);
      return (input: Input) =>
        Effect.map(step([input, loop] as const), (result) => ({
          output: result.output[0],
          next: [result.next, result.output[1]] as const,
        }));
    },
  });

/**
 * The behavior of a Mealy machine whose every step is an effect, which gives from every state upon a stream of inputs the stream of the outputs that the machine gives upon the inputs one after another, and fails where a step or the inputs fail.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 generalizes Definition 2.3.1
 */
export function behaviorEffect<Input, Output, State, E, R, E2 = never, R2 = never>(
  machine: MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
  inputs: Stream.Stream<Input, E2, R2>,
): Stream.Stream<Output, E | E2, R | R2>;
export function behaviorEffect<Input, Output, State, E, R>(
  machine: MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
): <E2 = never, R2 = never>(
  inputs: Stream.Stream<Input, E2, R2>,
) => Stream.Stream<Output, E | E2, R | R2>;
export function behaviorEffect<Input, Output, State, E, R, E2, R2>(
  machine: MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
  inputs?: Stream.Stream<Input, E2, R2>,
):
  | Stream.Stream<Output, E | E2, R | R2>
  | ((inputs: Stream.Stream<Input, E2, R2>) => Stream.Stream<Output, E | E2, R | R2>) {
  if (inputs === undefined) return (piped) => behaviorEffect(machine, state, piped);
  return Stream.mapAccumEffect(
    inputs,
    () => state,
    Function.flow(
      (current: State, input: Input) => {
        const step = machine.structure(current);
        return Effect.map(step(input), (result) => [result.output, result.next] as const);
      },
      Effect.map(([output, next]) => [next, [output]] as const),
    ),
  );
}

/**
 * The steps of a Mealy machine whose every step is an effect, which gives from every state upon a stream of inputs the stream of the steps that the machine takes upon the inputs one after another, each an output with the next state, and fails where a step or the inputs fail.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 generalizes Definition 2.3.1
 */
export function stepsEffect<Input, Output, State, E, R, E2 = never, R2 = never>(
  machine: MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
  inputs: Stream.Stream<Input, E2, R2>,
): Stream.Stream<{ readonly output: Output; readonly next: State }, E | E2, R | R2>;
export function stepsEffect<Input, Output, State, E, R>(
  machine: MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
): <E2 = never, R2 = never>(
  inputs: Stream.Stream<Input, E2, R2>,
) => Stream.Stream<{ readonly output: Output; readonly next: State }, E | E2, R | R2>;
export function stepsEffect<Input, Output, State, E, R, E2, R2>(
  machine: MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
  inputs?: Stream.Stream<Input, E2, R2>,
):
  | Stream.Stream<{ readonly output: Output; readonly next: State }, E | E2, R | R2>
  | ((
      inputs: Stream.Stream<Input, E2, R2>,
    ) => Stream.Stream<{ readonly output: Output; readonly next: State }, E | E2, R | R2>) {
  if (inputs === undefined) return (piped) => stepsEffect(machine, state, piped);
  return Stream.mapAccumEffect(
    inputs,
    () => state,
    Function.flow(
      (current: State, input: Input) => {
        const step = machine.structure(current);
        return Effect.map(step(input), (result) => [result, result.next] as const);
      },
      Effect.map(([output, next]) => [next, [output]] as const),
    ),
  );
}

// Written by the translator from `Falkara.Simulation.Coalgebra.MealyMachine`, so every change by hand is lost when the translator runs.
import { Effect, Function, type HKT, Stream } from 'effect';

import type * as Coalgebra from '#src/Coalgebra.theory';
import type * as Functor from '#src/Functor.theory';
import type * as BinaryProductFunctor from '#src/Functor/BinaryProductFunctor.theory';
import type * as EffectFunctor from '#src/Functor/EffectFunctor.theory';
import type * as ExponentFunctor from '#src/Functor/ExponentFunctor.theory';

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
export const make = <Input, Output, State>(fields: MealyMachine<Input, Output, State>) => fields;

/**
 * Creates a Mealy machine whose every step is an effect from the function that gives from every state upon every input the effect of an output and the next state, taking its types from the annotations of the parameters of the function and from the effects it gives.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Exercise 2.3.2
 */
export const makeEffect = <Input, Output, State, E, R>(
  fields: MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
) => fields;

/**
 * The behavior of a Mealy machine, which gives from every state upon a stream of inputs the stream of the outputs that the machine gives upon the inputs one after another.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export interface Behavior {
  <Input, Output, State, E = never, R = never>(
    machine: MealyMachine<Input, Output, State>,
    state: State,
    inputs: Stream.Stream<Input, E, R>,
  ): Stream.Stream<Output, E, R>;
  <Input, Output, State>(
    machine: MealyMachine<Input, Output, State>,
    state: State,
  ): <E = never, R = never>(inputs: Stream.Stream<Input, E, R>) => Stream.Stream<Output, E, R>;
}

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
    Function.constant(state),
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
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export interface Steps {
  <Input, Output, State, E = never, R = never>(
    machine: MealyMachine<Input, Output, State>,
    state: State,
    inputs: Stream.Stream<Input, E, R>,
  ): Stream.Stream<{ readonly output: Output; readonly next: State }, E, R>;
  <Input, Output, State>(
    machine: MealyMachine<Input, Output, State>,
    state: State,
  ): <E = never, R = never>(
    inputs: Stream.Stream<Input, E, R>,
  ) => Stream.Stream<{ readonly output: Output; readonly next: State }, E, R>;
}

/**
 * The steps of a Mealy machine, which gives from every state upon a stream of inputs the stream of the steps that the machine takes upon the inputs one after another, each an output with the next state, the behavior of the machine whose output is the whole step.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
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
    Function.constant(state),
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

/** The machine that maps every output of a Mealy machine by a function, upon the state space of the machine. */
export interface MapOutput {
  <Input, Output, MappedOutput, State>(
    machine: MealyMachine<Input, Output, State>,
    f: (output: Output) => MappedOutput,
  ): MealyMachine<Input, MappedOutput, State>;
  <Output, MappedOutput>(
    f: (output: Output) => MappedOutput,
  ): <Input, State>(
    machine: MealyMachine<Input, Output, State>,
  ) => MealyMachine<Input, MappedOutput, State>;
}

/** The machine that maps every output of a Mealy machine by a function, upon the state space of the machine. */
export const mapOutput: MapOutput = Function.dual(
  2,
  <Input, Output, MappedOutput, State>(
    machine: MealyMachine<Input, Output, State>,
    f: (output: Output) => MappedOutput,
  ): MealyMachine<Input, MappedOutput, State> => ({
    structure: (state: State) => {
      const step = machine.structure(state);
      return (input: Input) => {
        const result = step(input);
        return { output: f(result.output), next: result.next };
      };
    },
  }),
);

/** The machine that maps every output of a Mealy machine whose every step is an effect by a function, upon the state space of the machine. */
export interface MapOutputEffect {
  <Input, Output, MappedOutput, State, E, R>(
    machine: MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
    f: (output: Output) => MappedOutput,
  ): MealyMachine<Input, MappedOutput, State, EffectFunctor.EffectFunctor<E, R>>;
  <Output, MappedOutput>(
    f: (output: Output) => MappedOutput,
  ): <Input, State, E, R>(
    machine: MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
  ) => MealyMachine<Input, MappedOutput, State, EffectFunctor.EffectFunctor<E, R>>;
}

/** The machine that maps every output of a Mealy machine whose every step is an effect by a function, upon the state space of the machine. */
export const mapOutputEffect: MapOutputEffect = Function.dual(
  2,
  <Input, Output, MappedOutput, State, E, R>(
    machine: MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
    f: (output: Output) => MappedOutput,
  ): MealyMachine<Input, MappedOutput, State, EffectFunctor.EffectFunctor<E, R>> => ({
    structure: (state: State) => {
      const step = machine.structure(state);
      return (input: Input) =>
        Effect.map(step(input), (result) => ({ output: f(result.output), next: result.next }));
    },
  }),
);

/** The machine that maps every input by a function before a Mealy machine takes it, upon the state space of the machine. */
export interface MapInput {
  <Input, MappedInput, Output, State, Monad extends HKT.TypeLambda>(
    machine: MealyMachine<Input, Output, State, Monad>,
    f: (input: MappedInput) => Input,
  ): MealyMachine<MappedInput, Output, State, Monad>;
  <Input, MappedInput>(
    f: (input: MappedInput) => Input,
  ): <Output, State, Monad extends HKT.TypeLambda>(
    machine: MealyMachine<Input, Output, State, Monad>,
  ) => MealyMachine<MappedInput, Output, State, Monad>;
}

/** The machine that maps every input by a function before a Mealy machine takes it, upon the state space of the machine. */
export const mapInput: MapInput = Function.dual(
  2,
  <Input, MappedInput, Output, State, Monad extends HKT.TypeLambda>(
    machine: MealyMachine<Input, Output, State, Monad>,
    f: (input: MappedInput) => Input,
  ): MealyMachine<MappedInput, Output, State, Monad> => ({
    structure: (state: State) => {
      const step = machine.structure(state);
      return (input: MappedInput) => step(f(input));
    },
  }),
);

/** The machine that feeds every output of a Mealy machine into another as its input, upon the pairs of the states of the two machines. */
export interface Series {
  <Input, Middle, Output, FirstState, SecondState>(
    first: MealyMachine<Input, Middle, FirstState>,
    second: MealyMachine<Middle, Output, SecondState>,
  ): MealyMachine<Input, Output, readonly [FirstState, SecondState]>;
  <Middle, Output, SecondState>(
    second: MealyMachine<Middle, Output, SecondState>,
  ): <Input, FirstState>(
    first: MealyMachine<Input, Middle, FirstState>,
  ) => MealyMachine<Input, Output, readonly [FirstState, SecondState]>;
}

/** The machine that feeds every output of a Mealy machine into another as its input, upon the pairs of the states of the two machines. */
export const series: Series = Function.dual(
  2,
  <Input, Middle, Output, FirstState, SecondState>(
    first: MealyMachine<Input, Middle, FirstState>,
    second: MealyMachine<Middle, Output, SecondState>,
  ): MealyMachine<Input, Output, readonly [FirstState, SecondState]> => ({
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
  }),
);

/** The machine that feeds every output of a Mealy machine whose every step is an effect into another as its input, upon the pairs of the states of the two machines, running the effect of the first machine before the effect of the second. */
export interface SeriesEffect {
  <Input, Middle, Output, FirstState, SecondState, E, R, E2, R2>(
    first: MealyMachine<Input, Middle, FirstState, EffectFunctor.EffectFunctor<E, R>>,
    second: MealyMachine<Middle, Output, SecondState, EffectFunctor.EffectFunctor<E2, R2>>,
  ): MealyMachine<
    Input,
    Output,
    readonly [FirstState, SecondState],
    EffectFunctor.EffectFunctor<E | E2, R | R2>
  >;
  <Middle, Output, SecondState, E2, R2>(
    second: MealyMachine<Middle, Output, SecondState, EffectFunctor.EffectFunctor<E2, R2>>,
  ): <Input, FirstState, E, R>(
    first: MealyMachine<Input, Middle, FirstState, EffectFunctor.EffectFunctor<E, R>>,
  ) => MealyMachine<
    Input,
    Output,
    readonly [FirstState, SecondState],
    EffectFunctor.EffectFunctor<E | E2, R | R2>
  >;
}

/** The machine that feeds every output of a Mealy machine whose every step is an effect into another as its input, upon the pairs of the states of the two machines, running the effect of the first machine before the effect of the second. */
export const seriesEffect: SeriesEffect = Function.dual(
  2,
  <Input, Middle, Output, FirstState, SecondState, E, R, E2, R2>(
    first: MealyMachine<Input, Middle, FirstState, EffectFunctor.EffectFunctor<E, R>>,
    second: MealyMachine<Middle, Output, SecondState, EffectFunctor.EffectFunctor<E2, R2>>,
  ): MealyMachine<
    Input,
    Output,
    readonly [FirstState, SecondState],
    EffectFunctor.EffectFunctor<E | E2, R | R2>
  > => ({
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
  }),
);

/** The machine that runs two Mealy machines side by side, each upon its part of every input, upon the pairs of the states of the two machines. */
export interface Parallel {
  <FirstInput, FirstOutput, SecondInput, SecondOutput, FirstState, SecondState>(
    first: MealyMachine<FirstInput, FirstOutput, FirstState>,
    second: MealyMachine<SecondInput, SecondOutput, SecondState>,
  ): MealyMachine<
    readonly [FirstInput, SecondInput],
    readonly [FirstOutput, SecondOutput],
    readonly [FirstState, SecondState]
  >;
  <SecondInput, SecondOutput, SecondState>(
    second: MealyMachine<SecondInput, SecondOutput, SecondState>,
  ): <FirstInput, FirstOutput, FirstState>(
    first: MealyMachine<FirstInput, FirstOutput, FirstState>,
  ) => MealyMachine<
    readonly [FirstInput, SecondInput],
    readonly [FirstOutput, SecondOutput],
    readonly [FirstState, SecondState]
  >;
}

/** The machine that runs two Mealy machines side by side, each upon its part of every input, upon the pairs of the states of the two machines. */
export const parallel: Parallel = Function.dual(
  2,
  <FirstInput, FirstOutput, SecondInput, SecondOutput, FirstState, SecondState>(
    first: MealyMachine<FirstInput, FirstOutput, FirstState>,
    second: MealyMachine<SecondInput, SecondOutput, SecondState>,
  ): MealyMachine<
    readonly [FirstInput, SecondInput],
    readonly [FirstOutput, SecondOutput],
    readonly [FirstState, SecondState]
  > => ({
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
  }),
);

/** The machine that runs two Mealy machines whose every step is an effect side by side, each upon its part of every input, upon the pairs of the states of the two machines, running the effect of the first machine before the effect of the second. */
export interface ParallelEffect {
  <FirstInput, FirstOutput, SecondInput, SecondOutput, FirstState, SecondState, E, R, E2, R2>(
    first: MealyMachine<FirstInput, FirstOutput, FirstState, EffectFunctor.EffectFunctor<E, R>>,
    second: MealyMachine<
      SecondInput,
      SecondOutput,
      SecondState,
      EffectFunctor.EffectFunctor<E2, R2>
    >,
  ): MealyMachine<
    readonly [FirstInput, SecondInput],
    readonly [FirstOutput, SecondOutput],
    readonly [FirstState, SecondState],
    EffectFunctor.EffectFunctor<E | E2, R | R2>
  >;
  <SecondInput, SecondOutput, SecondState, E2, R2>(
    second: MealyMachine<
      SecondInput,
      SecondOutput,
      SecondState,
      EffectFunctor.EffectFunctor<E2, R2>
    >,
  ): <FirstInput, FirstOutput, FirstState, E, R>(
    first: MealyMachine<FirstInput, FirstOutput, FirstState, EffectFunctor.EffectFunctor<E, R>>,
  ) => MealyMachine<
    readonly [FirstInput, SecondInput],
    readonly [FirstOutput, SecondOutput],
    readonly [FirstState, SecondState],
    EffectFunctor.EffectFunctor<E | E2, R | R2>
  >;
}

/** The machine that runs two Mealy machines whose every step is an effect side by side, each upon its part of every input, upon the pairs of the states of the two machines, running the effect of the first machine before the effect of the second. */
export const parallelEffect: ParallelEffect = Function.dual(
  2,
  <FirstInput, FirstOutput, SecondInput, SecondOutput, FirstState, SecondState, E, R, E2, R2>(
    first: MealyMachine<FirstInput, FirstOutput, FirstState, EffectFunctor.EffectFunctor<E, R>>,
    second: MealyMachine<
      SecondInput,
      SecondOutput,
      SecondState,
      EffectFunctor.EffectFunctor<E2, R2>
    >,
  ): MealyMachine<
    readonly [FirstInput, SecondInput],
    readonly [FirstOutput, SecondOutput],
    readonly [FirstState, SecondState],
    EffectFunctor.EffectFunctor<E | E2, R | R2>
  > => ({
    structure: ([firstState, secondState]: readonly [FirstState, SecondState]) => {
      const firstStep = first.structure(firstState);
      const secondStep = second.structure(secondState);
      return ([firstInput, secondInput]: readonly [FirstInput, SecondInput]) =>
        Effect.flatMap(firstStep(firstInput), (firstResult) =>
          Effect.map(secondStep(secondInput), (secondResult) => ({
            output: [firstResult.output, secondResult.output] as const,
            next: [firstResult.next, secondResult.next] as const,
          })),
        );
    },
  }),
);

/**
 * The behavior of a Mealy machine whose every step is an effect, which gives from every state upon a stream of inputs the stream of the outputs that the machine gives upon the inputs one after another, and fails where a step or the inputs fail.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export interface BehaviorEffect {
  <Input, Output, State, E, R, E2 = never, R2 = never>(
    machine: MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
    state: State,
    inputs: Stream.Stream<Input, E2, R2>,
  ): Stream.Stream<Output, E | E2, R | R2>;
  <Input, Output, State, E, R>(
    machine: MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
    state: State,
  ): <E2 = never, R2 = never>(
    inputs: Stream.Stream<Input, E2, R2>,
  ) => Stream.Stream<Output, E | E2, R | R2>;
}

/**
 * The behavior of a Mealy machine whose every step is an effect, which gives from every state upon a stream of inputs the stream of the outputs that the machine gives upon the inputs one after another, and fails where a step or the inputs fail.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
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
    Function.constant(state),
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
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export interface StepsEffect {
  <Input, Output, State, E, R, E2 = never, R2 = never>(
    machine: MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
    state: State,
    inputs: Stream.Stream<Input, E2, R2>,
  ): Stream.Stream<{ readonly output: Output; readonly next: State }, E | E2, R | R2>;
  <Input, Output, State, E, R>(
    machine: MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
    state: State,
  ): <E2 = never, R2 = never>(
    inputs: Stream.Stream<Input, E2, R2>,
  ) => Stream.Stream<{ readonly output: Output; readonly next: State }, E | E2, R | R2>;
}

/**
 * The steps of a Mealy machine whose every step is an effect, which gives from every state upon a stream of inputs the stream of the steps that the machine takes upon the inputs one after another, each an output with the next state, and fails where a step or the inputs fail.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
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
    Function.constant(state),
    Function.flow(
      (current: State, input: Input) => {
        const step = machine.structure(current);
        return Effect.map(step(input), (result) => [result, result.next] as const);
      },
      Effect.map(([output, next]) => [next, [output]] as const),
    ),
  );
}

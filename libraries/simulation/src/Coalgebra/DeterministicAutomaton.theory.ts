// Written by the translator from `Falkara.Simulation.Coalgebra.DeterministicAutomaton`, so every change by hand is lost when the translator runs.
import { Effect, Function, type HKT, Stream } from 'effect';

import type * as Coalgebra from '#src/Coalgebra.theory';
import type * as MealyMachine from '#src/Coalgebra/MealyMachine.theory';
import type * as Functor from '#src/Functor.theory';
import type * as BinaryProductFunctor from '#src/Functor/BinaryProductFunctor.theory';
import type * as EffectFunctor from '#src/Functor/EffectFunctor.theory';
import type * as ExponentFunctor from '#src/Functor/ExponentFunctor.theory';

/**
 * A deterministic automaton, which gives from every state an output and the next state upon every input in a monad.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Section 2.2.3
 */
export interface DeterministicAutomaton<
  in Input,
  out Output,
  in out State,
  out Monad extends HKT.TypeLambda = Functor.Id,
> extends Coalgebra.Coalgebra<
  Functor.Comp<
    Functor.Comp<Monad, ExponentFunctor.ExponentFunctor<Input>>,
    BinaryProductFunctor.BinaryProductFunctor<Output>
  >,
  State
> {
  /** The function that gives the next step of the system from a state. */
  readonly structure: (state: State) => {
    readonly output: Output;
    readonly next: (input: Input) => HKT.Kind<Monad, never, never, never, State>;
  };
}

/**
 * Creates a deterministic automaton from the function that gives from every state an output and the next state upon every input.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Section 2.2.3
 */
export const make = <Input, Output, State>(fields: DeterministicAutomaton<Input, Output, State>) =>
  fields;

/**
 * Creates a deterministic automaton whose every transition is an effect from the function that gives from every state an output and the effect of the next state upon every input, taking its types from the annotations of the parameters of the function and from the effects it gives.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Section 2.2.3
 */
export const makeEffect = <Input, Output, State, E, R>(
  fields: DeterministicAutomaton<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
) => fields;

/**
 * The behavior of a deterministic automaton, which gives from every state upon a stream of inputs the stream of the outputs of the state and of every state that the inputs lead to one after another.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export interface Behavior {
  <Input, Output, State, E = never, R = never>(
    automaton: DeterministicAutomaton<Input, Output, State>,
    state: State,
    inputs: Stream.Stream<Input, E, R>,
  ): Stream.Stream<Output, E, R>;
  <Input, Output, State>(
    automaton: DeterministicAutomaton<Input, Output, State>,
    state: State,
  ): <E = never, R = never>(inputs: Stream.Stream<Input, E, R>) => Stream.Stream<Output, E, R>;
}

/**
 * The behavior of a deterministic automaton, which gives from every state upon a stream of inputs the stream of the outputs of the state and of every state that the inputs lead to one after another.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export function behavior<Input, Output, State, E = never, R = never>(
  automaton: DeterministicAutomaton<Input, Output, State>,
  state: State,
  inputs: Stream.Stream<Input, E, R>,
): Stream.Stream<Output, E, R>;
export function behavior<Input, Output, State>(
  automaton: DeterministicAutomaton<Input, Output, State>,
  state: State,
): <E = never, R = never>(inputs: Stream.Stream<Input, E, R>) => Stream.Stream<Output, E, R>;
export function behavior<Input, Output, State, E, R>(
  automaton: DeterministicAutomaton<Input, Output, State>,
  state: State,
  inputs?: Stream.Stream<Input, E, R>,
):
  | Stream.Stream<Output, E, R>
  | ((inputs: Stream.Stream<Input, E, R>) => Stream.Stream<Output, E, R>) {
  if (inputs === undefined) return (piped) => behavior(automaton, state, piped);
  return Stream.map(
    Stream.scan(inputs, Function.constant(state), (current: State, input: Input) => {
      const step = automaton.structure(current);
      return step.next(input);
    }),
    (current: State) => {
      const step = automaton.structure(current);
      return step.output;
    },
  );
}

/** The automaton that maps every output of a deterministic automaton by a function, upon the state space of the automaton. */
export interface MapOutput {
  <Input, Output, MappedOutput, State, Monad extends HKT.TypeLambda>(
    automaton: DeterministicAutomaton<Input, Output, State, Monad>,
    f: (output: Output) => MappedOutput,
  ): DeterministicAutomaton<Input, MappedOutput, State, Monad>;
  <Output, MappedOutput>(
    f: (output: Output) => MappedOutput,
  ): <Input, State, Monad extends HKT.TypeLambda>(
    automaton: DeterministicAutomaton<Input, Output, State, Monad>,
  ) => DeterministicAutomaton<Input, MappedOutput, State, Monad>;
}

/** The automaton that maps every output of a deterministic automaton by a function, upon the state space of the automaton. */
export const mapOutput: MapOutput = Function.dual(
  2,
  <Input, Output, MappedOutput, State, Monad extends HKT.TypeLambda>(
    automaton: DeterministicAutomaton<Input, Output, State, Monad>,
    f: (output: Output) => MappedOutput,
  ): DeterministicAutomaton<Input, MappedOutput, State, Monad> => ({
    structure: (state: State) => {
      const step = automaton.structure(state);
      return { output: f(step.output), next: step.next };
    },
  }),
);

/** The automaton that maps every input by a function before a deterministic automaton takes it, upon the state space of the automaton. */
export interface MapInput {
  <Input, MappedInput, Output, State, Monad extends HKT.TypeLambda>(
    automaton: DeterministicAutomaton<Input, Output, State, Monad>,
    f: (input: MappedInput) => Input,
  ): DeterministicAutomaton<MappedInput, Output, State, Monad>;
  <Input, MappedInput>(
    f: (input: MappedInput) => Input,
  ): <Output, State, Monad extends HKT.TypeLambda>(
    automaton: DeterministicAutomaton<Input, Output, State, Monad>,
  ) => DeterministicAutomaton<MappedInput, Output, State, Monad>;
}

/** The automaton that maps every input by a function before a deterministic automaton takes it, upon the state space of the automaton. */
export const mapInput: MapInput = Function.dual(
  2,
  <Input, MappedInput, Output, State, Monad extends HKT.TypeLambda>(
    automaton: DeterministicAutomaton<Input, Output, State, Monad>,
    f: (input: MappedInput) => Input,
  ): DeterministicAutomaton<MappedInput, Output, State, Monad> => ({
    structure: (state: State) => {
      const step = automaton.structure(state);
      return { output: step.output, next: (input) => step.next(f(input)) };
    },
  }),
);

/** The Mealy machine that a deterministic automaton runs as, which gives upon every input the output of the state and the state that the input leads to, upon the state space of the automaton. */
export type ToMealyMachine = <Input, Output, State>(
  automaton: DeterministicAutomaton<Input, Output, State>,
) => MealyMachine.MealyMachine<Input, Output, State>;

/** The Mealy machine that a deterministic automaton runs as, which gives upon every input the output of the state and the state that the input leads to, upon the state space of the automaton. */
export const toMealyMachine: ToMealyMachine = <Input, Output, State>(
  automaton: DeterministicAutomaton<Input, Output, State>,
): MealyMachine.MealyMachine<Input, Output, State> => ({
  structure: (state: State) => {
    const step = automaton.structure(state);
    return (input: Input) => {
      const next = step.next(input);
      return { output: step.output, next: next };
    };
  },
});

/** The Mealy machine that a deterministic automaton whose every transition is an effect runs as, which gives upon every input the output of the state and the state that the input leads to, upon the state space of the automaton. */
export type ToMealyMachineEffect = <Input, Output, State, E, R>(
  automaton: DeterministicAutomaton<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
) => MealyMachine.MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>;

/** The Mealy machine that a deterministic automaton whose every transition is an effect runs as, which gives upon every input the output of the state and the state that the input leads to, upon the state space of the automaton. */
export const toMealyMachineEffect: ToMealyMachineEffect = <Input, Output, State, E, R>(
  automaton: DeterministicAutomaton<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
): MealyMachine.MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>> => ({
  structure: (state: State) => {
    const step = automaton.structure(state);
    return (input: Input) =>
      Effect.map(step.next(input), (next) => ({ output: step.output, next: next }));
  },
});

/**
 * The behavior of a deterministic automaton whose every transition is an effect, which gives from every state upon a stream of inputs the stream of the outputs of the state and of every state that the inputs lead to one after another, and fails where a transition or the inputs fail.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export interface BehaviorEffect {
  <Input, Output, State, E, R, E2 = never, R2 = never>(
    automaton: DeterministicAutomaton<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
    state: State,
    inputs: Stream.Stream<Input, E2, R2>,
  ): Stream.Stream<Output, E | E2, R | R2>;
  <Input, Output, State, E, R>(
    automaton: DeterministicAutomaton<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
    state: State,
  ): <E2 = never, R2 = never>(
    inputs: Stream.Stream<Input, E2, R2>,
  ) => Stream.Stream<Output, E | E2, R | R2>;
}

/**
 * The behavior of a deterministic automaton whose every transition is an effect, which gives from every state upon a stream of inputs the stream of the outputs of the state and of every state that the inputs lead to one after another, and fails where a transition or the inputs fail.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export function behaviorEffect<Input, Output, State, E, R, E2 = never, R2 = never>(
  automaton: DeterministicAutomaton<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
  inputs: Stream.Stream<Input, E2, R2>,
): Stream.Stream<Output, E | E2, R | R2>;
export function behaviorEffect<Input, Output, State, E, R>(
  automaton: DeterministicAutomaton<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
): <E2 = never, R2 = never>(
  inputs: Stream.Stream<Input, E2, R2>,
) => Stream.Stream<Output, E | E2, R | R2>;
export function behaviorEffect<Input, Output, State, E, R, E2, R2>(
  automaton: DeterministicAutomaton<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
  inputs?: Stream.Stream<Input, E2, R2>,
):
  | Stream.Stream<Output, E | E2, R | R2>
  | ((inputs: Stream.Stream<Input, E2, R2>) => Stream.Stream<Output, E | E2, R | R2>) {
  if (inputs === undefined) return (piped) => behaviorEffect(automaton, state, piped);
  return Stream.map(
    Stream.scanEffect(inputs, Function.constant(state), (current: State, input: Input) => {
      const step = automaton.structure(current);
      return step.next(input);
    }),
    (current: State) => {
      const step = automaton.structure(current);
      return step.output;
    },
  );
}

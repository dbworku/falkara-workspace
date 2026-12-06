// Written by the translator from `Falkara.Simulation.Coalgebra.DeterministicAutomaton`, so every change by hand is lost when the translator runs.
import { Effect, type HKT, Stream } from 'effect';

import * as Coalgebra from '#src/Coalgebra';
import * as MealyMachine from '#src/Coalgebra/MealyMachine';
import type * as Functor from '#src/Functor';
import type * as BinaryProductFunctor from '#src/Functor/BinaryProductFunctor';
import type * as EffectFunctor from '#src/Functor/EffectFunctor';
import type * as ExponentFunctor from '#src/Functor/ExponentFunctor';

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
export const make = <Input, Output, State>(fields: {
  /** The function that gives the next step of the system from a state. */
  readonly structure: (state: State) => {
    readonly output: Output;
    readonly next: (input: Input) => HKT.Kind<Functor.Id, never, never, never, State>;
  };
}): DeterministicAutomaton<Input, Output, State> => of(fields);

/**
 * Creates a system from its fields, as every other constructor and every combinator of the system does.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Section 2.2.3
 */
export const of = <Input, Output, State, Monad extends HKT.TypeLambda = Functor.Id>(fields: {
  /** The function that gives the next step of the system from a state. */
  readonly structure: (state: State) => {
    readonly output: Output;
    readonly next: (input: Input) => HKT.Kind<Monad, never, never, never, State>;
  };
}): DeterministicAutomaton<Input, Output, State, Monad> => ({
  structure: fields.structure,
  pipe: Coalgebra.pipeMethod,
  [Coalgebra.TypeId]: Coalgebra.TypeId,
});

/**
 * Creates a deterministic automaton whose every transition is an effect from the function that gives from every state an output and the effect of the next state upon every input, taking its types from the annotations of the parameters of the function and from the effects it gives.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Section 2.2.3
 */
export const makeEffect = <Input, Output, State, E, R>(fields: {
  /** The function that gives the next step of the system from a state. */
  readonly structure: (state: State) => {
    readonly output: Output;
    readonly next: (
      input: Input,
    ) => HKT.Kind<EffectFunctor.EffectFunctor<E, R>, never, never, never, State>;
  };
}): DeterministicAutomaton<Input, Output, State, EffectFunctor.EffectFunctor<E, R>> => of(fields);

/**
 * The behavior of a deterministic automaton, which gives from every state upon a stream of inputs the stream of the outputs of the state and of every state that the inputs lead to one after another.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1 on streams rather than lists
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
    Stream.scan(
      inputs,
      () => state,
      (current: State, input: Input) => {
        const step = automaton.structure(current);
        return step.next(input);
      },
    ),
    (current: State) => {
      const step = automaton.structure(current);
      return step.output;
    },
  );
}

/**
 * The automaton that maps every output of a deterministic automaton by a function, upon the state space of the automaton.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans
 */
export function mapOutput<Input, Output, MappedOutput, State, Monad extends HKT.TypeLambda>(
  automaton: DeterministicAutomaton<Input, Output, State, Monad>,
  f: (output: Output) => MappedOutput,
): DeterministicAutomaton<Input, MappedOutput, State, Monad>;
export function mapOutput<Output, MappedOutput>(
  f: (output: Output) => MappedOutput,
): <Input, State, Monad extends HKT.TypeLambda>(
  automaton: DeterministicAutomaton<Input, Output, State, Monad>,
) => DeterministicAutomaton<Input, MappedOutput, State, Monad>;
export function mapOutput<Input, Output, MappedOutput, State, Monad extends HKT.TypeLambda>(
  ...args:
    | readonly [
        DeterministicAutomaton<Input, Output, State, Monad>,
        (output: Output) => MappedOutput,
      ]
    | readonly [(output: Output) => MappedOutput]
):
  | DeterministicAutomaton<Input, MappedOutput, State, Monad>
  | ((
      automaton: DeterministicAutomaton<Input, Output, State, Monad>,
    ) => DeterministicAutomaton<Input, MappedOutput, State, Monad>) {
  if (args.length === 1) {
    const f = args[0];
    return (piped) => mapOutput(piped, f);
  } else {
    const automaton = args[0];
    const f = args[1];
    return of({
      structure: (state: State) => {
        const step = automaton.structure(state);
        return { output: f(step.output), next: step.next };
      },
    });
  }
}

/**
 * The automaton that maps every input by a function before a deterministic automaton takes it, upon the state space of the automaton.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans
 */
export function mapInput<Input, MappedInput, Output, State, Monad extends HKT.TypeLambda>(
  automaton: DeterministicAutomaton<Input, Output, State, Monad>,
  f: (input: MappedInput) => Input,
): DeterministicAutomaton<MappedInput, Output, State, Monad>;
export function mapInput<Input, MappedInput>(
  f: (input: MappedInput) => Input,
): <Output, State, Monad extends HKT.TypeLambda>(
  automaton: DeterministicAutomaton<Input, Output, State, Monad>,
) => DeterministicAutomaton<MappedInput, Output, State, Monad>;
export function mapInput<Input, MappedInput, Output, State, Monad extends HKT.TypeLambda>(
  ...args:
    | readonly [DeterministicAutomaton<Input, Output, State, Monad>, (input: MappedInput) => Input]
    | readonly [(input: MappedInput) => Input]
):
  | DeterministicAutomaton<MappedInput, Output, State, Monad>
  | ((
      automaton: DeterministicAutomaton<Input, Output, State, Monad>,
    ) => DeterministicAutomaton<MappedInput, Output, State, Monad>) {
  if (args.length === 1) {
    const f = args[0];
    return (piped) => mapInput(piped, f);
  } else {
    const automaton = args[0];
    const f = args[1];
    return of({
      structure: (state: State) => {
        const step = automaton.structure(state);
        return { output: step.output, next: (input) => step.next(f(input)) };
      },
    });
  }
}

/**
 * The Mealy machine that a deterministic automaton runs as, which gives upon every input the output of the state and the state that the input leads to, upon the state space of the automaton.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans
 */
export const toMealyMachine = <Input, Output, State>(
  automaton: DeterministicAutomaton<Input, Output, State>,
): MealyMachine.MealyMachine<Input, Output, State> =>
  MealyMachine.of({
    structure: (state: State) => {
      const step = automaton.structure(state);
      return (input: Input) => {
        const next = step.next(input);
        return { output: step.output, next: next };
      };
    },
  });

/**
 * The Mealy machine that a deterministic automaton whose every transition is an effect runs as, which gives upon every input the output of the state and the state that the input leads to, upon the state space of the automaton.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans
 */
export const toMealyMachineEffect = <Input, Output, State, E, R>(
  automaton: DeterministicAutomaton<Input, Output, State, EffectFunctor.EffectFunctor<E, R>>,
): MealyMachine.MealyMachine<Input, Output, State, EffectFunctor.EffectFunctor<E, R>> =>
  MealyMachine.of({
    structure: (state: State) => {
      const step = automaton.structure(state);
      return (input: Input) =>
        Effect.map(step.next(input), (next) => ({ output: step.output, next: next }));
    },
  });

/**
 * The behavior of a deterministic automaton whose every transition is an effect, which gives from every state upon a stream of inputs the stream of the outputs of the state and of every state that the inputs lead to one after another, and fails where a transition or the inputs fail.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 generalizes Definition 2.3.1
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
    Stream.scanEffect(
      inputs,
      () => state,
      (current: State, input: Input) => {
        const step = automaton.structure(current);
        return step.next(input);
      },
    ),
    (current) => {
      const step = automaton.structure(current);
      return step.output;
    },
  );
}

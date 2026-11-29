// Written by the translator from `Falkara.Simulation.Coalgebra.StreamCoalgebra`, so every change by hand is lost when the translator runs.
import { Effect, Function, type HKT, Stream } from 'effect';

import type * as Coalgebra from '#src/Coalgebra.theory';
import type * as MealyMachine from '#src/Coalgebra/MealyMachine.theory';
import type * as Functor from '#src/Functor.theory';
import type * as BinaryProductFunctor from '#src/Functor/BinaryProductFunctor.theory';
import type * as EffectFunctor from '#src/Functor/EffectFunctor.theory';

/**
 * A stream coalgebra, which gives from every state an output and the next state in a monad.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Corollary 2.3.6.1
 */
export interface StreamCoalgebra<
  in out Output,
  in out State,
  out Monad extends HKT.TypeLambda = Functor.Id,
> extends Coalgebra.Coalgebra<
  Functor.Comp<BinaryProductFunctor.BinaryProductFunctor<Output>, Monad>,
  State
> {
  /** The function that gives the next step of the system from a state. */
  readonly structure: (
    state: State,
  ) => HKT.Kind<Monad, never, never, never, { readonly output: Output; readonly next: State }>;
}

/**
 * Creates a stream coalgebra from the function that gives from every state an output and the next state.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Corollary 2.3.6.1
 */
export const make = <Output, State>(fields: StreamCoalgebra<Output, State>) => fields;

/**
 * Creates a stream coalgebra whose every step is an effect from the function that gives from every state the effect of an output and the next state, taking its types from the annotations of the parameters of the function and from the effects it gives.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Corollary 2.3.6.1
 */
export const makeEffect = <Output, State, E, R>(
  fields: StreamCoalgebra<Output, State, EffectFunctor.EffectFunctor<E, R>>,
) => fields;

/**
 * The behavior of a stream coalgebra, which gives from every state the stream of the outputs that the coalgebra gives from the state on.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export type Behavior = <Output, State>(
  coalgebra: StreamCoalgebra<Output, State>,
  state: State,
) => Stream.Stream<Output>;

/**
 * The behavior of a stream coalgebra, which gives from every state the stream of the outputs that the coalgebra gives from the state on.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export const behavior: Behavior = <Output, State>(
  coalgebra: StreamCoalgebra<Output, State>,
  state: State,
): Stream.Stream<Output> =>
  Stream.unfold(
    state,
    Function.flow((current) => {
      const step = coalgebra.structure(current);
      return [step.output, step.next] as const;
    }, Effect.succeed),
  );

/**
 * The steps of a stream coalgebra, which gives from every state the stream of the steps that the coalgebra takes from the state on, each an output with the next state, the behavior of the coalgebra whose output is the whole step.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export type Steps = <Output, State>(
  coalgebra: StreamCoalgebra<Output, State>,
  state: State,
) => Stream.Stream<{ readonly output: Output; readonly next: State }>;

/**
 * The steps of a stream coalgebra, which gives from every state the stream of the steps that the coalgebra takes from the state on, each an output with the next state, the behavior of the coalgebra whose output is the whole step.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export const steps: Steps = <Output, State>(
  coalgebra: StreamCoalgebra<Output, State>,
  state: State,
): Stream.Stream<{ readonly output: Output; readonly next: State }> =>
  Stream.unfold(
    state,
    Function.flow((current: State) => {
      const step = coalgebra.structure(current);
      return [step, step.next] as const;
    }, Effect.succeed),
  );

/** The coalgebra that maps every output of a stream coalgebra by a function, upon the state space of the coalgebra. */
export interface MapOutput {
  <Output, MappedOutput, State>(
    coalgebra: StreamCoalgebra<Output, State>,
    f: (output: Output) => MappedOutput,
  ): StreamCoalgebra<MappedOutput, State>;
  <Output, MappedOutput>(
    f: (output: Output) => MappedOutput,
  ): <State>(coalgebra: StreamCoalgebra<Output, State>) => StreamCoalgebra<MappedOutput, State>;
}

/** The coalgebra that maps every output of a stream coalgebra by a function, upon the state space of the coalgebra. */
export const mapOutput: MapOutput = Function.dual(
  2,
  <Output, MappedOutput, State>(
    coalgebra: StreamCoalgebra<Output, State>,
    f: (output: Output) => MappedOutput,
  ): StreamCoalgebra<MappedOutput, State> => ({
    structure: (state: State) => {
      const step = coalgebra.structure(state);
      return { output: f(step.output), next: step.next };
    },
  }),
);

/** The coalgebra that maps every output of a stream coalgebra whose every step is an effect by a function, upon the state space of the coalgebra. */
export interface MapOutputEffect {
  <Output, MappedOutput, State, E, R>(
    coalgebra: StreamCoalgebra<Output, State, EffectFunctor.EffectFunctor<E, R>>,
    f: (output: Output) => MappedOutput,
  ): StreamCoalgebra<MappedOutput, State, EffectFunctor.EffectFunctor<E, R>>;
  <Output, MappedOutput>(
    f: (output: Output) => MappedOutput,
  ): <State, E, R>(
    coalgebra: StreamCoalgebra<Output, State, EffectFunctor.EffectFunctor<E, R>>,
  ) => StreamCoalgebra<MappedOutput, State, EffectFunctor.EffectFunctor<E, R>>;
}

/** The coalgebra that maps every output of a stream coalgebra whose every step is an effect by a function, upon the state space of the coalgebra. */
export const mapOutputEffect: MapOutputEffect = Function.dual(
  2,
  <Output, MappedOutput, State, E, R>(
    coalgebra: StreamCoalgebra<Output, State, EffectFunctor.EffectFunctor<E, R>>,
    f: (output: Output) => MappedOutput,
  ): StreamCoalgebra<MappedOutput, State, EffectFunctor.EffectFunctor<E, R>> => ({
    structure: (state: State) =>
      Effect.map(coalgebra.structure(state), (step) => ({
        output: f(step.output),
        next: step.next,
      })),
  }),
);

/** The Mealy machine that a stream coalgebra runs as, which takes inputs that carry nothing and gives upon every one of them the step of the coalgebra, upon the state space of the coalgebra. */
export type ToMealyMachine = <Output, State, Monad extends HKT.TypeLambda>(
  coalgebra: StreamCoalgebra<Output, State, Monad>,
) => MealyMachine.MealyMachine<void, Output, State, Monad>;

/** The Mealy machine that a stream coalgebra runs as, which takes inputs that carry nothing and gives upon every one of them the step of the coalgebra, upon the state space of the coalgebra. */
export const toMealyMachine: ToMealyMachine = <Output, State, Monad extends HKT.TypeLambda>(
  coalgebra: StreamCoalgebra<Output, State, Monad>,
): MealyMachine.MealyMachine<void, Output, State, Monad> => ({
  structure: (state: State) => () => coalgebra.structure(state),
});

/**
 * The behavior of a stream coalgebra whose every step is an effect, which gives from every state the stream of the outputs that the coalgebra gives from the state on, and fails where a step fails.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export type BehaviorEffect = <Output, State, E, R>(
  coalgebra: StreamCoalgebra<Output, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
) => Stream.Stream<Output, E, R>;

/**
 * The behavior of a stream coalgebra whose every step is an effect, which gives from every state the stream of the outputs that the coalgebra gives from the state on, and fails where a step fails.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export const behaviorEffect: BehaviorEffect = <Output, State, E, R>(
  coalgebra: StreamCoalgebra<Output, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
): Stream.Stream<Output, E, R> =>
  Stream.unfold(state, (current: State) =>
    Effect.map(coalgebra.structure(current), (step) => [step.output, step.next] as const),
  );

/**
 * The steps of a stream coalgebra whose every step is an effect, which gives from every state the stream of the steps that the coalgebra takes from the state on, each an output with the next state, and fails where a step fails.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export type StepsEffect = <Output, State, E, R>(
  coalgebra: StreamCoalgebra<Output, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
) => Stream.Stream<{ readonly output: Output; readonly next: State }, E, R>;

/**
 * The steps of a stream coalgebra whose every step is an effect, which gives from every state the stream of the steps that the coalgebra takes from the state on, each an output with the next state, and fails where a step fails.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export const stepsEffect: StepsEffect = <Output, State, E, R>(
  coalgebra: StreamCoalgebra<Output, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
): Stream.Stream<{ readonly output: Output; readonly next: State }, E, R> =>
  Stream.unfold(state, (current: State) =>
    Effect.map(coalgebra.structure(current), (step) => [step, step.next] as const),
  );

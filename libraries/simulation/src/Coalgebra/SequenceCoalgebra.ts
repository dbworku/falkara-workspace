// Written by the translator from `Falkara.Simulation.Coalgebra.SequenceCoalgebra`, so every change by hand is lost when the translator runs.
import { Effect, Function, type HKT, Option, Stream } from 'effect';

import * as Coalgebra from '#src/Coalgebra';
import type * as Functor from '#src/Functor';
import type * as BinaryProductFunctor from '#src/Functor/BinaryProductFunctor';
import type * as EffectFunctor from '#src/Functor/EffectFunctor';

/**
 * A sequence coalgebra, which gives from every state either nothing or an output and the next state in a monad.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Section 2.2.1
 */
export interface SequenceCoalgebra<
  in out Output,
  in out State,
  out Monad extends HKT.TypeLambda = Functor.Id,
> extends Coalgebra.Coalgebra<
  Functor.Comp<
    Functor.Comp<BinaryProductFunctor.BinaryProductFunctor<Output>, Option.OptionTypeLambda>,
    Monad
  >,
  State
> {
  /** The function that gives the next step of the system from a state. */
  readonly structure: (
    state: State,
  ) => HKT.Kind<
    Monad,
    never,
    never,
    never,
    Option.Option<{ readonly output: Output; readonly next: State }>
  >;
}

/**
 * Creates a sequence coalgebra from the function that gives from every state either nothing or an output and the next state.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Section 2.2.1
 */
export const make = <Output, State>(fields: {
  /** The function that gives the next step of the system from a state. */
  readonly structure: (
    state: State,
  ) => HKT.Kind<
    Functor.Id,
    never,
    never,
    never,
    Option.Option<{ readonly output: Output; readonly next: State }>
  >;
}): SequenceCoalgebra<Output, State> => of(fields);

/**
 * Creates a system from its fields, as every other constructor and every combinator of the system does.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Section 2.2.1
 */
export const of = <Output, State, Monad extends HKT.TypeLambda = Functor.Id>(fields: {
  /** The function that gives the next step of the system from a state. */
  readonly structure: (
    state: State,
  ) => HKT.Kind<
    Monad,
    never,
    never,
    never,
    Option.Option<{ readonly output: Output; readonly next: State }>
  >;
}): SequenceCoalgebra<Output, State, Monad> => ({
  structure: fields.structure,
  pipe: Coalgebra.pipeMethod,
  [Coalgebra.TypeId]: Coalgebra.TypeId,
});

/**
 * Creates a sequence coalgebra whose every step is an effect from the function that gives from every state the effect of either nothing or an output and the next state, taking its types from the annotations of the parameters of the function and from the effects it gives.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Section 2.2.1
 */
export const makeEffect = <Output, State, E, R>(fields: {
  /** The function that gives the next step of the system from a state. */
  readonly structure: (
    state: State,
  ) => HKT.Kind<
    EffectFunctor.EffectFunctor<E, R>,
    never,
    never,
    never,
    Option.Option<{ readonly output: Output; readonly next: State }>
  >;
}): SequenceCoalgebra<Output, State, EffectFunctor.EffectFunctor<E, R>> => of(fields);

/**
 * The behavior of a sequence coalgebra, which gives from every state the sequence of the outputs that the coalgebra gives from the state on until it gives nothing.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export const behavior = <Output, State>(
  coalgebra: SequenceCoalgebra<Output, State>,
  state: State,
): Stream.Stream<Output> =>
  Stream.unfold(
    state,
    Function.flow(
      (state_1) =>
        Option.map(coalgebra.structure(state_1), (step) => [step.output, step.next] as const),
      Option.getOrUndefined,
      Effect.succeed,
    ),
  );

/**
 * The steps of a sequence coalgebra, which gives from every state the sequence of the steps that the coalgebra takes from the state on until it gives nothing, each an output with the next state, the behavior of the coalgebra whose output is the whole step.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 generalizes Definition 2.3.1
 */
export const steps = <Output, State>(
  coalgebra: SequenceCoalgebra<Output, State>,
  state: State,
): Stream.Stream<{ readonly output: Output; readonly next: State }> =>
  Stream.unfold(
    state,
    Function.flow(
      (current: State) => {
        const step = coalgebra.structure(current);
        return Option.map(step, (step) => [step, step.next] as const);
      },
      Option.getOrUndefined,
      Effect.succeed,
    ),
  );

/**
 * The coalgebra that maps every output of a sequence coalgebra by a function, upon the state space of the coalgebra.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans
 */
export function mapOutput<Output, MappedOutput, State>(
  coalgebra: SequenceCoalgebra<Output, State>,
  f: (output: Output) => MappedOutput,
): SequenceCoalgebra<MappedOutput, State>;
export function mapOutput<Output, MappedOutput>(
  f: (output: Output) => MappedOutput,
): <State>(coalgebra: SequenceCoalgebra<Output, State>) => SequenceCoalgebra<MappedOutput, State>;
export function mapOutput<Output, MappedOutput, State>(
  ...args:
    | readonly [SequenceCoalgebra<Output, State>, (output: Output) => MappedOutput]
    | readonly [(output: Output) => MappedOutput]
):
  | SequenceCoalgebra<MappedOutput, State>
  | ((coalgebra: SequenceCoalgebra<Output, State>) => SequenceCoalgebra<MappedOutput, State>) {
  if (args.length === 1) {
    const f = args[0];
    return (piped) => mapOutput(piped, f);
  } else {
    const coalgebra = args[0];
    const f = args[1];
    return of({
      structure: (state: State) => {
        const step = coalgebra.structure(state);
        return Option.map(step, (step) => ({ output: f(step.output), next: step.next }));
      },
    });
  }
}

/**
 * The coalgebra that maps every output of a sequence coalgebra whose every step is an effect by a function, upon the state space of the coalgebra.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans
 */
export function mapOutputEffect<Output, MappedOutput, State, E, R>(
  coalgebra: SequenceCoalgebra<Output, State, EffectFunctor.EffectFunctor<E, R>>,
  f: (output: Output) => MappedOutput,
): SequenceCoalgebra<MappedOutput, State, EffectFunctor.EffectFunctor<E, R>>;
export function mapOutputEffect<Output, MappedOutput>(
  f: (output: Output) => MappedOutput,
): <State, E, R>(
  coalgebra: SequenceCoalgebra<Output, State, EffectFunctor.EffectFunctor<E, R>>,
) => SequenceCoalgebra<MappedOutput, State, EffectFunctor.EffectFunctor<E, R>>;
export function mapOutputEffect<Output, MappedOutput, State, E, R>(
  ...args:
    | readonly [
        SequenceCoalgebra<Output, State, EffectFunctor.EffectFunctor<E, R>>,
        (output: Output) => MappedOutput,
      ]
    | readonly [(output: Output) => MappedOutput]
):
  | SequenceCoalgebra<MappedOutput, State, EffectFunctor.EffectFunctor<E, R>>
  | ((
      coalgebra: SequenceCoalgebra<Output, State, EffectFunctor.EffectFunctor<E, R>>,
    ) => SequenceCoalgebra<MappedOutput, State, EffectFunctor.EffectFunctor<E, R>>) {
  if (args.length === 1) {
    const f = args[0];
    return (piped) => mapOutputEffect(piped, f);
  } else {
    const coalgebra = args[0];
    const f = args[1];
    return of({
      structure: (state: State) =>
        Effect.map(coalgebra.structure(state), (step) =>
          Option.map(step, (step) => ({ output: f(step.output), next: step.next })),
        ),
    });
  }
}

/**
 * The behavior of a sequence coalgebra whose every step is an effect, which gives from every state the sequence of the outputs that the coalgebra gives from the state on until it gives nothing, and fails where a step fails.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 generalizes Definition 2.3.1
 */
export const behaviorEffect = <Output, State, E, R>(
  coalgebra: SequenceCoalgebra<Output, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
): Stream.Stream<Output, E, R> =>
  Stream.unfold(
    state,
    Function.flow(
      (current: State) =>
        Effect.map(coalgebra.structure(current), (step) =>
          Option.map(step, (step) => [step.output, step.next] as const),
        ),
      Effect.map(Option.getOrUndefined),
    ),
  );

/**
 * The steps of a sequence coalgebra whose every step is an effect, which gives from every state the sequence of the steps that the coalgebra takes from the state on until it gives nothing, each an output with the next state, and fails where a step fails.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 generalizes Definition 2.3.1
 */
export const stepsEffect = <Output, State, E, R>(
  coalgebra: SequenceCoalgebra<Output, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
): Stream.Stream<{ readonly output: Output; readonly next: State }, E, R> =>
  Stream.unfold(
    state,
    Function.flow(
      (current: State) =>
        Effect.map(coalgebra.structure(current), (step) =>
          Option.map(step, (step) => [step, step.next] as const),
        ),
      Effect.map(Option.getOrUndefined),
    ),
  );

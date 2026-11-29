// Written by the translator from `Falkara.Simulation.Coalgebra.ResumptionCoalgebra`, so every change by hand is lost when the translator runs.
import { Array, Channel, Effect, Exit, Function, type HKT, Option, Result, Stream } from 'effect';

import type * as Coalgebra from '#src/Coalgebra.theory';
import * as SequenceCoalgebra from '#src/Coalgebra/SequenceCoalgebra.theory';
import type * as Functor from '#src/Functor.theory';
import type * as BinaryCoproductFunctor from '#src/Functor/BinaryCoproductFunctor.theory';
import type * as BinaryProductFunctor from '#src/Functor/BinaryProductFunctor.theory';
import type * as EffectFunctor from '#src/Functor/EffectFunctor.theory';

/**
 * A resumption coalgebra, which gives from every state either a result or an output and the next state in a monad.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Section 2.2.1
 */
export interface ResumptionCoalgebra<
  in out Output,
  in out Done,
  in out State,
  out Monad extends HKT.TypeLambda = Functor.Id,
> extends Coalgebra.Coalgebra<
  Functor.Comp<
    Functor.Comp<
      BinaryProductFunctor.BinaryProductFunctor<Output>,
      BinaryCoproductFunctor.BinaryCoproductFunctor<Done>
    >,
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
    Result.Result<{ readonly output: Output; readonly next: State }, Done>
  >;
}

/**
 * Creates a resumption coalgebra from the function that gives from every state either a result or an output and the next state.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Section 2.2.1
 */
export const make = <Output, Done, State>(fields: ResumptionCoalgebra<Output, Done, State>) =>
  fields;

/**
 * Creates a resumption coalgebra whose every step is an effect from the function that gives from every state the effect of either a result or an output and the next state, taking its types from the annotations of the parameters of the function and from the effects it gives.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Section 2.2.1
 */
export const makeEffect = <Output, Done, State, E, R>(
  fields: ResumptionCoalgebra<Output, Done, State, EffectFunctor.EffectFunctor<E, R>>,
) => fields;

/** The sequence coalgebra that a resumption coalgebra runs as without its result, which gives nothing where the resumption coalgebra gives a result, upon the state space of the coalgebra. */
export type ToSequenceCoalgebra = <Output, Done, State>(
  coalgebra: ResumptionCoalgebra<Output, Done, State>,
) => SequenceCoalgebra.SequenceCoalgebra<Output, State>;

/** The sequence coalgebra that a resumption coalgebra runs as without its result, which gives nothing where the resumption coalgebra gives a result, upon the state space of the coalgebra. */
export const toSequenceCoalgebra: ToSequenceCoalgebra = <Output, Done, State>(
  coalgebra: ResumptionCoalgebra<Output, Done, State>,
): SequenceCoalgebra.SequenceCoalgebra<Output, State> => ({
  structure: (state: State) => {
    const step = coalgebra.structure(state);
    return Result.getSuccess(step);
  },
});

/** The sequence coalgebra that a resumption coalgebra whose every step is an effect runs as without its result, which gives nothing where the resumption coalgebra gives a result, upon the state space of the coalgebra. */
export type ToSequenceCoalgebraEffect = <Output, Done, State, E, R>(
  coalgebra: ResumptionCoalgebra<Output, Done, State, EffectFunctor.EffectFunctor<E, R>>,
) => SequenceCoalgebra.SequenceCoalgebra<Output, State, EffectFunctor.EffectFunctor<E, R>>;

/** The sequence coalgebra that a resumption coalgebra whose every step is an effect runs as without its result, which gives nothing where the resumption coalgebra gives a result, upon the state space of the coalgebra. */
export const toSequenceCoalgebraEffect: ToSequenceCoalgebraEffect = <Output, Done, State, E, R>(
  coalgebra: ResumptionCoalgebra<Output, Done, State, EffectFunctor.EffectFunctor<E, R>>,
): SequenceCoalgebra.SequenceCoalgebra<Output, State, EffectFunctor.EffectFunctor<E, R>> => ({
  structure: (state: State) =>
    Effect.map(coalgebra.structure(state), (step) => Result.getSuccess(step)),
});

/**
 * The behavior of a resumption coalgebra, which gives from every state the sequence of the outputs that the coalgebra gives from the state on until it gives a result.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export type Behavior = <Output, Done, State>(
  coalgebra: ResumptionCoalgebra<Output, Done, State>,
  state: State,
) => Stream.Stream<Output>;

/**
 * The behavior of a resumption coalgebra, which gives from every state the sequence of the outputs that the coalgebra gives from the state on until it gives a result.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export const behavior: Behavior = <Output, Done, State>(
  coalgebra: ResumptionCoalgebra<Output, Done, State>,
  state: State,
): Stream.Stream<Output> => SequenceCoalgebra.behavior(toSequenceCoalgebra(coalgebra), state);

/**
 * The steps of a resumption coalgebra, which gives from every state the sequence of the steps that the coalgebra takes from the state on until it gives a result, each an output with the next state.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export type Steps = <Output, Done, State>(
  coalgebra: ResumptionCoalgebra<Output, Done, State>,
  state: State,
) => Stream.Stream<{ readonly output: Output; readonly next: State }>;

/**
 * The steps of a resumption coalgebra, which gives from every state the sequence of the steps that the coalgebra takes from the state on until it gives a result, each an output with the next state.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export const steps: Steps = <Output, Done, State>(
  coalgebra: ResumptionCoalgebra<Output, Done, State>,
  state: State,
): Stream.Stream<{ readonly output: Output; readonly next: State }> =>
  SequenceCoalgebra.steps(toSequenceCoalgebra(coalgebra), state);

/**
 * The behavior of a resumption coalgebra whose every step is an effect, which gives from every state the sequence of the outputs that the coalgebra gives from the state on until it gives a result, and fails where a step fails.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export type BehaviorEffect = <Output, Done, State, E, R>(
  coalgebra: ResumptionCoalgebra<Output, Done, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
) => Stream.Stream<Output, E, R>;

/**
 * The behavior of a resumption coalgebra whose every step is an effect, which gives from every state the sequence of the outputs that the coalgebra gives from the state on until it gives a result, and fails where a step fails.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export const behaviorEffect: BehaviorEffect = <Output, Done, State, E, R>(
  coalgebra: ResumptionCoalgebra<Output, Done, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
): Stream.Stream<Output, E, R> =>
  SequenceCoalgebra.behaviorEffect(toSequenceCoalgebraEffect(coalgebra), state);

/**
 * The steps of a resumption coalgebra whose every step is an effect, which gives from every state the sequence of the steps that the coalgebra takes from the state on until it gives a result, each an output with the next state, and fails where a step fails.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export type StepsEffect = <Output, Done, State, E, R>(
  coalgebra: ResumptionCoalgebra<Output, Done, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
) => Stream.Stream<{ readonly output: Output; readonly next: State }, E, R>;

/**
 * The steps of a resumption coalgebra whose every step is an effect, which gives from every state the sequence of the steps that the coalgebra takes from the state on until it gives a result, each an output with the next state, and fails where a step fails.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export const stepsEffect: StepsEffect = <Output, Done, State, E, R>(
  coalgebra: ResumptionCoalgebra<Output, Done, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
): Stream.Stream<{ readonly output: Output; readonly next: State }, E, R> =>
  SequenceCoalgebra.stepsEffect(toSequenceCoalgebraEffect(coalgebra), state);

/**
 * The channel of a resumption coalgebra, which emits from every state the outputs that the coalgebra gives from the state on and ends with the result that the coalgebra gives at last.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export type Channel = <Output, Done, State>(
  coalgebra: ResumptionCoalgebra<Output, Done, State>,
  state: State,
) => Channel.Channel<Array.NonEmptyReadonlyArray<Output>, never, Done>;

/**
 * The channel of a resumption coalgebra, which emits from every state the outputs that the coalgebra gives from the state on and ends with the result that the coalgebra gives at last.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export const channel: Channel = <Output, Done, State>(
  coalgebra: ResumptionCoalgebra<Output, Done, State>,
  state: State,
): Channel.Channel<Array.NonEmptyReadonlyArray<Output>, never, Done> =>
  Channel.flattenTake(
    Channel.flattenArray(
      Stream.toChannel(
        Stream.paginate(
          state,
          Function.flow(
            (current: State) =>
              Result.map(coalgebra.structure(current), (step) => [step.output, step.next] as const),
            (step) =>
              [
                [
                  Result.match(step, {
                    onFailure: Exit.succeed,
                    onSuccess: (pair) => Array.of(pair[0]),
                  }),
                ],
                Option.map(Result.getSuccess(step), (pair) => pair[1]),
              ] as const,
            Effect.succeed,
          ),
        ),
      ),
    ),
  );

/**
 * The channel of a resumption coalgebra whose every step is an effect, which emits from every state the outputs that the coalgebra gives from the state on, ends with the result that the coalgebra gives at last, and fails where a step fails.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export type ChannelEffect = <Output, Done, State, E, R>(
  coalgebra: ResumptionCoalgebra<Output, Done, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
) => Channel.Channel<Array.NonEmptyReadonlyArray<Output>, E, Done, unknown, unknown, unknown, R>;

/**
 * The channel of a resumption coalgebra whose every step is an effect, which emits from every state the outputs that the coalgebra gives from the state on, ends with the result that the coalgebra gives at last, and fails where a step fails.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export const channelEffect: ChannelEffect = <Output, Done, State, E, R>(
  coalgebra: ResumptionCoalgebra<Output, Done, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
): Channel.Channel<Array.NonEmptyReadonlyArray<Output>, E, Done, unknown, unknown, unknown, R> =>
  Channel.flattenTake(
    Channel.flattenArray(
      Stream.toChannel(
        Stream.paginate(
          state,
          Function.flow(
            (current: State) =>
              Effect.map(coalgebra.structure(current), (step) =>
                Result.map(step, (step) => [step.output, step.next] as const),
              ),
            Effect.map(
              (step) =>
                [
                  [
                    Result.match(step, {
                      onFailure: Exit.succeed,
                      onSuccess: (pair) => Array.of(pair[0]),
                    }),
                  ],
                  Option.map(Result.getSuccess(step), (pair) => pair[1]),
                ] as const,
            ),
          ),
        ),
      ),
    ),
  );

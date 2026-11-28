// Written by the translator from `Falkara.Simulation.Coalgebra.SequenceCoalgebra`, so every change by hand is lost when the translator runs.
import { Effect, Function, type HKT, Option, Stream } from 'effect';

import type * as Coalgebra from '#src/Coalgebra.theory';
import type * as Functor from '#src/Functor.theory';
import type * as BinaryProductFunctor from '#src/Functor/BinaryProductFunctor.theory';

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
export const make = <Output, State>(fields: SequenceCoalgebra<Output, State>) => fields;

/**
 * The behavior of a sequence coalgebra, which gives from every state the sequence of the outputs that the coalgebra gives from the state on until it gives nothing.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export type Behavior = <Output, State>(
  coalgebra: SequenceCoalgebra<Output, State>,
  state: State,
) => Stream.Stream<Output>;

/**
 * The behavior of a sequence coalgebra, which gives from every state the sequence of the outputs that the coalgebra gives from the state on until it gives nothing.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export const behavior: Behavior = <Output, State>(
  coalgebra: SequenceCoalgebra<Output, State>,
  state: State,
): Stream.Stream<Output> =>
  Stream.unfold(
    state,
    Function.flow(
      (current) =>
        Option.map(coalgebra.structure(current), (step) => [step.output, step.next] as const),
      Option.getOrUndefined,
      Effect.succeed,
    ),
  );

/**
 * The steps of a sequence coalgebra, which gives from every state the sequence of the steps that the coalgebra takes from the state on until it gives nothing, each an output with the next state, the behavior of the coalgebra whose output is the whole step.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export type Steps = <Output, State>(
  coalgebra: SequenceCoalgebra<Output, State>,
  state: State,
) => Stream.Stream<{ readonly output: Output; readonly next: State }>;

/**
 * The steps of a sequence coalgebra, which gives from every state the sequence of the steps that the coalgebra takes from the state on until it gives nothing, each an output with the next state, the behavior of the coalgebra whose output is the whole step.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export const steps: Steps = <Output, State>(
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

/** The coalgebra that maps every output of a sequence coalgebra by a function, upon the state space of the coalgebra. */
export interface MapOutput {
  <Output, MappedOutput, State>(
    coalgebra: SequenceCoalgebra<Output, State>,
    f: (output: Output) => MappedOutput,
  ): SequenceCoalgebra<MappedOutput, State>;
  <Output, MappedOutput>(
    f: (output: Output) => MappedOutput,
  ): <State>(coalgebra: SequenceCoalgebra<Output, State>) => SequenceCoalgebra<MappedOutput, State>;
}

/** The coalgebra that maps every output of a sequence coalgebra by a function, upon the state space of the coalgebra. */
export const mapOutput: MapOutput = Function.dual(
  2,
  <Output, MappedOutput, State>(
    coalgebra: SequenceCoalgebra<Output, State>,
    f: (output: Output) => MappedOutput,
  ): SequenceCoalgebra<MappedOutput, State> => ({
    structure: (state: State) => {
      const step = coalgebra.structure(state);
      return Option.map(step, (step) => ({ output: f(step.output), next: step.next }));
    },
  }),
);

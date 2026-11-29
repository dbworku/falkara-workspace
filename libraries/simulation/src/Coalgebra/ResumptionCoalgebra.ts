import { Array, Cause, Channel, Effect, Result } from 'effect';

import * as Theory from '#src/Coalgebra/ResumptionCoalgebra.theory';
import type * as EffectFunctor from '#src/Functor/EffectFunctor';

export {
  behavior,
  behaviorEffect,
  make,
  makeEffect,
  type ResumptionCoalgebra,
  steps,
  stepsEffect,
  toSequenceCoalgebra,
  toSequenceCoalgebraEffect,
} from '#src/Coalgebra/ResumptionCoalgebra.theory';

/**
 * The channel of a resumption coalgebra whose every step is an effect, which emits from every state the outputs that the coalgebra gives from the state on, ends with the result that the coalgebra gives at last, and fails where a step fails.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export const channelEffect = <Output, Done, State, E, R>(
  coalgebra: Theory.ResumptionCoalgebra<Output, Done, State, EffectFunctor.EffectFunctor<E, R>>,
  state: State,
): Channel.Channel<Array.NonEmptyReadonlyArray<Output>, E, Done, unknown, unknown, unknown, R> =>
  Channel.fromPull(
    Effect.sync(() => {
      // The pull keeps the state that the last step leads to, as every pull takes one step.
      let current = state;
      return Effect.flatMap(
        Effect.suspend(() => coalgebra.structure(current)),
        Result.match({
          onFailure: (done) => Cause.done(done),
          onSuccess: (step) => {
            current = step.next;
            return Effect.succeed(Array.of(step.output));
          },
        }),
      );
    }),
  );

/**
 * The channel of a resumption coalgebra, which emits from every state the outputs that the coalgebra gives from the state on and ends with the result that the coalgebra gives at last.
 *
 * @see https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1
 */
export const channel = <Output, Done, State>(
  coalgebra: Theory.ResumptionCoalgebra<Output, Done, State>,
  state: State,
): Channel.Channel<Array.NonEmptyReadonlyArray<Output>, never, Done> =>
  channelEffect(
    Theory.makeEffect({
      structure: (current: State) => Effect.succeed(coalgebra.structure(current)),
    }),
    state,
  );

// Written by the translator from `Falkara.Simulation.Functor.EffectFunctor`, so every change by hand is lost when the translator runs.
import { Effect, type HKT } from 'effect';

import * as Functor from '#src/Functor.theory';

/**
 * An effect functor, which maps every type to the effects that need the requirements and either fail with the failure or succeed with a value of the type.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/ReaderT
 */
export interface EffectFunctor<out E, out R> extends HKT.TypeLambda {
  readonly type: Effect.Effect<this['Target'], E, R>;
}

/**
 * Gives the instance of an effect functor, which maps the value that an effect succeeds with.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/ReaderT
 */
export const functor = <E, R>(): Functor.Functor<EffectFunctor<E, R>> =>
  Functor.make<EffectFunctor<E, R>>({ map: (f) => (value) => Effect.map(value, f) });

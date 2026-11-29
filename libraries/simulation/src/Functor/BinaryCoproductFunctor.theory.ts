// Written by the translator from `Falkara.Simulation.Functor.BinaryCoproductFunctor`, so every change by hand is lost when the translator runs.
import { type HKT, Result } from 'effect';

import * as Functor from '#src/Functor.theory';

/**
 * A functor of binary coproducts, which maps every type to its binary coproduct with the summand.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.ofTypeFunctor
 */
export interface BinaryCoproductFunctor<out Summand> extends HKT.TypeLambda {
  readonly type: Result.Result<this['Target'], Summand>;
}

/**
 * Gives the instance of a functor of binary coproducts, which maps the value of a success.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.ofTypeFunctor
 */
export const functor = <Summand>(): Functor.Functor<BinaryCoproductFunctor<Summand>> =>
  Functor.make<BinaryCoproductFunctor<Summand>>({ map: (f) => (value) => Result.map(value, f) });

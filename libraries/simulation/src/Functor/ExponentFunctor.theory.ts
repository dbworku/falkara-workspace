// Written by the translator from `Falkara.Simulation.Functor.ExponentFunctor`, so every change by hand is lost when the translator runs.
import type { HKT } from 'effect';

import * as Functor from '#src/Functor.theory';

/**
 * An exponent functor, which maps every type to the functions from the exponent into the type.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.coyoneda
 */
export interface ExponentFunctor<in Exponent> extends HKT.TypeLambda {
  readonly type: (exponent: Exponent) => this['Target'];
}

/**
 * Gives the instance of an exponent functor, which maps the result of a function.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.coyoneda
 */
export const functor = <Exponent>(): Functor.Functor<ExponentFunctor<Exponent>> =>
  Functor.make<ExponentFunctor<Exponent>>({
    map: (f) => (value) => (exponent) => f(value(exponent)),
  });

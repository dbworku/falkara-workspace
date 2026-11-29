// Written by the translator from `Falkara.Simulation.Functor.BinaryProductFunctor`, so every change by hand is lost when the translator runs.
import type { HKT } from 'effect';

import * as Functor from '#src/Functor.theory';

/** A binary product of an output and the next state, which a coalgebra of the functor gives from every state. */
export interface Product<out Output, out Next> {
  /** The output that the coalgebra gives from the state. */
  readonly output: Output;
  /** The state that follows the state. */
  readonly next: Next;
}

/**
 * A functor of binary products, which maps every type to its binary product with the factor.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Limits.Types.binaryProductFunctor
 */
export interface BinaryProductFunctor<out Factor> extends HKT.TypeLambda {
  readonly type: Product<Factor, this['Target']>;
}

/**
 * Gives the instance of a functor of binary products, which maps the next state of a product.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Limits.Types.binaryProductFunctor
 */
export const functor = <Factor>(): Functor.Functor<BinaryProductFunctor<Factor>> =>
  Functor.make<BinaryProductFunctor<Factor>>({
    map: (f) => (value) => ({ output: value.output, next: f(value.next) }),
  });

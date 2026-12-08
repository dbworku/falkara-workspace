// Written by the translator from `Falkara.Simulation.Coalgebra`, so every change by hand is lost when the translator runs.
import { type HKT, Pipeable, Predicate } from 'effect';

import type * as Functor from '#src/Functor';

export const TypeId = '~@falkara/simulation/Coalgebra';
export function pipeMethod(this: unknown): unknown {
  return Pipeable.pipeArguments(this, arguments);
}

/**
 * A system that gives from every state its next step, in the shape that its endofunctor sets.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Endofunctor.Coalgebra
 */
export interface Coalgebra<out Endofunctor extends HKT.TypeLambda, in out State>
  extends Pipeable.Pipeable {
  readonly [TypeId]: typeof TypeId;
  /** The function that gives the next step of the system from a state. */
  readonly structure: (state: State) => HKT.Kind<Endofunctor, never, never, never, State>;
}

/**
 * Creates a system from the instance of its endofunctor and the function that gives its next step.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Endofunctor.Coalgebra
 */
export const make =
  <Endofunctor extends HKT.TypeLambda>(_endofunctor: Functor.Functor<Endofunctor>) =>
  <State>(fields: {
    /** The function that gives the next step of the system from a state. */
    readonly structure: (state: State) => HKT.Kind<Endofunctor, never, never, never, State>;
  }): Coalgebra<Endofunctor, State> =>
    of(fields);

/**
 * Creates a system from its fields, as every other constructor and every combinator of the system does.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Endofunctor.Coalgebra
 */
export const of = <Endofunctor extends HKT.TypeLambda, State>(fields: {
  /** The function that gives the next step of the system from a state. */
  readonly structure: (state: State) => HKT.Kind<Endofunctor, never, never, never, State>;
}): Coalgebra<Endofunctor, State> => ({
  structure: fields.structure,
  pipe: pipeMethod,
  [TypeId]: TypeId,
});

/**
 * Tells whether a value is a system of any kind.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Endofunctor.Coalgebra
 */
export const isCoalgebra = (u: unknown): u is Coalgebra<HKT.TypeLambda, unknown> =>
  Predicate.hasProperty(u, TypeId);

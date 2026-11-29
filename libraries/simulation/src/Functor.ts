// Written by the translator from `Falkara.Simulation.Functor`, so every change by hand is lost when the translator runs.
import { Function, type HKT } from 'effect';

/**
 * An endofunctor, with its action on objects as its type parameter and its action on morphisms.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Functor
 */
export interface Functor<
  in out Endofunctor extends HKT.TypeLambda,
> extends HKT.TypeClass<Endofunctor> {
  /** The action of a functor on morphisms. */
  readonly map: <X, Y>(
    f: (x: X) => Y,
  ) => (
    value: HKT.Kind<Endofunctor, never, never, never, X>,
  ) => HKT.Kind<Endofunctor, never, never, never, Y>;
}

/**
 * Creates an instance of an endofunctor from its action on morphisms.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Functor
 */
export const make = <Endofunctor extends HKT.TypeLambda>(fields: Functor<Endofunctor>) => fields;

/**
 * Gives the predicates that tell whether an instance preserves identity morphisms and composition, comparing the values of its endofunctor by the given equivalence.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Functor
 */
export const axioms = <Endofunctor extends HKT.TypeLambda>(
  instance: Functor<Endofunctor>,
  equivalence: <X>(
    self: HKT.Kind<Endofunctor, never, never, never, X>,
    that: HKT.Kind<Endofunctor, never, never, never, X>,
  ) => boolean,
) => ({
  /** The predicate that tells whether the instance preserves identity morphisms. */
  map_id: <X>(value: HKT.Kind<Endofunctor, never, never, never, X>): boolean =>
    equivalence<X>(
      instance.map<X, X>(Function.identity<X>)(value),
      (Function.identity<HKT.Kind<Endofunctor, never, never, never, X>>)(value),
    ),
  /** The predicate that tells whether the instance preserves composition. */
  map_comp: <X, Y, Z>(
    f: (x: X) => Y,
    g: (y: Y) => Z,
    value: HKT.Kind<Endofunctor, never, never, never, X>,
  ): boolean =>
    equivalence<Z>(
      instance.map<X, Z>(Function.flow(f, g))(value),
      Function.flow(instance.map<X, Y>(f), instance.map<Y, Z>(g))(value),
    ),
});

/**
 * An identity functor, which maps every type to itself.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Functor.id
 */
export interface Id extends HKT.TypeLambda {
  readonly type: this['Target'];
}

/**
 * Gives the instance of the identity functor.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Functor.id
 */
export const id = (): Functor<Id> => make<Id>({ map: (f) => (value) => f(value) });

/**
 * A composite of two endofunctors, which applies the first endofunctor and then the second endofunctor.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Functor.comp
 */
export interface Comp<
  in out FirstEndofunctor extends HKT.TypeLambda,
  out SecondEndofunctor extends HKT.TypeLambda,
>
  extends HKT.TypeLambda {
  readonly type: HKT.Kind<
    SecondEndofunctor,
    never,
    never,
    never,
    HKT.Kind<FirstEndofunctor, never, never, never, this['Target']>
  >;
}

/**
 * Gives the instance of a composite from the instances of its two endofunctors.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Functor.comp
 */
export const comp = <
  FirstEndofunctor extends HKT.TypeLambda,
  SecondEndofunctor extends HKT.TypeLambda,
>(
  firstEndofunctor: Functor<FirstEndofunctor>,
  secondEndofunctor: Functor<SecondEndofunctor>,
): Functor<Comp<FirstEndofunctor, SecondEndofunctor>> =>
  make<Comp<FirstEndofunctor, SecondEndofunctor>>({
    map: (f) => (value) => secondEndofunctor.map(firstEndofunctor.map(f))(value),
  });

/**
 * A constant functor, which maps every type to the constant.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Functor.const
 */
export interface Const<out Constant> extends HKT.TypeLambda {
  readonly type: Constant;
}

/**
 * Gives the instance of a constant functor.
 *
 * @see https://leanprover-community.github.io/mathlib4_docs/find/#doc/CategoryTheory.Functor.const
 */
const const_ = <Constant>(): Functor<Const<Constant>> =>
  make<Const<Constant>>({ map: (_f) => (value) => value });
export { const_ as const };

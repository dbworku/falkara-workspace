module

meta import Translator.Translate
import Translation.Rules

import all TranslatorTest.Fixture.Clock
import all TranslatorTest.Fixture.Lamp
import all Mathlib.CategoryTheory.Endofunctor.Algebra
import all Mathlib.CategoryTheory.Functor.Basic

/-!
# Bundle

The module defines the checks of the declarations of TypeScript that the bundled structures, the
functors, and the roots of the theory take. A bundled structure of Mathlib, the clock of the fixture
{lit}`Clock`, takes an interface with a type parameter in place of its state space and a function in
place of its transition, a constructor of the fields that a caller writes, and a primitive
constructor at every monad that gives them with {lit}`pipe` and the brand of the clockwork, its
root, and the chiming clock of the fixture takes its chimes as a type parameter before the state
space, which TypeScript reads as covariant, and a pair as a tuple that TypeScript keeps read-only.
The clockwork of the fixture, the coalgebra of Mathlib with its category and its functor as
parameters, takes its category as the category of types and its functor as a type parameter
constrained to a type lambda of Effect, which {lit}`HKT.Kind` applies to the state space and which
the first of the two calls of its constructor takes, and, as the root of every clock, a brand named
after the theory and the clockwork, {lit}`pipe`, an interface that extends {lit}`Pipeable` and holds
the brand, a primitive constructor of its fields, and a guard, and the functor of the chimes takes
an interface that extends the type lambda, with the pair of a chime and the object of the lambda,
{lit}`this['Target']`, as its type. The curried functor of the dials, which maps the opposite of the
types, takes a type parameter for a type of settings, which TypeScript reads as contravariant, and
the gear train, a composite of two functors, takes a type parameter for each of them, which
{lit}`HKT.Kind` applies one inside the other. The lantern of the fixture {lit}`Lamp` takes its type
of lights as the type parameter and its light as the field, with its comment, that the clauses of
the command {lit}`export_typescript` of the lantern give in another module, and is a root of its
own.
-/

/--
info: /** A clock that ticks from every state to its next state. */
export interface Clock<in out V> {
/** structure morphism of the coalgebra */
readonly str: (v: V) => V;
}

/** Creates a clock from the function that gives its next state. */
export const make = <V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => V;
}): Clock<V> => of(fields);

/** Creates a clockwork from its fields, as every other constructor of a clockwork does. */
export const of = <V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => V;
}): Clock<V> => ({ str: fields.str, pipe: Clock.clockworkPipeMethod, [Clock.clockworkTypeId]: Clock.clockworkTypeId });
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.Clock)

/--
info: /** A clock that chimes and ticks from every state to its next state. */
export interface ChimingClock<out B, in out V> {
/** structure morphism of the coalgebra */
readonly str: (v: V) => readonly [B, V];
}

/** Creates a chiming clock from the function that gives its chime and its next state. */
export const chimingClock = <B, V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => readonly [B, V];
}): ChimingClock<B, V> => chimingClockOf(fields);

/** Creates a clockwork from its fields, as every other constructor of a clockwork does. */
export const chimingClockOf = <B, V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => readonly [B, V];
}): ChimingClock<B, V> => ({ str: fields.str, pipe: Clock.clockworkPipeMethod, [Clock.clockworkTypeId]: Clock.clockworkTypeId });
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.ChimingClock)

/--
info: export const clockworkTypeId = '~@geometry/Clockwork';
export function clockworkPipeMethod(
this: unknown,
): unknown {
return Pipeable.pipeArguments(this, arguments);
}

/** A clockwork that moves every state by a functor. */
export interface Clockwork<out F extends HKT.TypeLambda, in out V> extends Pipeable.Pipeable {
readonly [clockworkTypeId]: typeof clockworkTypeId;
/** structure morphism of the coalgebra */
readonly str: (v: V) => HKT.Kind<F, never, never, never, V>;
}

/** Creates a clockwork from the function that moves a state by its functor. */
export const clockwork = <F extends HKT.TypeLambda>(_f: Clock.Gear<F>) => <V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => HKT.Kind<F, never, never, never, V>;
}): Clockwork<F, V> => clockworkOf(fields);

/** Creates a clockwork from its fields, as every other constructor of a clockwork does. */
export const clockworkOf = <F extends HKT.TypeLambda, V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => HKT.Kind<F, never, never, never, V>;
}): Clockwork<F, V> => ({ str: fields.str, pipe: clockworkPipeMethod, [clockworkTypeId]: clockworkTypeId });

/** Tells whether a value is a clockwork. */
export const isClockwork = (u: unknown): u is Clockwork<HKT.TypeLambda, unknown> => Predicate.hasProperty(u, clockworkTypeId);
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.Clockwork)

/--
info: /** The functor of the chimes, which gives a chime and the next state. */
export interface ChimeFunctor<out B> extends HKT.TypeLambda {
readonly type: readonly [B, this['Target']];
}
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.ChimeFunctor)

/--
info: /** The curried functor of the chimes, which maps every type of chimes to the functor of the chimes. */
export interface ChimesFunctor<out X> extends HKT.TypeLambda {
readonly type: readonly [X, this['Target']];
}
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.chimesFunctor)

/--
info: /** The curried functor of the dials, which maps every type of settings to the functor that turns a setting into the next state. */
export interface DialsFunctor<in Setting> extends HKT.TypeLambda {
readonly type: (setting: Setting) => this['Target'];
}
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.dialsFunctor)

/--
info: /** A gear, a functor that a clockwork moves its states by. */
export interface Gear<in out Motion extends HKT.TypeLambda> extends HKT.TypeClass<Motion> {
/** The action of a functor on morphisms. */
readonly map: <X, Y>(f: (x: X) => Y) => (value: HKT.Kind<Motion, never, never, never, X>) => HKT.Kind<Motion, never, never, never, Y>;
}

/** Creates a gear from its action on morphisms. */
export const gear = <Motion extends HKT.TypeLambda>(fields: Gear<Motion>) => fields;

/** Gives the axioms of a gear as predicates that tell whether a gear keeps them. */
export const gearAxioms = <Motion extends HKT.TypeLambda>(
instance: Gear<Motion>,
equivalence: <X>(self: HKT.Kind<Motion, never, never, never, X>, that: HKT.Kind<Motion, never, never, never, X>) => boolean,
) => ({
/** A functor preserves identity morphisms. */
map_id: <X>(value: HKT.Kind<Motion, never, never, never, X>): boolean => equivalence<X>(instance.map<X, X>(Function.identity<X>)(value), Function.identity<HKT.Kind<Motion, never, never, never, X>>(value)),
/** A functor preserves composition. */
map_comp: <X, Y, Z>(f: (x: X) => Y, g: (y: Y) => Z, value: HKT.Kind<Motion, never, never, never, X>): boolean => equivalence<Z>(instance.map<X, Z>(Function.flow(f, g))(value), Function.flow(instance.map<X, Y>(f), instance.map<Y, Z>(g))(value)),
});
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.Gear)

/--
info: /** A gear train, which moves every state by one gear and then by another. */
export interface GearTrain<in out Driver extends HKT.TypeLambda, out Follower extends HKT.TypeLambda> extends HKT.TypeLambda {
readonly type: HKT.Kind<Follower, never, never, never, HKT.Kind<Driver, never, never, never, this['Target']>>;
}
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.GearTrain)

/--
info: export const lanternTypeId = '~@geometry/Lantern';
export function lanternPipeMethod(
this: unknown,
): unknown {
return Pipeable.pipeArguments(this, arguments);
}

/** A lantern, a lamp that shows a light. */
export interface Lantern<out Shade> extends Pipeable.Pipeable {
readonly [lanternTypeId]: typeof lanternTypeId;
/** The beam that the lamp casts. */
readonly beam: Shade;
}

/** Creates a lantern from the beam that it casts. */
export const lantern = <Shade>(fields: {
/** The beam that the lamp casts. */
readonly beam: Shade;
}): Lantern<Shade> => lanternOf(fields);

/** Creates a lantern from its fields, as every other constructor of a lantern does. */
export const lanternOf = <Shade>(fields: {
/** The beam that the lamp casts. */
readonly beam: Shade;
}): Lantern<Shade> => ({ beam: fields.beam, pipe: lanternPipeMethod, [lanternTypeId]: lanternTypeId });

/** Tells whether a value is a lantern. */
export const isLantern = (u: unknown): u is Lantern<unknown> => Predicate.hasProperty(u, lanternTypeId);
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.Lantern)

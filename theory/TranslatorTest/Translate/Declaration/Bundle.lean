module

meta import Translator.Translate
import Translation.Rules

import all TranslatorTest.Fixture.Clock
import all TranslatorTest.Fixture.Lamp

/-!
# Bundle

The module defines the checks of {name}`Translator.declarationOf` on bundled structures outside
their own module: the clock of {lit}`Clock` qualifies its root {lit}`Clock.clockworkPipeMethod` and
{lit}`Clock.clockworkTypeId` across modules, and the lantern of {lit}`Lamp` takes its type of lights
as its type parameter, its field and comment from {lit}`export_typescript`, and is a root of its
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

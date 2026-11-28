module

meta import Translator.Main
import Falkara.Translation.Rules

import all TranslatorTest.Fixture.Coordinate
import all TranslatorTest.Fixture.Organ

/-!
# Body

The module defines the checks of the bodies of the functions of the theory that a module of a
package re-exports from the generated module. The organ that transposes the tones of an organ takes
its body from its definition: the structure of the organ that the module declares as the object of
its fields, its step as a constant, and the pair of the tone and the next state as the record that
the functor of the tones names, inside `Function.dual`, as its first parameter is an organ, and it
leaves the contract. The coordinate shifted by an offset builds a structure of data, which takes
the constructor that the generated module declares, as the constructor of a structure of data
brands the value.

## Implementation Notes

The checks compare the printed file with the text that the translator writes by `#guard_msgs` on
`#eval`, as `#guard` emits no message on success, which the linter `linter.hashCommand` of Mathlib
refuses.
-/

/--
info: // Written by the translator from `TranslatorTest.Fixture.Organ`, so every change by hand is lost when the translator runs.
import { Function, type HKT, type Stream } from 'effect';

import type * as Clock from '#src/Fixture/Clock.theory';
import type * as Module from '#src/Fixture/Organ';

/** The curried functor of the tones, which maps every type of tones to the functor that gives a tone and the next state. */
export interface TonesFunctor<out Tone> extends HKT.TypeLambda {
readonly type: readonly [Tone, this['Target']];
}

/** An organ that sounds a tone upon every key and moves to its next state. */
export interface Organ<in Key, out Tone, in out V> extends Clock.Clockwork<Clock.GearTrain<TonesFunctor<Tone>, Clock.DialsFunctor<Key>>, V> {
/** structure morphism of the coalgebra */
readonly str: (v: V) => (key: Key) => { readonly tone: Tone; readonly next: V };
}

/** Creates an organ from the function that gives its tone and its next state upon a key. */
export const make = <Key, Tone, V>(fields: Organ<Key, Tone, V>) => fields;

/** The tones that an organ plays from a state upon the keys one after another. */
export interface Play {
<Key, Tone, V, E = never, R = never>(organ: Organ<Key, Tone, V>, state: V, keys: Stream.Stream<Key, E, R>): Stream.Stream<Tone, E, R>;
<Key, Tone, V>(organ: Organ<Key, Tone, V>, state: V): <E = never, R = never>(keys: Stream.Stream<Key, E, R>) => Stream.Stream<Tone, E, R>;
}

/** The sounds of an organ from a state upon the keys one after another, every tone with the next state. */
export interface Sounds {
<Key, Tone, V, E = never, R = never>(organ: Organ<Key, Tone, V>, state: V, keys: Stream.Stream<Key, E, R>): Stream.Stream<{ readonly tone: Tone; readonly next: V }, E, R>;
<Key, Tone, V>(organ: Organ<Key, Tone, V>, state: V): <E = never, R = never>(keys: Stream.Stream<Key, E, R>) => Stream.Stream<{ readonly tone: Tone; readonly next: V }, E, R>;
}

/** The organ that transposes every tone of an organ by an interval, upon the state space of the organ. */
export interface Transpose {
<Key, Tone, Transposed, V>(organ: Organ<Key, Tone, V>, interval: (tone: Tone) => Transposed): Organ<Key, Transposed, V>;
<Tone, Transposed>(interval: (tone: Tone) => Transposed): <Key, V>(organ: Organ<Key, Tone, V>) => Organ<Key, Transposed, V>;
}

/** The organ that transposes every tone of an organ by an interval, upon the state space of the organ. */
export const transpose: Transpose = Function.dual(2, <Key, Tone, Transposed, V>(
organ: Organ<Key, Tone, V>,
interval: (tone: Tone) => Transposed,
): Organ<Key, Transposed, V> => ({ str: (state: V) => {
const step = organ.str(state);
return (key: Key) => ({ tone: interval(step(key).tone), next: step(key).next });
} }));

/** A music box that sounds a tone from every state and moves to its next state upon a key. */
export interface MusicBox<in Key, out Tone, in out V> extends Clock.Clockwork<Clock.GearTrain<Clock.DialsFunctor<Key>, TonesFunctor<Tone>>, V> {
/** structure morphism of the coalgebra */
readonly str: (v: V) => { readonly tone: Tone; readonly next: (key: Key) => V };
}

/** Creates a music box from the function that gives its tone and its next state upon a key. */
export const musicBox = <Key, Tone, V>(fields: MusicBox<Key, Tone, V>) => fields;

/** A contract of the functions of the theory that the module `Fixture/Organ` of the package implements. */
interface Contract {
/** The tones that an organ plays from a state upon the keys one after another. */
readonly play: Play;
/** The sounds of an organ from a state upon the keys one after another, every tone with the next state. */
readonly sounds: Sounds;
/** Gives the gear of the functor of the tones at a type of tones. */
readonly tonesFunctor: <Tone>() => Clock.Gear<TonesFunctor<Tone>>;
}

/** A check of the module `Fixture/Organ` of the package, which fails to compile where the module leaves a function of the contract out or gives the function another type. */
type _Implemented<Implementation extends Contract = typeof Module> = Implementation;
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print
    (← Translator.fileOf `TranslatorTest `Geometry `TranslatorTest.Fixture.Organ ["transpose"])

/--
info: // Written by the translator from `TranslatorTest.Fixture.Coordinate`, so every change by hand is lost when the translator runs.
import { Brand, Function, Rational, Schema } from 'effect';

/** A schema of a coordinate of a point, which decodes its value. */
export const Coordinate = Schema.Struct({
/** The value of the coordinate. */
value: Schema.Rational,
}).pipe(Schema.brand('Coordinate'));

/** A coordinate of a point. */
export type Coordinate = typeof Coordinate.Type;

/** Brands a coordinate from its value without a check. */
export const make = Brand.nominal<Coordinate>();

/** The coordinate whose value is 1. */
export const unit: Coordinate = make({ value: Rational.fromBigInt(1n) });

/** The coordinate shifted by an offset. */
export interface Shift {
(coordinate: Coordinate, offset: Rational.Rational): Coordinate;
(offset: Rational.Rational): (coordinate: Coordinate) => Coordinate;
}

/** The coordinate shifted by an offset. */
export const shift: Shift = Function.dual(2, (
coordinate: Coordinate,
offset: Rational.Rational,
): Coordinate => make({ value: Rational.sum(coordinate.value, offset) }));
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print
    (← Translator.fileOf `TranslatorTest `Geometry `TranslatorTest.Fixture.Coordinate ["shift"])

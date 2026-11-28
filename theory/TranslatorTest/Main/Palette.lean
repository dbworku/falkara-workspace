module

meta import Translator.Main
import Falkara.Translation.Rules

import all TranslatorTest.Fixture.Bell
import all TranslatorTest.Fixture.Carillon
import all TranslatorTest.Fixture.Clock
import all Mathlib.CategoryTheory.Endofunctor.Algebra
import all Mathlib.CategoryTheory.Functor.Basic

/-!
# Palette

The module defines the checks of the palettes of the editor that the translator writes for the
modules of the theory. The bell of the fixture `Bell` takes a primitive of its constructor, whose
parameter is its structure, a function into a pair, and its peal and its answer take a primitive
each, whose input port is the bell and whose parameters are its state and the chimes it hears, each
with the definition that the fixture writes and the declaration of TypeScript of its counterpart.
The carillon of the fixture `Carillon` takes no palette, as its tolls give a stream of sums, which
the palette has no type for.
-/

/--
info: // Written by the translator from `TranslatorTest.Fixture.Bell`, so every change by hand is lost when the translator runs.
import type * as Palette from '#src/Palette';

/** The primitives of the theory that `TranslatorTest.Fixture.Bell` declares, in the order of their declarations. */
export const primitives: ReadonlyArray<Palette.Primitive> = [{ name: 'Bell.make', declaration: 'Geometry.Bell', title: 'Bell', description: 'A bell that rings a chime and moves to its next state.', typeParameters: ['B', 'V'], inputs: [], outputs: [{ name: 'bell', type: { _tag: 'Named', name: 'Bell', arguments: [{ _tag: 'Variable', name: 'B' }, { _tag: 'Variable', name: 'V' }] } }], parameters: [{ name: 'str', type: { _tag: 'Function', parameters: [{ _tag: 'Variable', name: 'V' }], result: { _tag: 'Product', first: { _tag: 'Variable', name: 'B' }, second: { _tag: 'Variable', name: 'V' } } } }], source: { lean: `abbrev Bell (B : Type) :=
  CategoryTheory.Endofunctor.Coalgebra (chimesFunctor.obj B)`, effect: `export const make = <B, V>(fields: Bell<B, V>) => fields;` } }, { name: 'Bell.peal', declaration: 'Geometry.Bell.peal', title: 'Peal', description: 'The peal of a bell, the stream of the chimes that it rings from a state on.', typeParameters: ['B', 'V'], inputs: [{ name: 'bell', type: { _tag: 'Named', name: 'Bell', arguments: [{ _tag: 'Variable', name: 'B' }, { _tag: 'Variable', name: 'V' }] } }], outputs: [{ name: 'peal', type: { _tag: 'Stream', element: { _tag: 'Variable', name: 'B' } } }], parameters: [{ name: 'state', type: { _tag: 'Variable', name: 'V' } }], source: { lean: `def Bell.peal {B : Type} (bell : Bell B) (state : bell.V) : Stream' B :=
  Stream'.corec' bell.str state`, effect: `export type Peal = <B, V>(bell: Bell<B, V>, state: V) => Stream.Stream<B>;` } }, { name: 'Bell.answer', declaration: 'Geometry.Bell.answer', title: 'Answer', description: 'The answer of a bell to the chimes it hears, every chime it hears with the chime it rings.', typeParameters: ['B', 'V'], inputs: [{ name: 'bell', type: { _tag: 'Named', name: 'Bell', arguments: [{ _tag: 'Variable', name: 'B' }, { _tag: 'Variable', name: 'V' }] } }], outputs: [{ name: 'answer', type: { _tag: 'Stream', element: { _tag: 'Product', first: { _tag: 'Variable', name: 'B' }, second: { _tag: 'Variable', name: 'B' } } } }], parameters: [{ name: 'state', type: { _tag: 'Variable', name: 'V' } }, { name: 'heard', type: { _tag: 'Stream', element: { _tag: 'Variable', name: 'B' } } }], source: { lean: `def Bell.answer {B : Type} (bell : Bell B) (state : bell.V) (heard : Stream' B) : Stream' (B × B) :=
  Stream'.zip Prod.mk heard (bell.peal state)`, effect: `export interface Answer {
<B, V, E = never, R = never>(bell: Bell<B, V>, state: V, heard: Stream.Stream<B, E, R>): Stream.Stream<readonly [B, B], E, R>;
<B, V>(bell: Bell<B, V>, state: V): <E = never, R = never>(heard: Stream.Stream<B, E, R>) => Stream.Stream<readonly [B, B], E, R>;
}` } }];
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.paletteOf `TranslatorTest `Geometry `TranslatorTest.Fixture.Bell
    (include_str "../Fixture/Bell.lean"))

/-- error: `Geometry.Carillon.tolls` has no primitive in the palette, as the palette has no type for a sum. -/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.paletteOf `TranslatorTest `Geometry `TranslatorTest.Fixture.Carillon
    (include_str "../Fixture/Carillon.lean"))

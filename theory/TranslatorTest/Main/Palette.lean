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
the palette has no type for. No primitive of the bell is a leaf of the checker, as each takes type
parameters, and the palette holds as well the plumbing of a diagram of signals, the identity of the
image of the checker that it is given, and the kinds of the refusals of a design.
-/

/--
info: // Written by the translator from `TranslatorTest.Fixture.Bell`, so every change by hand is lost when the translator runs.
import type * as Palette from '#src/Palette';

/** The primitives of the theory that `TranslatorTest.Fixture.Bell` declares, in the order of their declarations. */
export const primitives: ReadonlyArray<Palette.Primitive> = [{ name: 'Bell.make', declaration: 'Geometry.Bell', title: 'Bell', description: 'A bell that rings a chime and moves to its next state.', typeParameters: ['B', 'V'], inputs: [], outputs: [{ name: 'bell', type: { _tag: 'Named', name: 'Bell', arguments: [{ _tag: 'Variable', name: 'B' }, { _tag: 'Variable', name: 'V' }] } }], parameters: [{ name: 'str', type: { _tag: 'Function', parameters: [{ _tag: 'Variable', name: 'V' }], result: { _tag: 'Product', first: { _tag: 'Variable', name: 'B' }, second: { _tag: 'Variable', name: 'V' } } } }], leaf: false, source: { lean: `abbrev Bell (B : Type) :=
  CategoryTheory.Endofunctor.Coalgebra (chimesFunctor.obj B)`, effect: `export const make = <B, V>(fields: Bell<B, V>) => fields;` } }, { name: 'Bell.peal', declaration: 'Geometry.Bell.peal', title: 'Peal', description: 'The peal of a bell, the stream of the chimes that it rings from a state on.', typeParameters: ['B', 'V'], inputs: [{ name: 'bell', type: { _tag: 'Named', name: 'Bell', arguments: [{ _tag: 'Variable', name: 'B' }, { _tag: 'Variable', name: 'V' }] } }], outputs: [{ name: 'peal', type: { _tag: 'Stream', element: { _tag: 'Variable', name: 'B' } } }], parameters: [{ name: 'state', type: { _tag: 'Variable', name: 'V' } }], leaf: false, source: { lean: `def Bell.peal {B : Type} (bell : Bell B) (state : bell.V) : Stream' B :=
  Stream'.corec' bell.str state`, effect: `export type Peal = <B, V>(bell: Bell<B, V>, state: V) => Stream.Stream<B>;` } }, { name: 'Bell.answer', declaration: 'Geometry.Bell.answer', title: 'Answer', description: 'The answer of a bell to the chimes it hears, every chime it hears with the chime it rings.', typeParameters: ['B', 'V'], inputs: [{ name: 'bell', type: { _tag: 'Named', name: 'Bell', arguments: [{ _tag: 'Variable', name: 'B' }, { _tag: 'Variable', name: 'V' }] } }], outputs: [{ name: 'answer', type: { _tag: 'Stream', element: { _tag: 'Product', first: { _tag: 'Variable', name: 'B' }, second: { _tag: 'Variable', name: 'B' } } } }], parameters: [{ name: 'state', type: { _tag: 'Variable', name: 'V' } }, { name: 'heard', type: { _tag: 'Stream', element: { _tag: 'Variable', name: 'B' } } }], leaf: false, source: { lean: `def Bell.answer {B : Type} (bell : Bell B) (state : bell.V) (heard : Stream' B) : Stream' (B × B) :=
  Stream'.zip Prod.mk heard (bell.peal state)`, effect: `export interface Answer {
<B, V, E = never, R = never>(bell: Bell<B, V>, state: V, heard: Stream.Stream<B, E, R>): Stream.Stream<readonly [B, B], E, R>;
<B, V>(bell: Bell<B, V>, state: V): <E = never, R = never>(heard: Stream.Stream<B, E, R>) => Stream.Stream<readonly [B, B], E, R>;
}` } }];

/** The plumbing of a diagram of signals, each with the ports that the compiler of the checker gives its kind. */
export const plumbing: ReadonlyArray<Palette.Primitive> = [{ name: 'Wiring.input', declaration: '', title: 'Input', description: 'An input of the diagram, the signal of a stream of values.', typeParameters: ['Value'], inputs: [], outputs: [{ name: 'signal', type: { _tag: 'Variable', name: 'Value' } }], parameters: [{ name: 'inputs', type: { _tag: 'Stream', element: { _tag: 'Variable', name: 'Value' } } }], leaf: false, source: { lean: ``, effect: `` } }, { name: 'Wiring.output', declaration: '', title: 'Output', description: 'An output of the diagram, the signal that it gives.', typeParameters: ['Value'], inputs: [{ name: 'signal', type: { _tag: 'Variable', name: 'Value' } }], outputs: [], parameters: [], leaf: false, source: { lean: ``, effect: `` } }, { name: 'Wiring.delay', declaration: '', title: 'Delay', description: 'A delay, which gives at every step the value that its input took at the step before.', typeParameters: ['Value'], inputs: [{ name: 'input', type: { _tag: 'Variable', name: 'Value' } }], outputs: [{ name: 'output', type: { _tag: 'Variable', name: 'Value' } }], parameters: [{ name: 'initial', type: { _tag: 'Variable', name: 'Value' } }], leaf: false, source: { lean: ``, effect: `` } }, { name: 'Wiring.pair', declaration: '', title: 'Pair', description: 'The pair of two signals.', typeParameters: ['First', 'Second'], inputs: [{ name: 'first', type: { _tag: 'Variable', name: 'First' } }, { name: 'second', type: { _tag: 'Variable', name: 'Second' } }], outputs: [{ name: 'pair', type: { _tag: 'Product', first: { _tag: 'Variable', name: 'First' }, second: { _tag: 'Variable', name: 'Second' } } }], parameters: [], leaf: false, source: { lean: ``, effect: `` } }, { name: 'Wiring.first', declaration: '', title: 'First', description: 'The first component of a signal that is a pair.', typeParameters: ['First', 'Second'], inputs: [{ name: 'pair', type: { _tag: 'Product', first: { _tag: 'Variable', name: 'First' }, second: { _tag: 'Variable', name: 'Second' } } }], outputs: [{ name: 'value', type: { _tag: 'Variable', name: 'First' } }], parameters: [], leaf: false, source: { lean: ``, effect: `` } }, { name: 'Wiring.second', declaration: '', title: 'Second', description: 'The second component of a signal that is a pair.', typeParameters: ['First', 'Second'], inputs: [{ name: 'pair', type: { _tag: 'Product', first: { _tag: 'Variable', name: 'First' }, second: { _tag: 'Variable', name: 'Second' } } }], outputs: [{ name: 'value', type: { _tag: 'Variable', name: 'Second' } }], parameters: [], leaf: false, source: { lean: ``, effect: `` } }];

/** The identity of the image of the checker that the primitives go with, which the checker gives on `/design/capabilities`. */
export const image = '0123456789abcdef';

/** The names of every way that Lean refuses a design. */
export const refusalKinds = ['designJson', 'unknownPrimitive', 'unknownPort', 'missingInput', 'missingParameter', 'cyclicDesign', 'parameterSyntax', 'parameterType', 'wireMismatch', 'undeterminedType', 'kernelRefusal', 'untranslatable', 'designConstructor', 'loopWithoutDelay', 'notAPair', 'noInput', 'noOutput', 'elaborationUnavailable'] as const;
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.paletteOf `TranslatorTest `Geometry
    [(`TranslatorTest.Fixture.Bell, include_str "../Fixture/Bell.lean")] "0123456789abcdef")

/-- error: `Geometry.Carillon.tolls` has no primitive in the palette, as the palette has no type for a sum. -/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.paletteOf `TranslatorTest `Geometry
    [(`TranslatorTest.Fixture.Carillon, include_str "../Fixture/Carillon.lean")]
    "0123456789abcdef")

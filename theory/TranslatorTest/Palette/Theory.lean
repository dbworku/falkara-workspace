module

meta import Palette.Theory
import Translation.Rules

import all TranslatorTest.Fixture.Bell
import all TranslatorTest.Fixture.Carillon
import all TranslatorTest.Fixture.Clock
import all Mathlib.CategoryTheory.Endofunctor.Algebra
import all Mathlib.CategoryTheory.Functor.Basic

/-!
# Theory

The module defines the checks of the palettes of the editor that the program `palette` writes for
the modules of the theory. The bell of the fixture `Bell` takes a primitive of its constructor,
whose parameter is its structure, a function into a pair, and its peal and its answer take a
primitive each, whose input port is the bell and whose parameters are its state and the chimes it
hears, each with the definition that the fixture writes and the declaration of TypeScript of its
counterpart.
The carillon of the fixture `Carillon` takes no palette, as its tolls give a stream of sums, which
the palette has no type for. No primitive of the bell is a leaf of the checker, as each takes type
parameters, nor the delay, nor takes ports of signals, as none gives a machine, and the palette
holds as well the plumbing of a diagram of signals, the delay marked among it, and the identity of
the image of the checker that it is given.
-/

/--
info: // Written by the palette program from `TranslatorTest.Fixture.Bell`, so every change by hand is lost when the palette program runs.
import { Function, Option, Rational } from 'effect';

import type * as Palette from '#src/Palette';

/** The primitives of the theory that `TranslatorTest.Fixture.Bell` declares, in the order of their declarations. */
export const primitives: ReadonlyArray<Palette.Primitive> = [{ name: 'Bell.make', declaration: 'Geometry.Bell', title: 'Bell', description: 'A bell that rings a chime and moves to its next state.', typeParameters: ['B', 'V'], inputs: [], outputs: [{ name: 'bell', type: { _tag: 'Named', name: 'Bell', arguments: [{ _tag: 'Variable', name: 'B' }, { _tag: 'Variable', name: 'V' }] } }], parameters: [{ name: 'str', type: { _tag: 'Function', parameters: [{ _tag: 'Variable', name: 'V' }], result: { _tag: 'Product', first: { _tag: 'Variable', name: 'B' }, second: { _tag: 'Variable', name: 'V' } } } }], leaf: false, delay: false, source: { lean: `abbrev Bell (B : Type) :=
  CategoryTheory.Endofunctor.Coalgebra (chimesFunctor.obj B)`, effect: `export const make = <B, V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => readonly [B, V];
}): Bell<B, V> => of(fields);` } }, { name: 'Bell.peal', declaration: 'Geometry.Bell.peal', title: 'Peal', description: 'The peal of a bell, the stream of the chimes that it rings from a state on.', typeParameters: ['B', 'V'], inputs: [{ name: 'bell', type: { _tag: 'Named', name: 'Bell', arguments: [{ _tag: 'Variable', name: 'B' }, { _tag: 'Variable', name: 'V' }] } }], outputs: [{ name: 'peal', type: { _tag: 'Stream', element: { _tag: 'Variable', name: 'B' } } }], parameters: [{ name: 'state', type: { _tag: 'Variable', name: 'V' } }], leaf: false, delay: false, source: { lean: `def Bell.peal {B : Type} (bell : Bell B) (state : bell.V) : Stream' B :=
  Stream'.corec' bell.str state`, effect: `export type Peal = <B, V>(bell: Bell<B, V>, state: V) => Stream.Stream<B>;` } }, { name: 'Bell.answer', declaration: 'Geometry.Bell.answer', title: 'Answer', description: 'The answer of a bell to the chimes it hears, every chime it hears with the chime it rings.', typeParameters: ['B', 'V'], inputs: [{ name: 'bell', type: { _tag: 'Named', name: 'Bell', arguments: [{ _tag: 'Variable', name: 'B' }, { _tag: 'Variable', name: 'V' }] } }], outputs: [{ name: 'answer', type: { _tag: 'Stream', element: { _tag: 'Product', first: { _tag: 'Variable', name: 'B' }, second: { _tag: 'Variable', name: 'B' } } } }], parameters: [{ name: 'state', type: { _tag: 'Variable', name: 'V' } }, { name: 'heard', type: { _tag: 'Stream', element: { _tag: 'Variable', name: 'B' } } }], leaf: false, delay: false, source: { lean: `def Bell.answer {B : Type} (bell : Bell B) (state : bell.V) (heard : Stream' B) : Stream' (B × B) :=
  Stream'.zip Prod.mk heard (bell.peal state)`, effect: `export interface Answer {
<B, V, E = never, R = never>(bell: Bell<B, V>, state: V, heard: Stream.Stream<B, E, R>): Stream.Stream<readonly [B, B], E, R>;
<B, V>(bell: Bell<B, V>, state: V): <E = never, R = never>(heard: Stream.Stream<B, E, R>) => Stream.Stream<readonly [B, B], E, R>;
}` } }];

/** The plumbing of a diagram of signals, each with the ports and the parameters that the compiler of the checker gives its kind. */
export const plumbing: ReadonlyArray<Palette.Primitive> = [{ name: 'Wiring.input', declaration: '', title: 'Input', description: 'An input of the diagram, the signal of a stream of values.', typeParameters: ['Value'], inputs: [], outputs: [{ name: 'signal', type: { _tag: 'Variable', name: 'Value' } }], parameters: [{ name: 'inputs', type: { _tag: 'Stream', element: { _tag: 'Variable', name: 'Value' } } }], leaf: false, delay: false, source: { lean: ``, effect: `` } }, { name: 'Wiring.constant', declaration: '', title: 'Constant', description: 'A constant, which gives one value at every step.', typeParameters: ['Value'], inputs: [], outputs: [{ name: 'output', type: { _tag: 'Variable', name: 'Value' } }], parameters: [{ name: 'value', type: { _tag: 'Variable', name: 'Value' } }], leaf: false, delay: false, source: { lean: ``, effect: `` } }, { name: 'Wiring.output', declaration: '', title: 'Output', description: 'An output of the diagram, the signal that it gives.', typeParameters: ['Value'], inputs: [{ name: 'signal', type: { _tag: 'Variable', name: 'Value' } }], outputs: [], parameters: [], leaf: false, delay: false, source: { lean: ``, effect: `` } }, { name: 'Wiring.delay', declaration: '', title: 'Delay', description: 'A delay, which gives at every step the value that its input took at the step before.', typeParameters: ['Value'], inputs: [{ name: 'input', type: { _tag: 'Variable', name: 'Value' } }], outputs: [{ name: 'output', type: { _tag: 'Variable', name: 'Value' } }], parameters: [{ name: 'initial', type: { _tag: 'Variable', name: 'Value' } }], leaf: false, delay: true, source: { lean: ``, effect: `` } }, { name: 'Wiring.pair', declaration: '', title: 'Pair', description: 'The pair of two signals.', typeParameters: ['First', 'Second'], inputs: [{ name: 'first', type: { _tag: 'Variable', name: 'First' } }, { name: 'second', type: { _tag: 'Variable', name: 'Second' } }], outputs: [{ name: 'pair', type: { _tag: 'Product', first: { _tag: 'Variable', name: 'First' }, second: { _tag: 'Variable', name: 'Second' } } }], parameters: [], leaf: false, delay: false, source: { lean: ``, effect: `` } }, { name: 'Wiring.first', declaration: '', title: 'First', description: 'The first component of a signal that is a pair.', typeParameters: ['First', 'Second'], inputs: [{ name: 'pair', type: { _tag: 'Product', first: { _tag: 'Variable', name: 'First' }, second: { _tag: 'Variable', name: 'Second' } } }], outputs: [{ name: 'value', type: { _tag: 'Variable', name: 'First' } }], parameters: [], leaf: false, delay: false, source: { lean: ``, effect: `` } }, { name: 'Wiring.second', declaration: '', title: 'Second', description: 'The second component of a signal that is a pair.', typeParameters: ['First', 'Second'], inputs: [{ name: 'pair', type: { _tag: 'Product', first: { _tag: 'Variable', name: 'First' }, second: { _tag: 'Variable', name: 'Second' } } }], outputs: [{ name: 'value', type: { _tag: 'Variable', name: 'Second' } }], parameters: [], leaf: false, delay: false, source: { lean: ``, effect: `` } }];

/** The operations of the field of the rational numbers, each its primitive with the function that computes it, as the target Effect writes it. */
export const operations: ReadonlyArray<Palette.Operation> = [{ primitive: { name: 'Operation.add', declaration: 'HAdd.hAdd', title: 'Add', description: 'The sum of two rational numbers, the addition of their field.', typeParameters: [], inputs: [{ name: 'first', type: { _tag: 'Rational' } }, { name: 'second', type: { _tag: 'Rational' } }], outputs: [{ name: 'output', type: { _tag: 'Rational' } }], parameters: [], leaf: false, delay: false, source: { lean: `first + second`, effect: `Rational.sum(first, second)` } }, operate: (first, second) => Rational.sum(first, second) }, { primitive: { name: 'Operation.subtract', declaration: 'HSub.hSub', title: 'Subtract', description: 'The difference of two rational numbers, the subtraction of their field.', typeParameters: [], inputs: [{ name: 'first', type: { _tag: 'Rational' } }, { name: 'second', type: { _tag: 'Rational' } }], outputs: [{ name: 'output', type: { _tag: 'Rational' } }], parameters: [], leaf: false, delay: false, source: { lean: `first - second`, effect: `Rational.subtract(first, second)` } }, operate: (first, second) => Rational.subtract(first, second) }, { primitive: { name: 'Operation.multiply', declaration: 'HMul.hMul', title: 'Multiply', description: 'The product of two rational numbers, the multiplication of their field.', typeParameters: [], inputs: [{ name: 'first', type: { _tag: 'Rational' } }, { name: 'second', type: { _tag: 'Rational' } }], outputs: [{ name: 'output', type: { _tag: 'Rational' } }], parameters: [], leaf: false, delay: false, source: { lean: `first * second`, effect: `Rational.multiply(first, second)` } }, operate: (first, second) => Rational.multiply(first, second) }, { primitive: { name: 'Operation.divide', declaration: 'HDiv.hDiv', title: 'Divide', description: 'The quotient of two rational numbers, the division of their field, which is 0 where the divisor is 0.', typeParameters: [], inputs: [{ name: 'first', type: { _tag: 'Rational' } }, { name: 'second', type: { _tag: 'Rational' } }], outputs: [{ name: 'output', type: { _tag: 'Rational' } }], parameters: [], leaf: false, delay: false, source: { lean: `first / second`, effect: `Option.getOrElse(Rational.divide(first, second), Function.constant(Rational.fromBigInt(0n)))` } }, operate: (first, second) => Option.getOrElse(Rational.divide(first, second), Function.constant(Rational.fromBigInt(0n))) }, { primitive: { name: 'Operation.minimum', declaration: 'Min.min', title: 'Minimum', description: 'The lesser of two rational numbers, the minimum of their order.', typeParameters: [], inputs: [{ name: 'first', type: { _tag: 'Rational' } }, { name: 'second', type: { _tag: 'Rational' } }], outputs: [{ name: 'output', type: { _tag: 'Rational' } }], parameters: [], leaf: false, delay: false, source: { lean: `first ⊓ second`, effect: `Rational.min(first, second)` } }, operate: (first, second) => Rational.min(first, second) }, { primitive: { name: 'Operation.maximum', declaration: 'Max.max', title: 'Maximum', description: 'The greater of two rational numbers, the maximum of their order.', typeParameters: [], inputs: [{ name: 'first', type: { _tag: 'Rational' } }, { name: 'second', type: { _tag: 'Rational' } }], outputs: [{ name: 'output', type: { _tag: 'Rational' } }], parameters: [], leaf: false, delay: false, source: { lean: `first ⊔ second`, effect: `Rational.max(first, second)` } }, operate: (first, second) => Rational.max(first, second) }];

/** The identity of the image of the checker that the primitives go with, which the checker gives on `/design/capabilities`. */
export const image = '0123456789abcdef';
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

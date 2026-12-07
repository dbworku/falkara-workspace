module

meta import Binding.Effect.Rules
meta import Translator.Lean.Body
meta import Translator.Translate
meta import Translator.Target.Effect.Module
meta import TypeScript.Print
import Translation.Rules

import all TranslatorTest.Fixture.Organ
import all TranslatorTest.Fixture.Instances

/-!
# Body

The module defines the checks of the bodies of the functions of the theory. The organ that
transposes the tones of an organ takes its body from its definition: the structure of the organ
that the module declares by the primitive constructor of the organ, its step as a constant, and the
pair of the tone and the next state as the record that the functor of the tones names, as an
overloaded dual function whose first parameter is an organ.

## Implementation Notes

The checks compare the printed file with the text that the translator writes by
{lit}`#guard_msgs` on {lit}`#eval`, as {lit}`#guard` emits no message on success, which the linter
{option}`linter.hashCommand` of Mathlib refuses.
-/

/--
info: /** An organ that sounds a tone upon every key and moves to its next state. */
export interface Organ<in Key, out Tone, in out V> extends Clock.Clockwork<Clock.GearTrain<TonesFunctor<Tone>, Clock.DialsFunctor<Key>>, V> {
/** structure morphism of the coalgebra */
readonly str: (v: V) => (key: Key) => { readonly tone: Tone; readonly next: V };
}

/** Creates an organ from the function that gives its tone and its next state upon a key. */
export const make = <Key, Tone, V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => (key: Key) => { readonly tone: Tone; readonly next: V };
}): Organ<Key, Tone, V> => of(fields);

/** Creates a clockwork from its fields, as every other constructor of a clockwork does. */
export const of = <Key, Tone, V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => (key: Key) => { readonly tone: Tone; readonly next: V };
}): Organ<Key, Tone, V> => ({ str: fields.str, pipe: Clock.clockworkPipeMethod, [Clock.clockworkTypeId]: Clock.clockworkTypeId });

/** The organ that transposes every tone of an organ by an interval, upon the state space of the organ. */
export function transpose<Key, Tone, Transposed, V>(organ: Organ<Key, Tone, V>, interval: (tone: Tone) => Transposed): Organ<Key, Transposed, V>;
export function transpose<Tone, Transposed>(interval: (tone: Tone) => Transposed): <Key, V>(organ: Organ<Key, Tone, V>) => Organ<Key, Transposed, V>;
export function transpose<Key, Tone, Transposed, V>(
...args: readonly [Organ<Key, Tone, V>, (tone: Tone) => Transposed] | readonly [(tone: Tone) => Transposed]
): Organ<Key, Transposed, V> | ((organ: Organ<Key, Tone, V>) => Organ<Key, Transposed, V>) {
if (args.length === 1) {
const interval = args[0];
return (piped) => transpose(piped, interval);
} else {
const organ = args[0];
const interval = args[1];
return of({ str: (state: V) => {
const step = organ.str(state);
return (key: Key) => ({ tone: interval(step(key).tone), next: step(key).next });
} });
}
}

/** A music box that sounds a tone from every state and moves to its next state upon a key. */
export interface MusicBox<in Key, out Tone, in out V> extends Clock.Clockwork<Clock.GearTrain<Clock.DialsFunctor<Key>, TonesFunctor<Tone>>, V> {
/** structure morphism of the coalgebra */
readonly str: (v: V) => { readonly tone: Tone; readonly next: (key: Key) => V };
}

/** Creates a music box from the function that gives its tone and its next state upon a key. */
export const musicBox = <Key, Tone, V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => { readonly tone: Tone; readonly next: (key: Key) => V };
}): MusicBox<Key, Tone, V> => musicBoxOf(fields);

/** Creates a clockwork from its fields, as every other constructor of a clockwork does. */
export const musicBoxOf = <Key, Tone, V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => { readonly tone: Tone; readonly next: (key: Key) => V };
}): MusicBox<Key, Tone, V> => ({ str: fields.str, pipe: Clock.clockworkPipeMethod, [Clock.clockworkTypeId]: Clock.clockworkTypeId });
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  -- The organ is no module that a file writes, as it plays its tones by the first element of a
  -- stream, so the check lowers the function that transposes it alone.
  let core ← Translator.coreModuleOf `Geometry `TranslatorTest.Fixture.Organ
  let .ok body ← Translator.Lean.bodyOf (← Translator.Lean.rulesOf)
      (Translator.Target.unavailableOf Translator.Effect.rule) `Geometry ``Geometry.Organ.transpose
    | Lean.throwError "The organ that transposes an organ has no body."
  let declarations := core.declarations.filter fun
    | .function reference .. => reference.declaration == ``Geometry.Organ.transpose
    | .bundle .. => true
    | _ => false
  match Translator.Effect.lowerModule
      { theory := `TranslatorTest, mainModule := core.module, channels := false }
      { core with declarations := declarations.map fun
          | .function reference documentation typeParameters bundled monad signature _ =>
            .function reference documentation typeParameters bundled monad signature (some body)
          | declaration => declaration } with
  | .ok statements => IO.print (Translator.TypeScript.Statement.printBlock statements)
  | .error refusal => Lean.throwError refusal.render

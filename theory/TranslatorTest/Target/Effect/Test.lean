module

meta import Lean.Meta.Basic
meta import Translator.Target.Effect.Test
meta import TypeScript.Print

/-!
# Test

The module defines the checks of the tests of Effect that the specifications of the core take: a
property test that draws a system as the table of its structure, a function from a type variable
as a table that a reader reads, a stream as a prefix, skips the values that break a hypothesis,
binds a {lit}`have`, and compares two streams by a prefix as long as the stream it draws, and a test
of values without variables, in a file of tests that imports the modules of the package in the
order of their rank, while a variable that takes a name that the test calls refuses with the
reason. A law of a class of functors takes a property test of the predicate of the law at the
instance, a composite at the instances of its functors, compared at each of the three values where
its values are functions, and the instance of a functor of computations at no requirements, compared
by the results of the computations.

## Implementation Notes

The checks compare the printed tests with the text that the translator writes by
{lit}`#guard_msgs` on {lit}`#eval`, as {lit}`#guard` emits no message on success, which the linter
{option}`linter.hashCommand` of Mathlib refuses.
-/

open Translator Translator.Effect

/--
info: // A file of tests.
import { describe, expect, it } from '@effect/vitest';
import { Effect, Equal, Rational, Schema, Stream } from 'effect';

import * as Bell from '#src/Bell';
import * as Organ from '#src/Organ';

describe('Fixture/Organ', () => {
/** A schema of the table of a function from three values, its value at each of them. */
const tableOf = <Value extends Schema.Constraint>(value: Value) => Schema.Tuple([value, value, value]);

/** The tones of an organ. */
it.prop('play_eq', { organTable: tableOf(Schema.Struct({ tone: Schema.Literals([0, 1, 2]), next: tableOf(Schema.Literals([0, 1, 2])) })), state: Schema.Literals([0, 1, 2]), keys: Schema.NonEmptyArray(Schema.Literals([0, 1, 2])) }, ({ organTable, state, keys }) => {
const organ = Organ.make({ str: (v: 0 | 1 | 2) => ({ tone: organTable[v].tone, next: (key: 0 | 1 | 2) => organTable[v].next[key] }) });
if (Equal.equals(state, keys[0])) {
return;
}
const step = organ.str(state);
const actual = Effect.runSync(Stream.runCollect(Stream.take(Organ.play(organ, state, Stream.fromIterable(keys)), keys.length)));
const expected = Effect.runSync(Stream.runCollect(Stream.take(Bell.peal(step), keys.length)));
expect(actual).toHaveLength(keys.length);
expect(actual).toEqual(expected);
});

/** A value. */
it('origin', () => {
const actual = Rational.fromBigInt(0n);
const expected = Rational.fromBigInt(0n);
expect(actual).toEqual(expected);
});
});
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let organ : Core.Reference :=
    { declaration := `Organ, module := `Fixture.Organ, words := ["Organ"], takesModuleName := true }
  let play : Core.Reference :=
    { declaration := `Organ.play, module := `Fixture.Organ, words := ["play"] }
  let peal : Core.Reference :=
    { declaration := `Bell.peal, module := `Fixture.Bell, words := ["peal"] }
  let system : Core.Specification := {
    name := "play_eq"
    documentation := { text := "The tones of an organ.", addresses := [] }
    variables :=
      [.system "organ" organ "str"
          (.table ["v"] (.record [("tone", .values), ("next", .table ["key"] .values)])) false,
        .value "state" .values, .stream "keys" .values true]
    hypotheses := [{ equal := false, left := .bound "state", right := .element (.sample "keys") 0 }]
    haves := [("step", .call (.field (.bound "organ") "str") [.bound "state"])]
    left := .global play [.bound "organ", .bound "state", .bound "keys"]
    right := .global peal [.bound "step"]
    comparison := .prefix (some "keys") true }
  let value : Core.Specification := {
    name := "origin"
    documentation := { text := "A value.", addresses := [] }
    variables := []
    hypotheses := []
    haves := []
    left := .primitive .rationalLiteral [.natural 0]
    right := .primitive .rationalLiteral [.natural 0]
    comparison := .values }
  match [system, value].mapM (lowerSpecification `Fixture) with
  | .ok tests =>
    IO.print (TypeScript.Module.print (testModuleOf "A file of tests." "Fixture/Organ"
      (fun path ↦ if path == "Bell" then 0 else 1) tests))
  | .error refusal => Lean.throwError refusal.render

/--
error: A function or a binding has no body in TypeScript, as it binds a name that strict-mode JavaScript refuses there, a reserved word, `undefined`, `arguments`, `eval`, or `__proto__`, or a name that the function binds more than once or keeps for itself.
---
error: A function or a binding has no body in TypeScript, as it binds a name that strict-mode JavaScript refuses there, a reserved word, `undefined`, `arguments`, `eval`, or `__proto__`, or a name that the function binds more than once or keeps for itself.
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  for bad in ["expect", "default"] do
    let clash : Core.Specification := {
      name := "bad_eq", documentation := { text := "A clash.", addresses := [] }
      variables := [.value bad .values], hypotheses := [], haves := []
      left := .bound bad, right := .bound bad, comparison := .values }
    match lowerSpecification `Fixture clash with
    | .ok _ => pure ()
    | .error refusal => Lean.logError refusal.render

/--
info: // A file of tests.
import { describe, expect, it } from '@effect/vitest';
import { Effect, Equal, Schema } from 'effect';

import * as Gear from '#src/Gear';
import * as Wheel from '#src/Wheel';
import * as Chime from '#src/Chime';

describe('Fixture/Gear', () => {
/** A schema of the table of a function from three values, its value at each of them. */
const tableOf = <Value extends Schema.Constraint>(value: Value) => Schema.Tuple([value, value, value]);

/** A gear preserves composition. */
it.prop('Gear.train.map_comp', { f: tableOf(Schema.Literals([0, 1, 2])), g: tableOf(Schema.Literals([0, 1, 2])), value: tableOf(Schema.Struct({ tone: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) })) }, ({ f, g, value }) => {
expect(Gear.axioms(Gear.train(Wheel.gear<0 | 1 | 2>(), Wheel.gear<0 | 1 | 2>()), (self, that) => ([0, 1, 2] as const).every((setting) => Equal.equals(self(setting), that(setting)))).map_comp((x: 0 | 1 | 2) => f[x], (y: 0 | 1 | 2) => g[y], (setting: 0 | 1 | 2) => value[setting])).toBe(true);
});

/** A gear preserves identity morphisms. */
it.prop('Chime.gear.map_id', { value: Schema.Result(Schema.Literals([0, 1, 2]), Schema.Literals([0, 1, 2])) }, ({ value }) => {
expect(Gear.axioms(Chime.gear<0 | 1 | 2, never>(), (self, that) => Equal.equals(Effect.runSync(Effect.result(self)), Effect.runSync(Effect.result(that)))).map_id(Effect.fromResult(value))).toBe(true);
});
});
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let gear : Core.Reference :=
    { declaration := `Gear, module := `Fixture.Gear, words := ["Gear"], takesModuleName := true }
  let train : Core.Reference :=
    { declaration := `Gear.train, module := `Fixture.Gear, words := ["train"] }
  let wheel : Core.Reference :=
    { declaration := `wheel, module := `Fixture.Wheel, words := ["Wheel"],
      takesModuleName := true }
  let chime : Core.Reference :=
    { declaration := `chime, module := `Fixture.Chime, words := ["Chime"], takesModuleName := true }
  let composite : Core.InstanceLaw := {
    documentation := { text := "A gear preserves composition.", addresses := [] }
    «instance» := .mk train [] [.mk wheel [.values] [], .mk wheel [.values] []]
    law := "map_comp"
    morphisms := [("f", .table ["x"] .values), ("g", .table ["y"] .values)]
    value := .table ["setting"] (.record [("tone", .values), ("next", .values)]) }
  let effect : Core.InstanceLaw := {
    documentation := { text := "A gear preserves identity morphisms.", addresses := [] }
    «instance» := .mk chime [.values, .requirements] []
    law := "map_id"
    morphisms := []
    value := .computation .values .values }
  IO.print (TypeScript.Module.print (testModuleOf "A file of tests." "Fixture/Gear"
    (fun path ↦ if path == "Gear" then 0 else 1)
    ([composite, effect].map (lowerInstanceLaw `Fixture gear))))

/--
info: tableOf(tableOf(Schema.Literals([0, 1, 2])))
(left: 0 | 1 | 2, right: 0 | 1 | 2) => combine[left][right]
([0, 1, 2] as const).every((left) => ([0, 1, 2] as const).every((right) => Equal.equals(self(left, right), that(left, right))))
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let table := Core.Draw.table ["left", "right"] .values
  IO.print ("\n".intercalate ([schemaOf `Fixture table,
    (readerOf table (.identifier "combine")).getD (.identifier "combine"),
    comparisonOf table (.identifier "self") (.identifier "that")].map (·.print)))

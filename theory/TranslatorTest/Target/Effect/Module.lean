module

meta import Translator.Target.Effect.Module
meta import TypeScript.Print

/-!
# Module

The module defines the checks of the declarations of a module of the core: a function and an
instance without a body take no declaration, a function with a body takes its implementation alone,
of the type that its arrow function gives, and of its two signatures where a pipe applies it, and a
body that names fewer parameters than the signature refuses.

## Implementation Notes

The checks compare the printed declarations with the text that the translator writes by
{lit}`#guard_msgs` on {lit}`#eval`, as {lit}`#guard` emits no message on success, which the linter
{option}`linter.hashCommand` of Mathlib refuses.
-/

open Translator Translator.Effect

/-- info: 0 -/
#guard_msgs in
#eval
  let context : Context := { theory := `Fixture, mainModule := `Fixture.Chime, channels := false }
  let documentation := fun (text : String) ↦ ({ text, addresses := [] } : Core.Documentation)
  let chime : Core.Reference :=
    { declaration := `Chime, module := `Fixture.Chime, words := ["Chime"], takesModuleName := true }
  let module : Core.Module Core.TypeTerm Core.Argument Core.Schema := {
    module := `Fixture.Chime
    declarations :=
      [.instance chime (documentation "The instance of the functor of the chimes.")
          [{ name := "B", kind := .type, default := none },
            { name := "F", kind := .functor, default := none }] none,
        .function { declaration := `Chime.next, module := `Fixture.Chime, words := ["Next"] }
          (documentation "Gives the next state of a chime.") [] [] none
          (.function [] [.mk "state" .rational] .rational) none]
    functorClass :=
      some { declaration := `Functor, module := `Fixture.Functor, words := ["Functor"] } }
  match lowerModule context module with
  | .ok statements => IO.print statements.length
  | .error _ => IO.print "refused"

/-- info: refused -/
#guard_msgs in
#eval
  let context : Context := { theory := `Fixture, mainModule := `Fixture.Chime, channels := false }
  let documentation := { text := "Gives the next state of a chime.", addresses := [] }
  let module : Core.Module Core.TypeTerm Core.Argument Core.Schema := {
    module := `Fixture.Chime
    declarations :=
      [.function { declaration := `Chime.next, module := `Fixture.Chime, words := ["Next"] }
          documentation [] [] none (.function [] [.mk "state" .rational] .rational)
          (some { parameters := [], term := .bound "state" })]
    functorClass := none }
  match lowerModule context module with
  | .ok statements => IO.print (TypeScript.Statement.printBlock statements)
  | .error _ => IO.print "refused"

/--
info: /** Gives the next state of a chime. */
export const next = (
state: Rational.Rational,
): Rational.Rational => state;

/** Rings a chime a count of times. */
export function ring(chime: Chime, count: Rational.Rational): Chime;
export function ring(count: Rational.Rational): (chime: Chime) => Chime;
export function ring(
...args: readonly [Chime, Rational.Rational] | readonly [Rational.Rational]
): Chime | ((chime: Chime) => Chime) {
if (args.length === 1) {
const count = args[0];
return (piped) => ring(piped, count);
} else {
const chime = args[0];
const count = args[1];
return chime;
}
}
-/
#guard_msgs in
#eval
  let context : Context := { theory := `Fixture, mainModule := `Fixture.Chime, channels := false }
  let chime : Core.TypeTerm :=
    .named { declaration := `Chime, module := `Fixture.Chime, words := ["Chime"] } [] []
  let module : Core.Module Core.TypeTerm Core.Argument Core.Schema := {
    module := `Fixture.Chime
    declarations :=
      [.function { declaration := `Chime.next, module := `Fixture.Chime, words := ["Next"] }
          { text := "Gives the next state of a chime.", addresses := [] } [] [] none
          (.function [] [.mk "state" .rational] .rational)
          (some { parameters := ["state"], term := .bound "state" }),
        .function { declaration := `Chime.ring, module := `Fixture.Chime, words := ["Ring"] }
          { text := "Rings a chime a count of times.", addresses := [] } [] [] none
          (.function [] [.mk "chime" chime, .mk "count" .rational] chime)
          (some { parameters := ["chime", "count"], term := .bound "chime" })]
    functorClass := none }
  match lowerModule context module with
  | .ok statements => IO.print (TypeScript.Statement.printBlock statements)
  | .error _ => IO.print "refused"

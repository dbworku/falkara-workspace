module

meta import Translator.Target.Effect.Contract
meta import Translator.Target.Effect.Module
meta import Translator.Target.TypeScript.Print

/-!
# Module

The module defines the checks of the declarations of a module of the core: a module with a function
and an instance takes the declaration of the function and the contract after it, which names the
function and then the instance under the name of the class of functors, as the functor takes the
name of its module, and the check of the module of the package, while a module without a function
and an instance takes no contract. A function with a body takes its implementation after its
signature and leaves the contract, so a module whose one function has a body takes no contract,
and a body that names fewer parameters than the signature refuses. A module that the package keeps
whole gives a function its implementation alone, of the type that its arrow function gives, and of
its two signatures where a pipe applies it, and takes no contract.

## Implementation Notes

The checks compare the printed declarations with the text that the translator writes by
`#guard_msgs` on `#eval`, as `#guard` emits no message on success, which the linter
`linter.hashCommand` of Mathlib refuses.
-/

open Translator Translator.Effect

/--
info: /** Gives the next state of a chime. */
export type Next = (state: Rational.Rational) => Rational.Rational;

/** A contract of the functions of the theory that the module `Chime` of the package implements. */
interface Contract {
/** Gives the next state of a chime. */
readonly next: Next;
/** The instance of the functor of the chimes. */
readonly functor: <B, F extends HKT.TypeLambda>(f: Functor.Functor<F>) => Functor.Functor<Chime<B, F>>;
}

/** A check of the module `Chime` of the package, which fails to compile where the module leaves a function of the contract out or gives the function another type. */
type _Implemented<Implementation extends Contract = typeof Module> = Implementation;
-/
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
  match lowerModule context "Chime" module false with
  | .ok statements => IO.print (TypeScript.Statement.printBlock statements)
  | .error _ => IO.print "refused"

/--
info: /** Gives the next state of a chime. */
export type Next = (state: Rational.Rational) => Rational.Rational;

/** Gives the next state of a chime. */
export const next: Next = (
state: Rational.Rational,
): Rational.Rational => state;
-/
#guard_msgs in
#eval
  let context : Context := { theory := `Fixture, mainModule := `Fixture.Chime, channels := false }
  let documentation := { text := "Gives the next state of a chime.", addresses := [] }
  let module : Core.Module Core.TypeTerm Core.Argument Core.Schema := {
    module := `Fixture.Chime
    declarations :=
      [.function { declaration := `Chime.next, module := `Fixture.Chime, words := ["Next"] }
          documentation [] [] none (.function [] [.mk "state" .rational] .rational)
          (some { parameters := ["state"], term := .bound "state" })]
    functorClass := none }
  match lowerModule context "Chime" module false with
  | .ok statements => IO.print (TypeScript.Statement.printBlock statements)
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
  match lowerModule context "Chime" module false with
  | .ok statements => IO.print (TypeScript.Statement.printBlock statements)
  | .error _ => IO.print "refused"

/--
info: /** Gives the next state of a chime. */
export const next = (
state: Rational.Rational,
): Rational.Rational => state;

/** Rings a chime a count of times. */
export const ring: { (chime: Chime, count: Rational.Rational): Chime; (count: Rational.Rational): (chime: Chime) => Chime } = Function.dual(2, (
chime: Chime,
count: Rational.Rational,
): Chime => chime);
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
  match lowerModule context "Chime" module true with
  | .ok statements => IO.print (TypeScript.Statement.printBlock statements)
  | .error _ => IO.print "refused"

/-- info: 0 -/
#guard_msgs in
#eval
  (contractOf { theory := `Fixture, mainModule := `Fixture.Shelf, channels := false } "Shelf"
    { module := `Fixture.Shelf, declarations := [], functorClass := none }).length

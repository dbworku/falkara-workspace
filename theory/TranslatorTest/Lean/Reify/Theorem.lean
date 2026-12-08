module

meta import Translator.Lean.Reify.Theorem
import Translation.Rules
import all TranslatorTest.Fixture.Point

/-!
# Theorem

The module defines the checks of the trees that the reading gives the theorems of the theory: the
data that a test draws for every variable, by the schema of a structure of data, the hypotheses, and
the way a test compares the two sides, as values, and a reason where the theorem has no equation.

## Implementation Notes

The checks compare the parts of the trees that hold no expression of Lean with their expected
values by {lit}`#guard_msgs` on {lit}`#eval`, as {lit}`#guard` emits no message on success, which
the linter {option}`linter.hashCommand` of Mathlib refuses.
-/

open Translator Translator.Lean

/--
info: ("pointAt_eq",
 [Translator.Core.Variable.value
    "first"
    (Translator.Core.Draw.schema
      { declaration := `Geometry.Coordinate,
        module := `TranslatorTest.Fixture.Coordinate,
        words := ["Coordinate"],
        takesModuleName := true }),
  Translator.Core.Variable.value
    "second"
    (Translator.Core.Draw.schema
      { declaration := `Geometry.Coordinate,
        module := `TranslatorTest.Fixture.Coordinate,
        words := ["Coordinate"],
        takesModuleName := true })],
 [true],
 Translator.Core.Comparison.values)
-/
#guard_msgs in
#eval show Lean.MetaM (String × List Core.Variable × List Bool × Core.Comparison) from do
  let spec ← reifyTheorem `Geometry ``Geometry.pointAt_eq
  return (spec.name, spec.variables, spec.hypotheses.map (·.equal), spec.comparison)

/-- error: `Type` is no equation that a test can check. -/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  discard <| reifyTheorem `Geometry ``Geometry.Point

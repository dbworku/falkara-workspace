module

meta import Translator.Target
meta import Translator.Target.TypeScript.Print

/-!
# Target

The module defines the checks of the rules of a target: a template takes the expressions of the
arguments of an application at its holes and refuses where it names an argument that the
application does not give, merges a function that gives a function into one function of both
parameters and refuses any other argument there, the reason of a primitive that the target does
not implement is read from its rule, and the audit refuses an assumption without a vector and an
expression of a template that names a variable it does not bind, never a structural rule, a
verified assumption, or an expression that binds every variable it names.

## Implementation Notes

The checks compare the expressions and the refusals with their expected values by `#guard_msgs` on
`#eval`, as `#guard` emits no message on success, which the linter `linter.hashCommand` of Mathlib
refuses.
-/

open Translator Translator.Target

/-- info: [some "Rational.sum(x, [y])", none] -/
#guard_msgs in
#eval
  let template := Template.call (.symbol (.effect "Rational" "sum"))
    [.argument 0, .array [.argument 1]]
  [(template.instantiate "sum" [.identifier "x", .identifier "y"]).toOption.map (·.print),
    (template.instantiate "sum" [.identifier "x"]).toOption.map (·.print)]

/-- info: [some "Stream.scan((total, number) => total)", none] -/
#guard_msgs in
#eval
  let template := Template.call (.symbol (.effect "Stream" "scan")) [.uncurried 0]
  let curried := TypeScript.Expression.arrow [] [.mk (.identifier "total") none] .inline none
    (.expression (.arrow [] [.mk (.identifier "number") none] .inline none
      (.expression (.identifier "total"))))
  [(template.instantiate "scan" [curried]).toOption.map (·.print),
    (template.instantiate "scan" [.identifier "step"]).toOption.map (·.print)]

/--
error: The rule of the target for `rationalNegate` holds an expression that names a variable it does not bind.
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let rule : Falkara.Translation.Primitive → Rule := fun
    | .rationalNegate => .implemented
        (.closed (.arrow [] [.mk (.identifier "value") none] .inline none
          (.expression (.identifier "other"))))
        .structural
    | .rationalAdd => .implemented
        (.closed (.arrow [] [.mk (.array [.identifier "first", .identifier "second"]) none]
          .inline none (.expression (.array [.identifier "second", .identifier "first"]))))
        .structural
    | _ => .implemented (.argument 0) .structural
  (audit rule fun _ ↦ true).forM fun refusal ↦ Lean.logError refusal.render

/--
error: The rule of the target for `rationalAdd` assumes that the sum is the sum, and no vector checks it.
---
info: [none, some "a sum of two values is out of reach"]
-/
#guard_msgs in
#eval show Lean.MetaM (List (Option String)) from do
  let rule : Falkara.Translation.Primitive → Rule := fun
    | .rationalAdd => .implemented (.argument 0) (.assumption "the sum is the sum")
    | .rationalSubtract => .implemented (.argument 0) (.assumption "the difference is the difference")
    | .rationalMultiply => .unavailable "a sum of two values is out of reach"
    | _ => .implemented (.argument 0) .structural
  (audit rule (· == .rationalSubtract)).forM fun refusal ↦ Lean.logError refusal.render
  return [unavailableOf rule .rationalAdd, unavailableOf rule .rationalMultiply]

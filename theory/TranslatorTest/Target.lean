module

meta import Lean.Meta.Basic
meta import Translator.Target

/-!
# Target

The module defines the checks of the rules of a target: the reason of a primitive that the target
does not implement is read from its rule, and the audit refuses an assumption without a vector, an
expression of a template that names a variable it does not bind, and an exported function without a
vector, never a structural rule, a verified assumption, an expression that binds every variable it
names, or a function with a vector.

## Implementation Notes

The checks compare the reasons and the refusals with their expected values by {lit}`#guard_msgs`
on {lit}`#eval`, as {lit}`#guard` emits no message on success, which the linter
{option}`linter.hashCommand` of Mathlib refuses.
-/

open Translator Translator.Target

/--
error: The rule of the target for `rationalNegate` holds an expression that names a variable it does not bind.
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let rule : Core.Primitive → Rule := fun
    | .rationalNegate => .implemented
        (.closed (.arrow [] [.mk (.identifier "value") none] .inline none
          (.expression (.identifier "other"))))
        .structural
    | .rationalAdd => .implemented
        (.closed (.arrow [] [.mk (.array [.identifier "first", .identifier "second"]) none]
          .inline none (.expression (.array [.identifier "second", .identifier "first"]))))
        .structural
    | _ => .implemented (.argument 0) .structural
  (audit rule (fun _ ↦ true) [] fun _ ↦ true).forM fun refusal ↦ Lean.logError refusal.render

/--
error: The rule of the target for `rationalAdd` assumes that the sum is the sum, and no vector checks it.
---
info: [none, some "a sum of two values is out of reach"]
-/
#guard_msgs in
#eval show Lean.MetaM (List (Option String)) from do
  let rule : Core.Primitive → Rule := fun
    | .rationalAdd => .implemented (.argument 0) (.assumption "the sum is the sum")
    | .rationalSubtract => .implemented (.argument 0) (.assumption "the difference is the difference")
    | .rationalMultiply => .unavailable "a sum of two values is out of reach"
    | _ => .implemented (.argument 0) .structural
  (audit rule (· == .rationalSubtract) [] fun _ ↦ true).forM fun refusal ↦
    Lean.logError refusal.render
  return [unavailableOf rule .rationalAdd, unavailableOf rule .rationalMultiply]

/--
error: The binding exports the function `Point.translate`, and no vector checks it, so the function that a target writes from its definition is checked at no value.
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  (audit (fun _ ↦ .implemented (.argument 0) .structural) (fun _ ↦ true)
      [`Point.translate, `Point.scale] (· == `Point.scale)).forM fun refusal ↦
    Lean.logError refusal.render

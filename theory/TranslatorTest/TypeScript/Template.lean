module

meta import TypeScript.Print
meta import TypeScript.Template

/-!
# Template

The module defines the checks of the templates of TypeScript: a template takes the expressions of
the arguments at its holes and fails where it names an argument that the arguments do not give, and
an expression is closed where it binds every variable it names and open where it names a variable it
does not bind.

## Implementation Notes

The checks compare the expressions and the failures with their expected values by
{lit}`#guard_msgs` on {lit}`#eval`, as {lit}`#guard` emits no message on success, which the linter
{option}`linter.hashCommand` of Mathlib refuses.
-/

open Translator.TypeScript

/--
info: [Except.ok "Rational.sum(x, [y])",
 Except.error (Translator.TypeScript.Template.Failure.missingArgument),
 Except.ok "Rational.sum($0, [$1])"]
-/
#guard_msgs in
#eval
  let template := Template.call (.symbol (.effect "Rational" "sum"))
    [.argument 0, .array [.argument 1]]
  [(template.instantiate [.identifier "x", .identifier "y"]).map (·.print),
    (template.instantiate [.identifier "x"]).map (·.print),
    Except.ok template.holes.print]

/-- info: [true, false, true, false] -/
#guard_msgs in
#eval
  let swap := Expression.arrow [] [.mk (.array [.identifier "first", .identifier "second"]) none]
    .inline none (.expression (.array [.identifier "second", .identifier "first"]))
  let other := Expression.arrow [] [.mk (.identifier "value") none] .inline none
    (.expression (.identifier "other"))
  let branch (closed : Bool) := Expression.arrow [] [.mk (.identifier "flag") none] .inline none
    (.block [.ifElse (.identifier "flag")
      [.constant none false "x" none (.literal (.number 1)), .return (.identifier "x")]
      [.returnWhen (.identifier "flag") (.identifier (if closed then "flag" else "free"))]])
  [swap.isClosed [] 64, other.isClosed [] 64, (branch true).isClosed [] 64,
    (branch false).isClosed [] 64]

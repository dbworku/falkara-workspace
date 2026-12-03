module

meta import TypeScript.Print
meta import TypeScript.Template

/-!
# Template

The module defines the checks of the templates of TypeScript: a template takes the expressions of
the arguments at its holes and fails where it names an argument that the arguments do not give,
merges a function that gives a function into one function of both parameters and fails with the
index of any other argument there, and an expression is closed where it binds every variable it
names and open where it names a variable it does not bind.

## Implementation Notes

The checks compare the expressions and the failures with their expected values by
{lit}`#guard_msgs` on {lit}`#eval`, as {lit}`#guard` emits no message on success, which the linter
{option}`linter.hashCommand` of Mathlib refuses.
-/

open Translator.TypeScript

/--
info: [Except.ok "Rational.sum(x, [y])", Except.error (Translator.TypeScript.Template.Failure.missingArgument)]
-/
#guard_msgs in
#eval
  let template := Template.call (.symbol (.effect "Rational" "sum"))
    [.argument 0, .array [.argument 1]]
  [(template.instantiate [.identifier "x", .identifier "y"]).map (·.print),
    (template.instantiate [.identifier "x"]).map (·.print)]

/--
info: [Except.ok "Stream.scan((total, number) => total)",
 Except.error (Translator.TypeScript.Template.Failure.uncurriedArgument 0)]
-/
#guard_msgs in
#eval
  let template := Template.call (.symbol (.effect "Stream" "scan")) [.uncurried 0]
  let curried := Expression.arrow [] [.mk (.identifier "total") none] .inline none
    (.expression (.arrow [] [.mk (.identifier "number") none] .inline none
      (.expression (.identifier "total"))))
  [(template.instantiate [curried]).map (·.print),
    (template.instantiate [.identifier "step"]).map (·.print)]

/-- info: [true, false] -/
#guard_msgs in
#eval
  let swap := Expression.arrow [] [.mk (.array [.identifier "first", .identifier "second"]) none]
    .inline none (.expression (.array [.identifier "second", .identifier "first"]))
  let other := Expression.arrow [] [.mk (.identifier "value") none] .inline none
    (.expression (.identifier "other"))
  [isClosed [] 64 swap, isClosed [] 64 other]

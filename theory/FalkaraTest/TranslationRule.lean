module

meta import Falkara.Translation
import Falkara.Translation.Rules
import Falkara.TranslationRule

/-!
# Translation Rule

The module defines the checks of the commands `translation_rule`, `translation_vector`,
`translation_sample`, and `translation_value`. The
command records a rule with its constant, as Lean resolves it, its number of arguments, where it
holds, at every first argument, at one that a constant names, or at one that is a parameter, and
its action, a former, a structural part, a primitive, an erasure, or a check, and a rule at one
domain comes
before a rule at every first argument. It refuses a name that names no constant, a number of
arguments beyond the binders of the type of the constant, an erasure beyond the arguments, a word
that names no former, and a second rule of one constant at one number of arguments and one domain.
The command `translation_vector` records a vector of a primitive. The command `translation_sample`
records the sample of a constant, and refuses a sample that is no definition or whose value applies
another constant, and a second sample of one constant. The command `translation_value`
records the equation of a closed declaration, and refuses a declaration that is no theorem, a
theorem that is no equality of the declaration and a closed term, and a second equation of one
declaration. The list of the rules gives the
sum of two rational numbers its primitive at `Rat` alone, and the map of a monad at a parameter and
at the model of Effect alone, never at the options.

## Implementation Notes

The checks compare the records with their expected values by `#guard_msgs` on `#eval`, as `#guard`
emits no message on success, which the linter `linter.hashCommand` of Mathlib refuses.
-/

public section

namespace Checks

/-- The constant that the checks give rules. -/
def scale (factor : Nat) (value : Nat) : Nat :=
  factor * value

/-- The closed declaration that the checks give as a vector. -/
def doubledThree : Nat :=
  scale 2 3

/-- The value of the closed declaration of the checks is 6. -/
theorem doubledThree_eq : doubledThree = 6 := by
  decide

/-- The value of the closed declaration of the checks is positive. -/
theorem doubledThree_pos : 0 < doubledThree := by
  decide

/-- The declaration that applies the constant of the checks, which the checks give as its sample. -/
def doubled (value : Nat) : Nat :=
  scale 2 value

/-- The declaration that applies another constant than that of the checks. -/
def successor (value : Nat) : Nat :=
  value + 1

end Checks

translation_rule Checks.scale 2 primitive rationalMultiply
translation_rule Checks.scale 2 at Nat erase 1
translation_rule Checks.scale 2 at parameter erase 0
translation_rule Checks.scale 1 structural pair
translation_vector rationalMultiply Checks.doubledThree
translation_value Checks.doubledThree Checks.doubledThree_eq
translation_sample Checks.scale Checks.doubled
translation_rule Checks.successor 1 check

/-- info: some (Falkara.Translation.Action.check) -/
#guard_msgs in
#eval show Lean.CoreM (Option Falkara.Translation.Action) from do
  return (Falkara.Translation.ruleOf? (Falkara.Translation.rulesOf (← Lean.getEnv))
    ``Checks.successor 1 .every).map (·.action)

/-- info: [some `Checks.doubled, none] -/
#guard_msgs in
#eval show Lean.CoreM (List (Option Lean.Name)) from do
  return [Falkara.Translation.instanceSampleOf? (← Lean.getEnv) ``Checks.scale,
    Falkara.Translation.instanceSampleOf? (← Lean.getEnv) ``Checks.doubled]

/-- error: `Checks.doubledThree_eq` is no definition. -/
#guard_msgs in
translation_sample Checks.successor Checks.doubledThree_eq

/--
error: `Checks.successor` is no sample of `Checks.scale`, as its value applies another functor.
-/
#guard_msgs in
translation_sample Checks.scale Checks.successor

/-- error: `Checks.scale` has a sample already. -/
#guard_msgs in
translation_sample Checks.scale Checks.doubled

/-- info: [some `Checks.doubledThree_eq, none] -/
#guard_msgs in
#eval show Lean.CoreM (List (Option Lean.Name)) from do
  return [Falkara.Translation.valueEquationOf? (← Lean.getEnv) ``Checks.doubledThree,
    Falkara.Translation.valueEquationOf? (← Lean.getEnv) ``Checks.scale]

/-- error: `Checks.scale` is no theorem. -/
#guard_msgs in
translation_value Checks.scale Checks.scale

/--
error: `Checks.doubledThree_pos` states no value of `Checks.doubledThree`, as it is no equality of `Checks.doubledThree` and a closed term.
-/
#guard_msgs in
translation_value Checks.doubledThree Checks.doubledThree_pos

/-- error: `Checks.doubledThree` has an equation of its value already. -/
#guard_msgs in
translation_value Checks.doubledThree Checks.doubledThree_eq

/--
info: [{ constant := `Checks.scale,
   arity := 2,
   domain := Falkara.Translation.Domain.every,
   action := Falkara.Translation.Action.primitive (Falkara.Translation.Primitive.rationalMultiply) },
 { constant := `Checks.scale,
   arity := 2,
   domain := Falkara.Translation.Domain.constant `Nat,
   action := Falkara.Translation.Action.erase 1 },
 { constant := `Checks.scale,
   arity := 2,
   domain := Falkara.Translation.Domain.parameter,
   action := Falkara.Translation.Action.erase 0 },
 { constant := `Checks.scale,
   arity := 1,
   domain := Falkara.Translation.Domain.every,
   action := Falkara.Translation.Action.structural (Falkara.Translation.Structural.pair) }]
-/
#guard_msgs in
#eval show Lean.CoreM (List Falkara.Translation.Rule) from do
  return (Falkara.Translation.rulesOf (← Lean.getEnv)).filter (·.constant == ``Checks.scale)

/--
info: [some (Falkara.Translation.Action.erase 1),
 some (Falkara.Translation.Action.erase 0),
 some (Falkara.Translation.Action.primitive (Falkara.Translation.Primitive.rationalMultiply))]
-/
#guard_msgs in
#eval show Lean.CoreM (List (Option Falkara.Translation.Action)) from do
  let rules := Falkara.Translation.rulesOf (← Lean.getEnv)
  return [(Falkara.Translation.ruleOf? rules ``Checks.scale 2 (.constant ``Nat)).map (·.action),
    (Falkara.Translation.ruleOf? rules ``Checks.scale 2 .parameter).map (·.action),
    (Falkara.Translation.ruleOf? rules ``Checks.scale 2 (.constant ``Int)).map (·.action)]

/-- info: [{ primitive := Falkara.Translation.Primitive.rationalMultiply, declaration := `Checks.doubledThree }] -/
#guard_msgs in
#eval show Lean.CoreM (List Falkara.Translation.Vector) from do
  return Falkara.Translation.vectorsOf (← Lean.getEnv) .rationalMultiply

/--
info: [some (Falkara.Translation.Action.primitive (Falkara.Translation.Primitive.rationalAdd)), none]
-/
#guard_msgs in
#eval show Lean.CoreM (List (Option Falkara.Translation.Action)) from do
  let rules := Falkara.Translation.rulesOf (← Lean.getEnv)
  return [(Falkara.Translation.ruleOf? rules ``HAdd.hAdd 6 (.constant ``Rat)).map (·.action),
    (Falkara.Translation.ruleOf? rules ``HAdd.hAdd 6 (.constant ``Nat)).map (·.action)]

/--
info: [some (Falkara.Translation.Action.primitive (Falkara.Translation.Primitive.monadMap)),
 some (Falkara.Translation.Action.primitive (Falkara.Translation.Primitive.monadMap)),
 none]
-/
#guard_msgs in
#eval show Lean.CoreM (List (Option Falkara.Translation.Action)) from do
  let rules := Falkara.Translation.rulesOf (← Lean.getEnv)
  return [(Falkara.Translation.ruleOf? rules ``Functor.map 6 .parameter).map (·.action),
    (Falkara.Translation.ruleOf? rules ``Functor.map 6 (.constant ``ReaderT)).map (·.action),
    (Falkara.Translation.ruleOf? rules ``Functor.map 6 (.constant ``Option)).map (·.action)]

/-- error: Unknown constant `Checks.scal` -/
#guard_msgs in
translation_rule Checks.scal 2 primitive rationalMultiply

/-- error: `Checks.scale` takes at most 2 arguments, as its type binds no more. -/
#guard_msgs in
translation_rule Checks.scale 3 primitive rationalMultiply

/--
error: An erasure keeps one of the 2 arguments of the application, so its index lies below 2.
-/
#guard_msgs in
translation_rule Checks.scale 2 at Int erase 2

/--
error: `rationals` is no former, as the formers are `rational`, `string`, `boolean`, `unit`, `option`, `array`, `stream`, `sequence`, `product`, `sum`, `reader`, `except`, `identity`, `monadicStream`, `resumption`, `monadicResumption`.
-/
#guard_msgs in
translation_rule Checks.scale 0 type rationals

/-- error: `Checks.scale` has a rule at 2 arguments already. -/
#guard_msgs in
translation_rule Checks.scale 2 primitive rationalAdd

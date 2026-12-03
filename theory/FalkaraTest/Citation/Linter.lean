module

meta import Citation.Linter
import Citation.Counterpart

/-!
# Linter

The module defines the checks of the linter {lit}`counterpart`. The linter refuses a definition of a
module in its scope that neither cites the item of a work that it states nor gives the reason it
states none, and passes a definition that gives the reason, a field of a structure that gives it, a
theorem, and a definition of a module outside its scope. The checks give the linter a scope of
their own, every module whose name starts with {lit}`FalkaraTest`, and the scope of the theory,
which their module lies outside.
-/

public section

/-- The definition that the checks lint, which neither cites an item nor gives a reason. -/
def uncitedDefinition : Nat := 0

/-- The definition that the checks lint, which gives the reason it states no item. -/
@[counterpart none "a construction of the checks"]
def ownDefinition : Nat := 0

/-- The structure that the checks lint, which gives the reason it states no item for its field as
well. -/
@[counterpart none "a construction of the checks"]
structure OwnStructure where
  /-- The value of the structure. -/
  value : Nat

/-- The theorem that the checks lint, which cites nothing. -/
theorem uncitedTheorem : 0 + 0 = (0 : Nat) :=
  rfl

/--
info: [some
    "definition missing a counterpart: it takes `@[counterpart <work> <label>]` with the item of a work that it states, or `@[counterpart none \"<reason>\"]` with the reason it states none",
  none, none, none, none]
-/
#guard_msgs in
#eval show Lean.MetaM (List (Option String)) from do
  [``uncitedDefinition, ``ownDefinition, ``OwnStructure, ``OwnStructure.value,
      ``uncitedTheorem].mapM fun declaration ↦ do
    match ← (Citation.Linter.counterpart (Lean.Name.isPrefixOf `FalkaraTest)).test
        declaration with
    | some message => return some (← message.toString)
    | none => return none

/-- info: none -/
#guard_msgs in
#eval show Lean.MetaM (Option String) from do
  match ← (Citation.Linter.counterpart (Lean.Name.isPrefixOf `Falkara)).test
      ``uncitedDefinition with
  | some message => return some (← message.toString)
  | none => return none

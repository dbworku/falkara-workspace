module

public import Citation.Citation

meta import Citation.Citation
import Citation.Counterpart

/-!
# Counterpart

The module defines the checks of the attribute `counterpart`. The attribute records the item of a
work that a declaration states, looking the work up in the namespace `Falkara.References` and
keeping the label of the item as the citation writes it or, where the label names a declaration of
Lean, as its full name, and the item that a field states, of the work of the declaration unless
the clause of the field names another. It refuses a name that names no declaration, as the label
or as the work, a declaration that is no work, a second citation of one declaration, a declaration
of another module, an attribute that cites nothing, a clause of no field, a clause of a field that
names no work where the declaration cites none, and two clauses of one field. The checks cite works
of their own, so they hold for the works of every theory.
-/

public section

open Falkara

namespace Falkara.References

/-- The work that the checks cite. -/
def Checks.work : Citation.Work where
  author := "Falkara"
  title := "The Work of the Checks"
  year := 2026

/-- The table that the checks cite beside the work. -/
def Checks.table : Citation.Work where
  author := "Falkara"
  title := "The Table of the Checks"
  year := 2026

end Falkara.References

/-- The declaration that the checks cite an item of a work for. -/
@[counterpart Checks.work "Section 1"]
def citedDeclaration : ℕ := 0

/-- info: some { label := "Section 1", work := `Falkara.References.Checks.work } -/
#guard_msgs in
#eval show Lean.CoreM (Option Citation.Item) from do
  return Citation.citationOf? (← Lean.getEnv) ``citedDeclaration

/-- error: `citedDeclaration` cites an item already. -/
#guard_msgs in
attribute [counterpart Checks.work "Section 2"] citedDeclaration

/-- error: `Nat.succ` lies in another module, which alone cites it. -/
#guard_msgs in
attribute [counterpart Checks.work "Section 1"] Nat.succ

/-- The declaration that the checks cite by the name of a declaration of Lean. -/
@[counterpart Checks.work Nat.succ]
def declarationCitingAName : ℕ := 0

/-- info: some { label := "Nat.succ", work := `Falkara.References.Checks.work } -/
#guard_msgs in
#eval show Lean.CoreM (Option Citation.Item) from do
  return Citation.citationOf? (← Lean.getEnv) ``declarationCitingAName

/-- The declaration that the checks cite a work for that the theory never declares. -/
def declarationCitingAnUnknownWork : ℕ := 0

/-- error: Unknown constant `Nat.succc` -/
#guard_msgs in
attribute [counterpart Checks.work Nat.succc] declarationCitingAnUnknownWork

/-- error: Unknown constant `Falkara.References.Checks.wrok` -/
#guard_msgs in
attribute [counterpart Checks.wrok "Section 1"] declarationCitingAnUnknownWork

namespace Falkara.References

/-- The declaration among the works that is no work. -/
def Checks.number : ℕ := 0

end Falkara.References

/-- The declaration that the checks cite a declaration for that is no work. -/
def declarationCitingANumber : ℕ := 0

/-- error: `Falkara.References.Checks.number` is no declaration of a work, as its type is `ℕ` rather than `Citation.Work`. -/
#guard_msgs in
attribute [counterpart Checks.number "Section 1"] declarationCitingANumber

/-- error: A counterpart takes at least one of the item of a work that the declaration states and the items that its fields state. -/
#guard_msgs in
attribute [counterpart] declarationCitingANumber

/-- The structure whose fields the checks cite, the first of the work of the structure and the
second of the table. -/
@[counterpart Checks.work "Section 2"
  (first := "Section 2.1")
  (second := Checks.table "Column 1")]
structure Pair where
  /-- The first value of the pair. -/
  first : ℕ
  /-- The second value of the pair. -/
  second : ℕ

/--
info: (some { label := "Section 2.1", work := `Falkara.References.Checks.work },
 some { label := "Column 1", work := `Falkara.References.Checks.table })
-/
#guard_msgs in
#eval show Lean.CoreM (Option Citation.Item × Option Citation.Item) from do
  let environment ← Lean.getEnv
  return (Citation.citationOf? environment ``Pair.first,
    Citation.citationOf? environment ``Pair.second)

/-- The structure whose clauses the checks refuse. -/
structure Single where
  /-- The value of the structure. -/
  value : ℕ

/-- error: `other` is no field of `Single`. -/
#guard_msgs in
attribute [counterpart Checks.work "Section 3" (other := "Section 3.1")] Single

/-- error: `value` is no field of `citedDeclaration`. -/
#guard_msgs in
attribute [counterpart (value := Checks.work "Section 1.1")] citedDeclaration

/-- error: The clause of `value` takes the work of its item, as the declaration cites none. -/
#guard_msgs in
attribute [counterpart (value := "Section 3.1")] Single

/-- error: A field takes one clause alone. -/
#guard_msgs in
attribute [counterpart Checks.work "Section 3"
  (value := "Section 3.1")
  (value := "Section 3.2")] Single

/-- The structure whose field the checks cite by the name of a declaration of Lean, of the work of
the structure. -/
@[counterpart Checks.work "Section 5"
  (value := Nat.succ)]
structure Named where
  /-- The value of the structure. -/
  value : ℕ

/-- info: some { label := "Nat.succ", work := `Falkara.References.Checks.work } -/
#guard_msgs in
#eval show Lean.CoreM (Option Citation.Item) from do
  return Citation.citationOf? (← Lean.getEnv) ``Named.value

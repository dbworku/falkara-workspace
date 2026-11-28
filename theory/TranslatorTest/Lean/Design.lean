module

meta import Translator.Lean.Design

/-!
# Design

The module defines the checks of the order and the names that the elaboration gives the boxes of a
design: a box follows every box wired into it and keeps the order of the design otherwise, the boxes
on a cycle of wires and after one take no place, and the id of a box gives its name in camel case
where the name is an identifier of TypeScript and no reserved word.

## Implementation Notes

The checks compare the order and the names with the text that they print by `#guard_msgs` on
`#eval`, as `#guard` emits no message on success, which the linter `linter.hashCommand` of Mathlib
refuses.
-/

/--
info: placed: box-1, box-2, box-3; on or after a cycle: none
placed: box-1; on or after a cycle: box-2, box-3, box-4
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let boxOf := fun (id : String) ↦
    ({ id, primitive := "", parameters := [] } : Translator.Design.Box)
  let wireOf := fun (source target : String) ↦ ({
    «from» := { box := source, port := "machine" }
    to := { box := target, port := "machine" } } : Translator.Design.Wire)
  [({ name := "Ordered", boxes := ["box-3", "box-1", "box-2"].map boxOf,
      wires := [wireOf "box-2" "box-3", wireOf "box-1" "box-2"] } : Translator.Design),
    { name := "Cyclic", boxes := ["box-1", "box-2", "box-3", "box-4"].map boxOf,
      wires := [wireOf "box-2" "box-3", wireOf "box-3" "box-2", wireOf "box-3" "box-4"] }].forM
    fun design ↦ do
      let (placed, cyclic) := Translator.Lean.Design.orderOf design
      let namesOf := fun (boxes : List Translator.Design.Box) ↦
        if boxes.isEmpty then "none" else ", ".intercalate (boxes.map (·.id))
      IO.println s!"placed: {namesOf placed}; on or after a cycle: {namesOf cyclic}"

/-- info: [(some box1), (some theCounter), (some box), none, none, none] -/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.println (["box-1", "the-counter", "box", "1-box", "box 1", "new"].map
    Translator.Lean.Design.nameOf?)

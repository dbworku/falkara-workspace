/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Checker.Refusal
public import Checker.Value

import Lean.Data.Json.Parser

meta import Mathlib.Init -- shake: keep

/-!
# Read

The module defines a design of the editor, the boxes of an application, each a primitive of the
theory with the texts and the values of its parameters, and the wires between their ports, and the
reading of a design from the JSON text of its file, {lit}`<Name>.design.json`, as the editor writes
it: an object of the boxes, each with its id, its primitive, its position, its parameters, and the
values of its parameters where it has any, and of the wires, each from an output port to an input
port, each port by its box and its name. The reading refuses a text
that is no JSON or no design, and a design that the editor never makes, one that breaks an
invariant of a design: two boxes share an id, a wire joins a box that the design lacks, or two
wires enter one input port. A diagram of signals, {lit}`<Name>.wiring.json`, takes the same form.
The module defines as well the order of the boxes of a design where every box follows the boxes
wired into it.

## Implementation Notes

A box keeps no position, as Lean reads none, while the reading still requires one of numbers, so
that it reads the designs that the schema {lit}`Design` of the editor reads and no other.

The invariants of a design are data, stated once here: the reading holds the JSON of a file to
them by {lit}`Design.Invariant.holds`, and the program {lit}`design` writes from them the checks of
the schema {lit}`Design` of the editor, each with the message of its refusal, so the editor and
Lean refuse the same files for the same reasons.

The order places the boxes round after round, every box whose wires leave placed boxes alone, in the
order of the file within a round, from the boxes placed before the first round, which a diagram of
signals places as the sources of its signals, so the order is one function of the file.
-/

public section

namespace Translator

/-- A port of a box: the box by its id, and the port by the name that the primitive of the box
gives it. -/
structure Design.Port where
  /-- The id of the box that the port is on. -/
  box : String
  /-- The name of the port among the inputs or the outputs of the primitive of the box. -/
  port : String
  deriving Repr, BEq

/-- A box: a primitive of the theory placed in a design. -/
structure Design.Box where
  /-- The name that the box goes by in the design, which no other box of the design shares. -/
  id : String
  /-- The name of the primitive that the box is, as the palette lists it. -/
  primitive : String
  /-- The text of every parameter of the box, by the name of the parameter. -/
  parameters : List (String × String)
  /-- The value of every parameter of the box that takes a value in place of a text, by the name
  of the parameter. -/
  values : List (String × Value) := []
  deriving Repr, BEq

/-- A wire, from an output port of a box to an input port of another. -/
structure Design.Wire where
  /-- The output port that the wire leaves. -/
  «from» : Design.Port
  /-- The input port that the wire enters. -/
  to : Design.Port
  deriving Repr, BEq

/-- A design: the boxes of an application and the wires between them, by the name of the design,
which the name of its file gives. -/
structure Design where
  /-- The name of the design. -/
  name : String
  /-- The boxes, in the order that the design places them. -/
  boxes : List Design.Box
  /-- The wires, in the order that the design draws them. -/
  wires : List Design.Wire
  deriving Repr, BEq

/-- Gives the port that an object of JSON holds, or refuses with the reason where it holds none. -/
def Design.portOf (json : Lean.Json) : Except String Design.Port := do
  let .ok (.str box) := json.getObjVal? "box" | throw "a port takes the id of its box as a string"
  let .ok (.str port) := json.getObjVal? "port" | throw "a port takes its name as a string"
  return { box, port }

/-- Gives the box that an object of JSON holds, or refuses with the reason where it holds none. -/
def Design.boxOf (json : Lean.Json) : Except String Design.Box := do
  let .ok (.str id) := json.getObjVal? "id" | throw "a box takes its id as a string"
  let .ok (.str primitive) := json.getObjVal? "primitive"
    | throw s!"the box `{id}` takes its primitive as a string"
  let .ok (.num _) := json.getObjVal? "position" >>= (·.getObjVal? "x")
    | throw s!"the box `{id}` takes a position of numbers"
  let .ok (.num _) := json.getObjVal? "position" >>= (·.getObjVal? "y")
    | throw s!"the box `{id}` takes a position of numbers"
  let .ok (.obj parameters) := json.getObjVal? "parameters"
    | throw s!"the box `{id}` takes its parameters as an object"
  -- The values are optional, as a design of the editor that takes none writes none.
  let values ← match json.getObjVal? "values" with
    | .ok (.obj values) => values.toList.mapM fun (name, value) ↦
      return (name, ← (Value.ofJson Value.depth value).mapError
        (s!"the value of `{name}` of the box `{id}` is no value: " ++ ·))
    | .ok _ => throw s!"the box `{id}` takes its values as an object"
    | .error _ => pure []
  return { id, primitive, values, parameters := ← parameters.toList.mapM fun
    | (name, .str text) => pure (name, text)
    | (name, _) => throw s!"the parameter `{name}` of the box `{id}` takes its text as a string" }

/-- Gives the wire that an object of JSON holds, or refuses with the reason where it holds none. -/
def Design.wireOf (json : Lean.Json) : Except String Design.Wire := do
  let .ok source := json.getObjVal? "from" | throw "a wire takes the port that it leaves"
  let .ok target := json.getObjVal? "to" | throw "a wire takes the port that it enters"
  return { «from» := ← Design.portOf source, to := ← Design.portOf target }

/-- The ways that the package of a design ships, one of which its kind names: as a library that
other packages import, as an application that npm installs as a command, or as a private package
that is never published. -/
def Design.packageKinds : List String :=
  ["library", "application", "private"]

/-- Refuses with the reason where an object of JSON holds no package of a design, a name and one of
the kinds of a package, and keeps nothing of it. -/
def Design.checkPackage (json : Lean.Json) : Except String Unit := do
  let .ok (.str _) := json.getObjVal? "name" | throw "the package of the design takes its name"
  let .ok (.str kind) := json.getObjVal? "kind" | throw "the package of the design takes its kind"
  unless Design.packageKinds.contains kind do
    throw s!"the package of the design ships as no kind `{kind}`"

/-- Gives the design of a name that the JSON text of its file holds, or refuses with the reason
where the text is no JSON or no design. -/
def Design.ofJson (name text : String) : Except String Design := do
  let json ← (Lean.Json.parse text).mapError fun _ ↦ "the text is no JSON"
  let .ok (.arr boxes) := json.getObjVal? "boxes" | throw "the design takes its boxes as an array"
  let .ok (.arr wires) := json.getObjVal? "wires" | throw "the design takes its wires as an array"
  let boxes ← boxes.toList.mapM Design.boxOf
  let wires ← wires.toList.mapM Design.wireOf
  -- The package is optional, as a design whose person chose none writes none, and Lean keeps
  -- nothing of it, while the reading still requires a package that the editor could have written.
  if let .ok package := json.getObjVal? "package" then
    Design.checkPackage package
  return { name, boxes, wires }

/-- An invariant of a design that the form of its file states nothing of, by the message of the
refusal of a file that breaks it: the elements of the array at a field of the design are distinct
at the paths of a key, or the value at every path of every element of the array at a field is the
value at the path of a key of an element of the array at another field. A path names the fields
from an element down to a value. -/
inductive Design.Invariant where
  /-- No two elements of the array at a field agree at every path of a key. -/
  | distinct (field : String) (key : List (List String)) (message : String)
  /-- The value at every path of every element of the array at a field is the value at the path of
  a key of an element of the array at the target field. -/
  | joins (field : String) (paths : List (List String)) (target : String) (key : List String)
    (message : String)
  deriving Repr, BEq

/-- Gives the message of the refusal of a file that breaks an invariant. -/
def Design.Invariant.message : Design.Invariant → String
  | .distinct _ _ message | .joins _ _ _ _ message => message

/-- The invariants of a design, in the order that the reading holds a file to them: no two boxes
share an id, every wire joins boxes of the design, and no two wires enter one input port. -/
def Design.invariants : List Design.Invariant := [
  .distinct "boxes" [["id"]] "two boxes share an id, while a wire names its boxes by id",
  .joins "wires" [["from", "box"], ["to", "box"]] "boxes" ["id"]
    "a wire joins a box that the design lacks",
  .distinct "wires" [["to", "box"], ["to", "port"]]
    "two wires enter one input port, while an input takes one value"]

/-- Tells whether an object of JSON holds an invariant, its arrays read as empty where it holds
none, and a path of an element read as none where the element holds no value there. -/
def Design.Invariant.holds (json : Lean.Json) (invariant : Design.Invariant) : Bool :=
  let elementsOf := fun (field : String) ↦
    ((json.getObjVal? field >>= Lean.Json.getArr?).toOption.getD #[]).toList
  let valueAt := fun (element : Lean.Json) (path : List String) ↦
    path.foldlM (fun value field ↦ (value.getObjVal? field).toOption) element
  match invariant with
  | .distinct field key _ =>
    let keys := (elementsOf field).map fun element ↦ key.map (valueAt element)
    keys.eraseDups.length == keys.length
  | .joins field paths target key _ =>
    let targets := (elementsOf target).map (valueAt · key)
    (elementsOf field).all fun element ↦
      paths.all fun path ↦ targets.contains (valueAt element path)

/-- Gives the design of a name that the JSON text of its file holds, or refuses with the reason
where the text is no JSON or no design, or where it breaks an invariant of a design. -/
def Design.read (name text : String) : Except DesignRefusal Design :=
  match Design.ofJson name text, Lean.Json.parse text with
  | .error reason, _ | .ok _, .error reason => throw (.designJson s!"{reason}.")
  | .ok design, .ok json => match Design.invariants.find? (!·.holds json) with
    | some invariant => throw (.designJson s!"{invariant.message}.")
    | none => pure design

/-- Gives the boxes of a design in an order where every box follows the boxes wired into it, after
the boxes placed before it, and the boxes that lie on a cycle of wires or follow one, which no such
order places. -/
def Design.orderOf (design : Design) (placed : List Design.Box := []) :
    List Design.Box × List Design.Box :=
  loop design.boxes.length placed (design.boxes.filter (!placed.contains ·))
where
  /-- Places every box whose wires leave placed boxes alone, round after round, a round for a step
  of the fuel, which the number of the boxes gives, as every round places a box. -/
  loop : Nat → List Design.Box → List Design.Box → List Design.Box × List Design.Box
    | 0, placed, remaining => (placed, remaining)
    | fuel + 1, placed, remaining =>
      let (ready, blocked) := remaining.partition fun box ↦ design.wires.all fun wire ↦
        wire.to.box != box.id || placed.any (·.id == wire.from.box)
      if ready.isEmpty then (placed, remaining)
      else loop fuel (placed ++ ready) blocked

/-- Every scheduled box after the seeded inputs and delays follows the sources of all its wires. -/
def Design.Topological (design : Design) (seeds order : List Design.Box) : Prop :=
  ∀ box ∈ order, box ∈ seeds ∨ ∃ before after, order = before ++ box :: after ∧
    ∀ wire ∈ design.wires, wire.to.box = box.id → ∃ source ∈ before, source.id = wire.from.box

/-- One round may append all boxes whose predecessors were placed in earlier rounds. -/
private theorem Design.Topological.append_ready {design : Design} {seeds placed batch}
    (old : design.Topological seeds placed)
    (ready : ∀ b ∈ batch, ∀ w ∈ design.wires, w.to.box = b.id →
      ∃ source ∈ placed, source.id = w.from.box) : design.Topological seeds (placed ++ batch) := by
  intro b member
  rcases List.mem_append.mp member with earlier | new
  · rcases old b earlier with seed | ⟨pre, post, rfl, wires⟩
    · exact Or.inl seed
    · exact Or.inr ⟨pre, post ++ batch, by simp, wires⟩
  · obtain ⟨pre, post, split⟩ := List.append_of_mem new
    refine Or.inr ⟨placed ++ pre, post, by rw [split, List.append_assoc], ?_⟩
    intro wire member enters
    obtain ⟨source, known, id⟩ := ready b new wire member enters
    exact ⟨source, List.mem_append_left _ known, id⟩

/-- Each round preserves both the dependency order and the set of boxes still to be placed. -/
private theorem Design.orderOf_loop {design : Design} {seeds : List Design.Box} (fuel : Nat)
    (placed pending : List Design.Box) (ordered : design.Topological seeds placed) :
    let (done, blocked) := Design.orderOf.loop design fuel placed pending
    design.Topological seeds done ∧ ∀ b, b ∈ done ++ blocked ↔ b ∈ placed ++ pending := by
  induction fuel generalizing placed pending with
  | zero => exact ⟨ordered, fun _ ↦ Iff.rfl⟩
  | succ fuel ih =>
    simp only [Design.orderOf.loop, List.partition_eq_filter_filter]
    split
    · exact ⟨ordered, fun _ ↦ Iff.rfl⟩
    · have ordered' := ordered.append_ready (batch := pending.filter fun box ↦
          design.wires.all fun w ↦ w.to.box != box.id || placed.any (·.id == w.from.box)) (by
          intro box hb w hw enters
          have h := List.all_eq_true.mp (List.mem_filter.mp hb).2 w hw
          simpa [enters, List.any_eq_true] using h)
      obtain ⟨topology, members⟩ := ih _ (pending.filter _) ordered'
      refine ⟨topology, fun b ↦ ?_⟩
      rw [members]
      simp only [List.mem_append, List.mem_filter]
      grind

/-- Every scheduled box has its predecessors, and every unseeded box occurs in the order or in
the list of blocked boxes. -/
theorem Design.topological_orderOf (design : Design) (seeds : List Design.Box) :
    let (done, blocked) := design.orderOf seeds
    design.Topological seeds done ∧ ∀ b, b ∈ done ++ blocked ↔
      b ∈ seeds ++ design.boxes.filter (!seeds.contains ·) :=
  Design.orderOf_loop design.boxes.length seeds _ (fun _ h ↦ Or.inl h)

end Translator

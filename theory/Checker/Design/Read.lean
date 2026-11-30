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
reading of a design from the JSON text of its file, `<Name>.design.json`, as the editor writes it:
an object of the boxes, each with its id, its primitive, its position, its parameters, and the
values of its parameters where it has any, and of the wires, each from an output port to an input
port, each port by its box and its name. The reading refuses a text
that is no JSON or no design, and a design that the editor never makes: one where two boxes share an
id, a wire joins a box that the design lacks, or two wires enter one input port. A diagram of
signals, `<Name>.wiring.json`, takes the same form. The module defines as well the order of the
boxes of a design where every box follows the boxes wired into it.

## Implementation Notes

A box keeps no position, as Lean reads none, while the reading still requires one of numbers, so
that it reads the designs that the schema `Design` of the editor reads and no other.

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

/-- Gives the design of a name that the JSON text of its file holds, or refuses with the reason
where the text is no JSON or no design. -/
def Design.ofJson (name text : String) : Except String Design := do
  let json ← (Lean.Json.parse text).mapError fun _ ↦ "the text is no JSON"
  let .ok (.arr boxes) := json.getObjVal? "boxes" | throw "the design takes its boxes as an array"
  let .ok (.arr wires) := json.getObjVal? "wires" | throw "the design takes its wires as an array"
  let boxes ← boxes.toList.mapM Design.boxOf
  let wires ← wires.toList.mapM Design.wireOf
  return { name, boxes, wires }

/-- Gives the design of a name that the JSON text of its file holds, or refuses with the reason
where the text is no JSON or no design, or where two boxes share an id, a wire joins a box that the
design lacks, or two wires enter one input port. -/
def Design.read (name text : String) : Except DesignRefusal Design :=
  match Design.ofJson name text with
  | .error reason => throw (.designJson s!"{reason}.")
  | .ok design =>
    let ids := design.boxes.map (·.id)
    let inputs := design.wires.map fun wire ↦ (wire.to.box, wire.to.port)
    if ids.eraseDups.length != ids.length then
      throw (.designJson "two boxes share an id, while a wire names its boxes by id.")
    else if !design.wires.all fun wire ↦ ids.contains wire.from.box && ids.contains wire.to.box
    then throw (.designJson "a wire joins a box that the design lacks.")
    else if inputs.eraseDups.length != inputs.length then
      throw (.designJson "two wires enter one input port, while an input takes one value.")
    else pure design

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
      let ready := remaining.filter fun box ↦ design.wires.all fun wire ↦
        wire.to.box != box.id || placed.any (·.id == wire.from.box)
      if ready.isEmpty then (placed, remaining)
      else loop fuel (placed ++ ready) (remaining.filter (!ready.contains ·))

end Translator

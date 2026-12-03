/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Checker.Design.Wiring

import Lean.Data.Json.Printer

meta import Mathlib.Init -- shake: keep

/-!
# Diagnostics

The module defines the diagnostics of a design, which the editor reads from the file
{lit}`<Name>.design.diagnostics.json` and from the answer of the checker: the name of the design,
whether Lean accepts it, every refusal with its kind, the box, the port, and the parameter that it
names, and its message, the type of every box that the kernel of Lean checks, and its term in Lean,
its expression in Effect, and the name that its program binds the expression to, each by the id of
the box, the run of a diagram of signals that Lean accepts, and the JSON text of the diagnostics,
an object of these fields in this order, indented by two spaces, a value to a line, as the editor
writes the JSON text of a design. The run of a diagram is its term and its state without their
types, the ids of its input boxes in the order of the product of its inputs, and the first values
of its outputs that the kernel of Lean computes, by which the editor runs the diagram and checks
every run.

## Implementation Notes

The diagnostics print their own JSON text rather than an object of {name}`Lean.Json`, which orders
its fields by their names, so that the fields keep the order of the schema {lit}`Diagnostics` of
the editor. The run is an object of {name}`Lean.Json` within the text, as no schema orders its
fields.
-/

public section

namespace Translator

/-- What the diagnostics of a design say of a box that the kernel of Lean checks and the program
{lit}`design` translates into Effect. -/
structure Design.Term where
  /-- The term of the box in Lean. -/
  lean : String
  /-- The expression of the box in Effect. -/
  effect : String
  /-- The name that the program of the design binds the expression to and exports. -/
  binding : String
  deriving Repr, BEq

/-- The run of a diagram of signals that Lean accepts, by which the editor runs the diagram and
checks every run. -/
structure Design.Run where
  /-- The term of the machine of the diagram. -/
  term : Wiring.Term
  /-- The type of the values of every type of the plumbing of the term, which a target writes the
  plumbing by. -/
  valueTypes : List (Lean.Expr × Wiring.ValueType)
  /-- The state that the machine starts from. -/
  state : Wiring.State
  /-- The ids of the input boxes, in the order of the product of the inputs. -/
  inputs : List String
  /-- The first values of the outputs that the kernel of Lean computes. -/
  outputs : List Value
  deriving Repr, BEq

/-- Gives the JSON of the run of a diagram of signals. -/
def Design.Run.toJson (run : Design.Run) : Lean.Json :=
  .mkObj [("term", run.term.toJson run.valueTypes), ("state", run.state.toJson),
    ("inputs", .arr (run.inputs.map Lean.Json.str).toArray),
    ("outputs", .arr (run.outputs.map Value.toJson).toArray)]

/-- The diagnostics of a design. -/
structure Design.Diagnostics where
  /-- The name of the design. -/
  design : String
  /-- The refusals of the design, in the order that the program {lit}`design` or the checker meets
  them. -/
  refusals : List DesignRefusal
  /-- The type in Lean of the term of every box that the kernel of Lean checks, by the id of the
  box. -/
  types : List (String × String)
  /-- What the diagnostics say of every box that the kernel of Lean checks and the program
  {lit}`design` translates into Effect, by the id of the box. -/
  terms : List (String × Design.Term)
  /-- The run of a diagram of signals that Lean accepts, none for a design and for a refused
  diagram. -/
  run : Option Design.Run := none
  deriving Repr, BEq

/-- Gives the JSON text of a string, between double quotes with every character that JSON escapes
escaped. -/
def Design.quotedOf (text : String) : String :=
  (Lean.Json.str text).compress

/-- Gives the JSON text of an object of members, each the JSON text of its value by its name, on a
line of its own at an indentation, and {lit}`{}` where it has none. -/
def Design.objectOf (indentation : String) (members : List (String × String)) : String :=
  if members.isEmpty then "{}" else
  "{\n" ++ ",\n".intercalate (members.map fun (name, value) ↦
    s!"{indentation}  {Design.quotedOf name}: {value}") ++ s!"\n{indentation}}"

/-- Gives the JSON text of the diagnostics of a design, followed by a line break. -/
def Design.Diagnostics.render (diagnostics : Design.Diagnostics) : String :=
  let refusals := diagnostics.refusals.map fun refusal ↦ Design.objectOf "    "
    ([("kind", Design.quotedOf refusal.kind)] ++
      (refusal.box?.map fun box ↦ ("box", Design.quotedOf box)).toList ++
      (refusal.port?.map fun port ↦ ("port", Design.quotedOf port)).toList ++
      (refusal.parameter?.map fun parameter ↦ ("parameter", Design.quotedOf parameter)).toList ++
      [("message", Design.quotedOf refusal.render)])
  Design.objectOf "" ([
    ("design", Design.quotedOf diagnostics.design),
    ("accepted", toString diagnostics.refusals.isEmpty),
    ("refusals", if refusals.isEmpty then "[]" else
      "[\n" ++ ",\n".intercalate (refusals.map ("    " ++ ·)) ++ "\n  ]"),
    ("types", Design.objectOf "  " (diagnostics.types.map fun (box, type) ↦
      (box, Design.quotedOf type))),
    ("terms", Design.objectOf "  " (diagnostics.terms.map fun (box, term) ↦
      (box, Design.objectOf "    "
        [("lean", Design.quotedOf term.lean), ("effect", Design.quotedOf term.effect),
          ("binding", Design.quotedOf term.binding)])))] ++
      (diagnostics.run.map fun run ↦ ("run", run.toJson.compress)).toList) ++ "\n"

end Translator

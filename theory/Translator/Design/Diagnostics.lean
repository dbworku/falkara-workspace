/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Translator.Refusal

/-!
# Diagnostics

The module defines the diagnostics of a design, which the editor reads from the file
`<Name>.design.diagnostics.json`: the name of the design, whether Lean accepts it, every refusal
with its kind, the box, the port, and the parameter that it names, and its message, the type of
every box that the kernel of Lean checks, and its term in Lean, its expression in Effect, and the
name that its program binds the expression to, each by the id of the box, and the JSON text of
the diagnostics, an object of these fields in this order, indented by two spaces, a value to a
line, as the editor writes the JSON text of a design.

## Implementation Notes

The diagnostics print their own JSON text rather than an object of `Lean.Json`, which orders its
fields by their names, so that the fields keep the order of the schema `Diagnostics` of the
editor.
-/

public section

namespace Translator

/-- What the diagnostics of a design say of a box that the kernel of Lean checks and the translator
translates. -/
structure Design.Term where
  /-- The term of the box in Lean. -/
  lean : String
  /-- The expression of the box in Effect. -/
  effect : String
  /-- The name that the program of the design binds the expression to and exports. -/
  binding : String
  deriving Repr, BEq

/-- The diagnostics of a design. -/
structure Design.Diagnostics where
  /-- The name of the design. -/
  design : String
  /-- The refusals of the design, in the order that the translator meets them. -/
  refusals : List DesignRefusal
  /-- The type in Lean of the term of every box that the kernel of Lean checks, by the id of the
  box. -/
  types : List (String × String)
  /-- What the diagnostics say of every box that the kernel of Lean checks and the translator
  translates, by the id of the box. -/
  terms : List (String × Design.Term)
  deriving Repr, BEq

/-- Gives the JSON text of a string, between double quotes with every character that JSON escapes
escaped. -/
def Design.quotedOf (text : String) : String :=
  (Lean.Json.str text).compress

/-- Gives the JSON text of an object of members, each the JSON text of its value by its name, on a
line of its own at an indentation, and `{}` where it has none. -/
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
  Design.objectOf "" [
    ("design", Design.quotedOf diagnostics.design),
    ("accepted", toString diagnostics.refusals.isEmpty),
    ("refusals", if refusals.isEmpty then "[]" else
      "[\n" ++ ",\n".intercalate (refusals.map ("    " ++ ·)) ++ "\n  ]"),
    ("types", Design.objectOf "  " (diagnostics.types.map fun (box, type) ↦
      (box, Design.quotedOf type))),
    ("terms", Design.objectOf "  " (diagnostics.terms.map fun (box, term) ↦
      (box, Design.objectOf "    "
        [("lean", Design.quotedOf term.lean), ("effect", Design.quotedOf term.effect),
          ("binding", Design.quotedOf term.binding)])))] ++ "\n"

end Translator

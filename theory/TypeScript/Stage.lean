/-
Copyright (c) 2026 Filip Falcon, Daniel Worku. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import TypeScript.Syntax

/-! # Compile-time interpretations of statement programs

A Lean program parameterized by its expressions and statements can instantiate those parameters
with the target syntax. Its static choices, repeated lanes and higher-order continuations run
during translation. Only first-order statements reach the TypeScript printer. -/

@[expose] public section

namespace Translator.TypeScript.Stage

/-- Supply of local names shared by nested continuations. Reserved names include the parameters
and any free names introduced by the interpretation. -/
structure Names where
  /-- Next serial number for any stem. -/
  serial : Nat := 0
  /-- Names already in use by the surrounding declaration. -/
  reserved : List String := []

/-- A statement builder whose invalid assignment targets stop translation. -/
abbrev Block := StateT Names (Except String) (List Statement)

/-- Run an interpretation with the names of its surrounding scope. -/
def lower (reserved : List String) (body : Block) : Except String (List Statement) :=
  body.run' { reserved }

/-- Allocate a name disjoint from the surrounding declarations. Among one more distinct
candidates than there are reserved names, one must be available. -/
def fresh (stem : String) : StateT Names (Except String) String := do
  let s ← get
  let serial := (List.range (s.reserved.length + 1)).find? fun offset ↦
    !s.reserved.contains (stem ++ toString (s.serial + offset))
  let some offset := serial | throw "Exhausted local names"
  let n := s.serial + offset
  let name := stem ++ toString n
  set ({ serial := n + 1, reserved := name :: s.reserved } : Names)
  return name

/-- Evaluate the builders and concatenate their statements in source order. -/
def sequence (blocks : List Block) : Block := return (← blocks.mapM id).flatten

/-- Bind a named value before the continuation. -/
def localValue (mutable : Bool) (initial : Expression) (body : Expression → Block) : Block := do
  let name ← fresh "v"
  let binding := if mutable then Statement.mutable name initial
    else Statement.constant none false name none initial
  return binding :: (← body (.identifier name))

/-- Write to the same local or indexed location from which the program reads. -/
def store (destination value : Expression) : Block :=
  match destination with
  | .identifier name => pure [.assign name value]
  | .element a i | .elementNonNull a i => pure [.assignIndex a i value]
  | _ => throw "Assignment requires a local or an indexed location"

/-- Build an increasing range using a fresh induction variable. -/
def range (start stop stride : Expression) (body : Expression → Block) : Block := do
  let name ← fresh "i"
  return [.forRange name start stop stride (← body (.identifier name))]

/-- Materialize a dynamic choice after evaluating both static builders. -/
def branch (condition : Expression) (yes no : Block) : Block := do
  let yesBody ← yes
  return [.ifElse condition yesBody (← no)]

/-- Build a loop without retaining its Lean continuation in the generated code. -/
def loop (condition : Expression) (body : Block) : Block :=
  return [.whileLoop condition (← body)]

/-- A closed staged module. The translator checks this declaration type before evaluating it. -/
structure Program where
  /-- The target module or a translation diagnostic. -/
  build : Except String Module

end Translator.TypeScript.Stage

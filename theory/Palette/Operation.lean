/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Lean.Meta.Basic
public import Palette.Primitive
public import Translation.Rule
public import TypeScript.Syntax

import Binding.Effect.Rules
import Lean.Meta.AppBuilder
import TypeScript.Print

/-!
# Operation

The module defines the operations of the palette of the editor, the operations of the field of the
rational numbers as Mathlib states them, the addition, the subtraction, the multiplication, and the
division, and those of their order, the minimum and the maximum, each a box of a diagram of
signals that takes its two operands at two input ports and gives the value of the operation at its
output port, and the primitive of the palette that every operation takes, with the function of
TypeScript that the target Effect writes for the operation.

## Implementation Notes

An operation is the function of Mathlib at the rational numbers, its instance found as Lean finds
it, so the palette declares no operation of its own, and the division is that of Mathlib, which is 0
where the divisor is 0.

The function of TypeScript of an operation is the template of the rule of the target Effect for the
primitive that the rules of the translator give the function at the rational numbers, applied to the
parameters `first` and `second`, so the editor computes an operation as every program of the theory
does.
-/

public section

namespace Translator.Palette

open Falkara

/-- An operation of the field of the rational numbers that the palette offers. -/
structure Operation where
  /-- The name of the operation, which its primitive takes after `Operation.`, such as `add`. -/
  name : String
  /-- The function of Mathlib of the operation, such as `HAdd.hAdd`. -/
  function : Lean.Name
  /-- The number of the types that the function takes before its instance, each the type of the
  operation, three for `HAdd.hAdd` and one for `Min.min`. -/
  types : Nat
  /-- What the operation gives, in a sentence. -/
  description : String
  deriving Repr, BEq

/-- The operations of the field of the rational numbers that the palette offers, in the order of the
palette. -/
def operations : List Operation := [
  { name := "add", function := ``HAdd.hAdd, types := 3
    description := "The sum of two rational numbers, the addition of their field." },
  { name := "subtract", function := ``HSub.hSub, types := 3
    description := "The difference of two rational numbers, the subtraction of their field." },
  { name := "multiply", function := ``HMul.hMul, types := 3
    description := "The product of two rational numbers, the multiplication of their field." },
  { name := "divide", function := ``HDiv.hDiv, types := 3
    description := "The quotient of two rational numbers, the division of their field, which is 0 \
      where the divisor is 0." },
  { name := "minimum", function := ``Min.min, types := 1
    description := "The lesser of two rational numbers, the minimum of their order." },
  { name := "maximum", function := ``Max.max, types := 1
    description := "The greater of two rational numbers, the maximum of their order." }]

/-- Gives the term of an operation at a type, the function of Mathlib applied to the type at every
type that it takes with the instance that Lean finds, such as `@HAdd.hAdd ℚ ℚ ℚ instHAdd`. -/
def Operation.termOf (operation : Operation) (type : Lean.Expr) : Lean.MetaM Lean.Expr := do
  Lean.instantiateMVars (← Lean.Meta.mkAppOptM operation.function
    ((List.replicate operation.types (some type)) ++ [none]).toArray)

/-- Gives the primitive of an operation at the rational numbers, given the rules of the translator
and the type of the rational numbers, with the function of TypeScript that the target Effect writes
for the operation, or fails where the rules give the operation no primitive of the target. -/
def Operation.primitiveOf (operation : Operation) (rules : List Translation.Rule)
    (rational : Lean.Expr) : Lean.MetaM (Primitive × TypeScript.Expression) := do
  let term ← operation.termOf rational
  let some (Translation.Action.primitive primitive) := (rational.constName?.bind fun name ↦
      Translation.ruleOf? rules operation.function (operation.types + 3) (.constant name)).map
        (·.action)
    | Lean.throwError m!"No rule of the translator gives `{operation.function}` at `{rational}` a \
        primitive."
  let .implemented template _ := Effect.rule primitive
    | Lean.throwError m!"The target Effect implements no primitive of `{operation.function}`."
  let .ok body := template.instantiate [.identifier "first", .identifier "second"]
    | Lean.throwError m!"The rule of `{operation.function}` takes other arguments."
  let lean ← Lean.Meta.withLocalDeclD `first rational fun first ↦
    Lean.Meta.withLocalDeclD `second rational fun second ↦ do
      return toString (← Lean.Meta.ppExpr (Lean.mkApp2 term first second))
  let port := fun (name : String) ↦ ({ name, type := .rational } : Port)
  return ({
      name := s!"Operation.{operation.name}"
      declaration := operation.function
      title := titleOf operation.name
      description := operation.description
      typeParameters := []
      inputs := [port "first", port "second"]
      outputs := [port "output"]
      parameters := []
      source := { lean, effect := body.print } },
    .arrow [] [.mk (.identifier "first") none, .mk (.identifier "second") none] .inline none
      (.expression body))

end Translator.Palette

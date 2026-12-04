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
import Lean.Meta.FunInfo
import Mathlib.Order.SymmDiff
import TypeScript.Print

/-!
# Operation

The module defines the operations of the palette of the editor, each a box of a diagram of signals
that takes its operands at its input ports and gives the value of the operation at its output port:
the operations of the field of the rational numbers as Mathlib states them, the addition, the
subtraction, the multiplication, and the division, those of their order, the minimum and the
maximum, the decided comparisons of two rational numbers, whether the first is less than the
second, at most the second, or equal to it, the operations of the Boolean algebra of the booleans,
the conjunction, the disjunction, and the negation, and the material implication, the exclusive or,
and the equivalence, the Heyting implication, the symmetric difference, and the bi-implication of
Mathlib, and the choice of one of two rational numbers by a boolean, {name}`cond`. Every operation
names the structure of Mathlib that it belongs to, which the palette groups the operations by. The
module defines as well the primitive of the palette that every operation takes, with the function of
TypeScript that the target Effect writes for the operation.

## Implementation Notes

An operation is a term of Lean, a function of its operands that applies a function of Mathlib or of
the core of Lean to them, its instance found as Lean finds it, so the palette declares no operation
of its own, and the division is that of Mathlib, which is 0 where the divisor is 0. The binders of
the term take the names of the input ports of its box, so the checker reads the ports from the term
that its image holds.

The function of TypeScript of an operation is the template of the rule of the target Effect for the
primitive that the rules of the translator give the function that the term applies, a decided
proposition read as the proposition, as the translator reads it, applied to its operands, so the
editor computes an operation as every program of the theory does. A port of the choice is named
{lit}`otherwise` rather than {lit}`else`, as {lit}`else` names no parameter of TypeScript.
-/

public section

namespace Translator.Palette

open Falkara

/-- The type of an operand or of the value of an operation. -/
inductive Operand where
  /-- A rational number. -/
  | rational
  /-- A boolean. -/
  | boolean
  deriving Repr, BEq

/-- Gives the type of Lean of an operand, given the types of the rational numbers and of the
booleans. -/
def Operand.typeOf (rational boolean : Lean.Expr) : Operand → Lean.Expr
  | .rational => rational
  | .boolean => boolean

/-- Gives the type of the palette of an operand. -/
def Operand.termOf : Operand → TypeTerm
  | .rational => .rational
  | .boolean => .boolean

/-- Gives the type of TypeScript of an operand, as the target Effect holds it. -/
def Operand.typeScriptOf : Operand → TypeScript.TypeExpression
  | .rational => .reference (.symbol (.effect "Rational" "Rational")) []
  | .boolean => .keyword .boolean

/-- The structure of Mathlib that an operation belongs to, which the palette groups the operations
by. -/
inductive Category where
  /-- The field of the rational numbers, {lit}`Field`. -/
  | field
  /-- The linear order of the rational numbers, {name}`LinearOrder`, and their decided equality. -/
  | order
  /-- The Boolean algebra of the booleans, {name}`BooleanAlgebra`. -/
  | booleanAlgebra
  /-- The choice of a value by a boolean, {name}`cond`. -/
  | conditional
  deriving Repr, BEq

/-- Gives the word that names a category in the palette of the editor. -/
def Category.word : Category → String
  | .field => "field"
  | .order => "order"
  | .booleanAlgebra => "booleanAlgebra"
  | .conditional => "conditional"

/-- An operation that the palette offers. -/
structure Operation where
  /-- The name of the operation, which its primitive takes after {lit}`Operation.`, such as
  {lit}`add`. -/
  name : String
  /-- The structure of Mathlib that the operation belongs to. -/
  category : Category
  /-- The input ports of its box, each by its name and the type of its operand, in order. -/
  ports : List (String × Operand)
  /-- The type of its value. -/
  value : Operand
  /-- What the operation gives, in a sentence. -/
  description : String
  /-- Gives the body of its term at the operands, given the operands in the order of the ports. -/
  body : List Lean.Expr → Lean.MetaM Lean.Expr

/-- The operations that the palette offers, in the order of the palette. -/
def operations : List Operation :=
  let two := [("first", Operand.rational), ("second", Operand.rational)]
  let both := [("first", Operand.boolean), ("second", Operand.boolean)]
  let applied := fun (function : Lean.Name) (operands : List Lean.Expr) ↦
    Lean.Meta.mkAppM function operands.toArray
  let decided := fun (relation : Lean.Name) (operands : List Lean.Expr) ↦ do
    Lean.Meta.mkDecide (← Lean.Meta.mkAppM relation operands.toArray)
  [{ name := "add", category := .field, ports := two, value := .rational,
      description := "The sum of two rational numbers, the addition of their field.",
      body := applied ``HAdd.hAdd },
    { name := "subtract", category := .field, ports := two, value := .rational,
      description := "The difference of two rational numbers, the subtraction of their field.",
      body := applied ``HSub.hSub },
    { name := "multiply", category := .field, ports := two, value := .rational,
      description := "The product of two rational numbers, the multiplication of their field.",
      body := applied ``HMul.hMul },
    { name := "divide", category := .field, ports := two, value := .rational,
      description := "The quotient of two rational numbers, the division of their field, which is \
        0 where the divisor is 0.",
      body := applied ``HDiv.hDiv },
    { name := "minimum", category := .order, ports := two, value := .rational,
      description := "The lesser of two rational numbers, the minimum of their order.",
      body := applied ``Min.min },
    { name := "maximum", category := .order, ports := two, value := .rational,
      description := "The greater of two rational numbers, the maximum of their order.",
      body := applied ``Max.max },
    { name := "lessThan", category := .order, ports := two, value := .boolean,
      description := "Whether the first rational number is less than the second.",
      body := decided ``LT.lt },
    { name := "atMost", category := .order, ports := two, value := .boolean,
      description := "Whether the first rational number is at most the second.",
      body := decided ``LE.le },
    { name := "equal", category := .order, ports := two, value := .boolean,
      description := "Whether two rational numbers are equal.",
      body := decided ``Eq },
    { name := "and", category := .booleanAlgebra, ports := both, value := .boolean,
      description := "Whether both booleans hold, their conjunction.",
      body := applied ``Bool.and },
    { name := "or", category := .booleanAlgebra, ports := both, value := .boolean,
      description := "Whether either boolean holds, their disjunction.",
      body := applied ``Bool.or },
    { name := "not", category := .booleanAlgebra, ports := [("value", .boolean)],
      value := .boolean,
      description := "Whether a boolean does not hold, its negation.",
      body := applied ``Bool.not },
    { name := "implies", category := .booleanAlgebra, ports := both, value := .boolean,
      description := "Whether the first boolean implies the second, their material implication.",
      body := applied ``HImp.himp },
    { name := "exclusiveOr", category := .booleanAlgebra, ports := both, value := .boolean,
      description := "Whether exactly one of the booleans holds, their exclusive or.",
      body := applied ``symmDiff },
    { name := "equivalent", category := .booleanAlgebra, ports := both, value := .boolean,
      description := "Whether the booleans both hold or neither does, their equivalence.",
      body := applied ``bihimp },
    { name := "if", category := .conditional
      ports := [("condition", .boolean), ("then", .rational), ("otherwise", .rational)]
      value := .rational,
      description := "The first of two rational numbers where a condition holds, and the second \
        where it does not.",
      body := applied ``cond }]

/-- Gives the locals of the operands of an operation, each by the name of its port at the type of
its operand, given the types of the rational numbers and of the booleans. -/
def Operation.localsOf (operation : Operation) (rational boolean : Lean.Expr) :
    Array (Lean.Name × Lean.Expr) :=
  (operation.ports.map fun (name, operand) ↦
    (Lean.Name.mkSimple name, operand.typeOf rational boolean)).toArray

/-- Gives the term of an operation, the function of its operands whose binders take the names of
its ports, given the types of the rational numbers and of the booleans. -/
def Operation.termOf (operation : Operation) (rational boolean : Lean.Expr) :
    Lean.MetaM Lean.Expr :=
  Lean.Meta.withLocalDeclsDND (operation.localsOf rational boolean) fun locals ↦ do
    Lean.Meta.mkLambdaFVars locals
      (← Lean.instantiateMVars (← operation.body locals.toList))

/-- Gives the primitive of an operation, given the rules of the translator and the types of the
rational numbers and of the booleans, with the function of TypeScript that the target Effect writes
for the operation, or fails where the rules give the function that it applies no primitive of the
target. -/
def Operation.primitiveOf (operation : Operation) (rules : List Translation.Rule)
    (rational boolean : Lean.Expr) : Lean.MetaM (Primitive × TypeScript.Expression) := do
  -- The result is an option, which `withLocalDeclsDND` takes as it takes an inhabited type.
  let some (lean, body, declaration) ← (Lean.Meta.withLocalDeclsDND
      (operation.localsOf rational boolean) fun locals ↦ do
    let locals := locals.toList
    let body ← Lean.instantiateMVars (← operation.body locals)
    -- A decided proposition is the proposition, as the translator reads it.
    let applied := if body.isAppOf ``Decidable.decide then body.getArg! 0 else body
    let some function := applied.getAppFn.constName?
      | Lean.throwError m!"`{operation.name}` applies no constant."
    let arguments := applied.getAppArgs
    let domain := match arguments[0]?.bind (·.getAppFn.constName?) with
      | some name => Translation.Domain.constant name
      | none => .every
    let some (Translation.Action.primitive primitive) :=
        (Translation.ruleOf? rules function arguments.size domain).map (·.action)
      | Lean.throwError m!"No rule of the translator gives `{function}` at {arguments.size} \
          arguments a primitive."
    let .implemented template _ := Effect.rule primitive
      | Lean.throwError m!"The target Effect implements no primitive of `{function}`."
    -- The explicit arguments, every operand by the name of its port.
    let information ← Lean.Meta.getFunInfoNArgs applied.getAppFn arguments.size
    let explicit := (arguments.toList.zip information.paramInfo.toList).filterMap fun
      | (argument, parameter) => if parameter.isExplicit then some argument else none
    let names ← explicit.mapM fun argument ↦ match locals.findIdx? (· == argument) with
      | some index => pure (TypeScript.Expression.identifier
          ((operation.ports[index]?.map (·.1)).getD ""))
      | none => Lean.throwError m!"`{operation.name}` applies its function to no operand."
    let .ok expression := template.instantiate names
      | Lean.throwError m!"The rule of `{function}` takes other arguments."
    return some (toString (← Lean.Meta.ppExpr body), expression, function) :
      Lean.MetaM (Option (String × TypeScript.Expression × Lean.Name)))
    | Lean.throwError m!"`{operation.name}` has no term."
  let port := fun ((name, operand) : String × Operand) ↦
    ({ name, type := operand.termOf } : Port)
  return ({
      name := s!"Operation.{operation.name}"
      declaration
      title := titleOf operation.name
      description := operation.description
      typeParameters := []
      inputs := operation.ports.map port
      outputs := [port ("output", operation.value)]
      parameters := []
      source := { lean, effect := body.print } },
    .arrow [] (operation.ports.map fun (name, operand) ↦
        .mk (.identifier name) (some operand.typeScriptOf)) .inline
      (some operation.value.typeScriptOf) (.expression body))

end Translator.Palette

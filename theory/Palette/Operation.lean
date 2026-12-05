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
import Lean.DocString
import Lean.Meta.FunInfo
import Lean.Meta.Tactic.Delta
import TypeScript.Print

/-!
# Operation

The module defines what an operation of the palette of the editor is, a box of a diagram of signals
that takes its operands at its input ports and gives the value of the operation at its output port:
the type of its operands, the structure of Mathlib that it belongs to, which the palette groups the
operations by, the operation of a box of {lit}`Workspace.Box`, which takes its name, its category,
its ports, the type of its value, its description, and its term from the declaration of the box,
and the primitive of the palette that every operation takes, with the function of TypeScript that
the target Effect writes for the operation. The module {lit}`Palette.Operations` lists the
operations.

## Implementation Notes

An operation is a term of Lean, the definition of its box at its operands with every box and every
notion unfolded, a function of its operands that applies a function of Mathlib or of the core of
Lean to them, its instance found as Lean finds it, so the palette declares no operation of its own,
and the division is that of Mathlib, which is 0 where the divisor is 0. The binders of the term
take the names of the input ports of its box, so the checker reads the ports from the term that
its image holds.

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
  /-- The linear order of the rational numbers, {lit}`LinearOrder`, and their decided equality. -/
  | order
  /-- The Boolean algebra of the booleans, {lit}`BooleanAlgebra`. -/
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
  /-- The box that the operation is, which the palette names as its declaration. -/
  box : Lean.Name

/-- Gives the body of an operation that applies a declaration to its operands, its instances found
as Lean finds them. -/
def Operation.applied (function : Lean.Name) (operands : List Lean.Expr) : Lean.MetaM Lean.Expr :=
  Lean.Meta.mkAppM function operands.toArray

/-- Gives the type of an operand that a type of Lean is, the rational numbers or the booleans, or
none for another type. -/
def Operand.of? (type : Lean.Expr) : Option Operand :=
  if type.isConstOf `Rat then some .rational
  else if type.isConstOf `Bool then some .boolean
  else none

/-- Gives the category of a box by the name of the structure of Mathlib that holds it after
{lit}`Workspace.Box`, such as {lit}`BooleanAlgebra`, or none for another name. -/
def Category.ofStructure? : String → Option Category
  | "Field" => some .field
  | "LinearOrder" => some .order
  | "BooleanAlgebra" => some .booleanAlgebra
  -- The choice of a value by a boolean, which no structure of Mathlib holds.
  | "Bool" => some .conditional
  | _ => none

/-- Gives the operation of a box, a declaration {lit}`Workspace.Box.<Structure>.<name>` in a module
of its own, such as {lit}`Workspace.Box.BooleanAlgebra.not`, read from the declaration alone: its
name by the last word of the declaration, its category by the structure that holds it, its ports
by the names and the types of its parameters, the type of its value by the type that it gives, its
description by the first paragraph of the comment of the declaration, and its body by the
definition of the declaration at its operands, every box and notion unfolded. Fails where the declaration lies under no structure
of a category, is missing, has no comment in the environment, or takes or gives a type that is no
operand. -/
def Operation.ofBox (box : Lean.Name) : Lean.MetaM Operation := do
  let .str (.str container holder) name := box
    | Lean.throwError m!"`{box}` is no box, a declaration `Workspace.Box.<Structure>.<name>`."
  let some category := if container == `Workspace.Box then Category.ofStructure? holder else none
    | Lean.throwError m!"`{box}` lies under no structure of a category of the palette."
  let (ports, value) ← Lean.Meta.forallTelescope (← Lean.getConstInfo box).type
    fun binders result ↦ do
      let ports ← binders.toList.mapM fun binder ↦ do
        let some operand := Operand.of? (← Lean.Meta.inferType binder)
          | Lean.throwError m!"A parameter of the box `{box}` takes no operand."
        return ((← binder.fvarId!.getUserName).toString (escape := false), operand)
      let some value := Operand.of? result
        | Lean.throwError m!"The box `{box}` gives no operand."
      return (ports, value)
  -- A module reads the comment of a declaration that it imports whole alone.
  let some comment ← Lean.findDocString? (← Lean.getEnv) box
    | Lean.throwError m!"The box `{box}` has no comment in this environment."
  return { name, category, ports, value, box
           -- The first paragraph, its lines joined, as a comment wraps them.
           description := " ".intercalate
             ((((comment.splitOn "\n\n").headD "").splitOn "\n").map (·.trimAscii.toString))
               |>.trimAscii.toString
           -- The definition of the box with every box and notion unfolded, the declarations of
           -- Mathlib that the notions name, which the reading of the core reads.
           body := fun operands ↦ do
             Lean.Meta.deltaExpand (← Operation.applied box operands)
               (`Workspace).isPrefixOf }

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
    return some (toString (← Lean.Meta.ppExpr body), expression, operation.box) :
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

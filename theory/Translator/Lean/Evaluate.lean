/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Translator.Lean.Evaluate.Literal -- shake: keep

import Translation.Rule

/-!
# Evaluate

The module defines the values that a closed expression of a stream, a sequence, a computation that
reads requirements, or a resumption of the theory takes as the kernel of Lean reduces it, the values
of its first elements and the results of its computations, beside the literals of
{module}`Translator.Lean.Evaluate.Literal`, and the value of a closed expression for a declaration
of a module.
-/

public section

namespace Translator.Lean.Evaluate

open Falkara

/-- Gives the values of the first elements of a closed expression of a stream or a sequence, at most
as many as a length, the elements of a sequence up to its end, or refuses with the reason where an
element has no value, the type is neither, or the fuel runs out. -/
def prefixOf (environment : Lean.Environment) (packageNamespace name : Lean.Name) (fuel : Nat)
    (type expression : Lean.Expr) (length : Nat) : Except Refusal (List Core.Value) :=
  let rules := Falkara.Translation.rulesOf environment
  match type with
  | .app (.const former _) element =>
    match Falkara.Translation.formerOf? rules former with
    | some .stream =>
      -- A stream is a function of the natural numbers, so it takes every index as an argument.
      (List.range length).mapM fun index ↦
        literalOf environment packageNamespace name fuel element
          (Lean.mkApp expression (Lean.mkNatLit index))
    | some .sequence => elementsOf rules element length 0
    | _ => throw (.noValue name type)
  | _ => throw (.noValue name type)
where
  /-- Gives the elements of a sequence from an index on, at most as many as remain, up to the first
  index at which the stream of options that the sequence is gives none. -/
  elementsOf (rules : List Falkara.Translation.Rule) (element : Lean.Expr) :
      Nat → Nat → Except Refusal (List Core.Value)
    | 0, _ => pure []
    | remaining + 1, index => do
      let option := Lean.mkApp (.proj ``Subtype 0 expression) (Lean.mkNatLit index)
      match ← headOf environment option with
      | .app (.app (.const ``Option.some _) _) value =>
        return (← literalOf environment packageNamespace name fuel element value) ::
          (← elementsOf rules element remaining (index + 1))
      | _ => pure []

/-- Gives the result of a closed expression of a computation that reads requirements of one value,
the value that it fails with or the value that it gives, which a reading takes from the type and
the expression of the value, or refuses with the reason where the type is no such computation, the
computation reduces to no result, or the value has none. -/
def resultOf {α : Type} (environment : Lean.Environment) (packageNamespace name : Lean.Name)
    (fuel : Nat) (type expression : Lean.Expr)
    (read : Lean.Expr → Lean.Expr → Except Refusal α) : Except Refusal (Core.Value ⊕ α) := do
  if expression.hasFVar || expression.hasMVar || expression.hasLevelMVar || type.hasFVar ||
      type.hasMVar then
    throw (.openValue name expression)
  let rules := Falkara.Translation.rulesOf environment
  let .app (.app (.app (.const reader _) requirements@(.const unit levels))
      (.app (.const except _) failure)) success := type
    | throw (.noValue name type)
  unless Falkara.Translation.formerOf? rules reader == some .reader &&
      Falkara.Translation.formerOf? rules except == some .except &&
      Falkara.Translation.formerOf? rules unit == some .unit do
    throw (.noValue name type)
  -- A computation of requirements of one value runs on the value, which the type of one value
  -- holds as its constructor.
  let some (.inductInfo information) := environment.find? unit | throw (.noValue name requirements)
  let [constructor] := information.ctors | throw (.noValue name requirements)
  match ← headOf environment (Lean.mkApp expression (Lean.mkConst constructor levels)) with
  | .app (.app (.app (.const ``Except.ok _) _) _) value => return .inr (← read success value)
  | .app (.app (.app (.const ``Except.error _) _) _) value =>
    return .inl (← literalOf environment packageNamespace name fuel failure value)
  | reduced => throw (.noResult expression reduced)

/-- Gives the results of the computations of the prefixes of a closed expression of a stream in the
monad of the computations that read requirements of one value, at every count from 0 to a last
count, each as {name}`resultOf` gives it at the list of the elements, or refuses with the reason
where the type is no such stream or a prefix has no result. -/
def prefixResultsOf (environment : Lean.Environment) (packageNamespace name : Lean.Name)
    (fuel : Nat) (type expression : Lean.Expr) (last : Nat) :
    Except Refusal (List (Core.Value ⊕ Core.Value)) := do
  let .app (.app (.const stream _) monad) element := type | throw (.noValue name type)
  unless Falkara.Translation.formerOf? (Falkara.Translation.rulesOf environment) stream ==
      some .monadicStream do
    throw (.noValue name type)
  -- The prefix at a count is the computation of the list of its elements.
  let listType := Lean.mkApp (Lean.mkConst ``List [.zero]) element
  (List.range (last + 1)).mapM fun count ↦
    resultOf environment packageNamespace name fuel (Lean.mkApp monad listType)
      (Lean.mkApp expression (Lean.mkNatLit count))
      (literalOf environment packageNamespace name fuel)

/-- Gives the prefixes of a closed expression of a resumption, or the results of the computations
of the prefixes of a resumption in the monad of the computations that read requirements of one
value, at every count of steps from 0 to a last count, each the outputs and the result where it is
reached, or the value that the computation fails with, or refuses with the reason where the type is
neither, a prefix has no result, or a value has none. -/
def resumptionPrefixesOf (environment : Lean.Environment) (packageNamespace name : Lean.Name)
    (fuel : Nat) (type expression : Lean.Expr) (last : Nat) :
    Except Refusal (List (Core.Value ⊕ (List Core.Value × Option Core.Value))) := do
  let rules := Falkara.Translation.rulesOf environment
  match type with
  | .app (.app (.const resumption levels) output) result =>
    -- A resumption gives the prefix at a count by the constant whose rule is its prefix.
    let some take := (Falkara.Translation.constantsOf rules (.structural .resumptionPrefix)).head?
      | throw (.noValue name type)
    unless Falkara.Translation.formerOf? rules resumption == some .resumption do
      throw (.noValue name type)
    (List.range (last + 1)).mapM fun count ↦ do
      return .inr (← prefixOf levels output result
        (Lean.mkAppN (Lean.mkConst take levels) #[output, result, Lean.mkNatLit count, expression]))
  | .app (.app (.app (.const resumption levels) monad) output) result =>
    unless Falkara.Translation.formerOf? rules resumption == some .monadicResumption do
      throw (.noValue name type)
    -- The prefix at a count is the computation of the pair of the list of the outputs and the
    -- option of the result.
    let prefixType := Lean.mkApp2 (Lean.mkConst ``Prod (levels ++ levels))
      (Lean.mkApp (Lean.mkConst ``List levels) output)
      (Lean.mkApp (Lean.mkConst ``Option levels) result)
    (List.range (last + 1)).mapM fun count ↦
      resultOf environment packageNamespace name fuel (Lean.mkApp monad prefixType)
        (Lean.mkApp expression (Lean.mkNatLit count)) (fun _ ↦ prefixOf levels output result)
  | _ => throw (.noValue name type)
where
  /-- Gives the outputs and the result where it is reached of an expression of a prefix, a pair of
  the list of the outputs and the option of the result, as its projections give them. -/
  prefixOf (levels : List Lean.Level) (output result value : Lean.Expr) :
      Except Refusal (List Core.Value × Option Core.Value) := do
    let .array outputs ← literalOf environment packageNamespace name fuel
        (Lean.mkApp (Lean.mkConst ``List levels) output) (.proj ``Prod 0 value)
      | throw (.noValue name output)
    match ← headOf environment (.proj ``Prod 1 value) with
    | .app (.app (.const ``Option.some _) _) reached =>
      return (outputs, some (← literalOf environment packageNamespace name fuel result reached))
    | .app (.const ``Option.none _) _ => return (outputs, none)
    | reduced => throw (.noResult value reduced)

/-- Gives the value of a closed expression of a type of the theory for a declaration of a module, as
{name}`literalOf` gives it, or refuses with the reason where the expression or its type holds a
variable or a metavariable. -/
def valueOf (environment : Lean.Environment) (packageNamespace name : Lean.Name) (fuel : Nat)
    (type expression : Lean.Expr) : Except Refusal Core.Value :=
  if expression.hasFVar || expression.hasMVar || expression.hasLevelMVar || type.hasFVar ||
      type.hasMVar then
    throw (.openValue name expression)
  else literalOf environment packageNamespace name fuel type expression

/-- Gives a structure that a value holds and that lies in another module than a module, where the
value holds one, as the file of a module imports the declarations of another module as types and
schemas and never their constructors, so a value of the module takes structures of the module
alone, while a test imports every module of its package. -/
def foreignStructureOf? (module : Lean.Name) : Core.Value → Option Lean.Name
  | .structure declaration fields =>
    if declaration.module != module then some declaration.declaration else fieldsOf fields
  | .pair first second => foreignStructureOf? module first <|> foreignStructureOf? module second
  | .array elements => elementsOf elements
  | .rational .. | .boolean _ | .natural _ | .character _ | .string _ | .integer .. | .float32 _ | .float _
  | .typedArray .. => none
where
  /-- Gives a structure in another module that the value of a field holds. -/
  fieldsOf : List (String × Core.Value) → Option Lean.Name
    | [] => none
    | (_, value) :: rest => foreignStructureOf? module value <|> fieldsOf rest
  /-- Gives a structure in another module that an element holds. -/
  elementsOf : List Core.Value → Option Lean.Name
    | [] => none
    | value :: rest => foreignStructureOf? module value <|> elementsOf rest

end Translator.Lean.Evaluate

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Declaration
public import Translator.Refusal

import Lean.Structure
import Translation.Rule
import Translator.Lean.Source

/-!
# Evaluate

The module defines the value of the core that a closed expression of a type of the theory takes, as
the kernel of Lean reduces it: a rational number by its numerator and its denominator, each a
literal, a natural number as a literal, a boolean by its constructor, a character by its code
point, a string by its characters, a pair and a list by their values, and a structure of the theory
by the value of every field, or a reason where the type has no value, the expression holds a
variable or a metavariable, or the reduction runs out of fuel.

## Implementation Notes

The evaluation takes the environment alone and no elaboration, so it reduces by
{name}`Lean.Kernel.whnf`, the reduction of the kernel that checks every proof of the theory, rather
than by the reduction of the elaborator, which follows the transparency that an attribute such as
{attr}`@[irreducible]` sets.

The evaluation is sound, as every step of the kernel gives an expression that is definitionally
equal to the one before it, so the literal that the evaluation reads is the value that Lean gives
the expression. A rational number reduces to the structure {name}`Rat` and a field of it to a
constructor of {name}`Int` or a literal of {name}`Nat`, whatever instance builds the number, those
of the core of Lean or those of Mathlib alike: the projections {name}`Rat.num` and {name}`Rat.den`
unfold the operations of {name}`Rat`, such as {name}`Rat.inv` and {name}`Rat.normalize`, into
operations of {name}`Int`, which reduce by their recursors to operations of {name}`Nat`, and the
kernel computes the operations of {name}`Nat` on literals, such as {name}`Nat.gcd` and
{name}`Nat.div`, by its extension for literals, without unfolding their definitions. The evaluation
reads a field by its head alone and reduces its arguments further, as the kernel reduces an
expression to its weak head normal form, such as {name}`Int.ofNat` of a quotient of literals.

A string reduces to the structure of its bytes rather than to a literal, so the evaluation reads it
by the list of its characters, {name}`String.toList`, and a character by its code point,
{name}`Char.toNat`, which the kernel reduces to a literal.

An expression that holds a free variable or a metavariable has no value, as the kernel never
reduces either, such as a literal whose instance an elaboration leaves unsynthesized, so the
evaluation refuses it before it reduces anything, with the reason.

Every evaluation takes fuel, a step for every level of a structure and for every successor of a
natural number that the kernel gives as {name}`Nat.succ` rather than as a literal, and refuses
where it runs out, so it ends on every expression.
-/

public section

namespace Translator.Lean.Evaluate

open Falkara

/-- Gives the weak head normal form of an expression as the kernel of Lean reduces it, or refuses
where the kernel fails. -/
def headOf (environment : Lean.Environment) (expression : Lean.Expr) : Except Refusal Lean.Expr :=
  (Lean.Kernel.whnf environment {} expression).mapError fun _ ↦ .irreducible expression

/-- Gives the natural number that the kernel of Lean reduces an expression to, or refuses with the
reason where it reduces to none or the fuel runs out. -/
def naturalOf (environment : Lean.Environment) : Nat → Lean.Expr → Except Refusal Nat
  | 0, expression => throw (.fuel expression)
  | fuel + 1, expression => do
    match ← headOf environment expression with
    | .lit (.natVal value) => return value
    | .const ``Nat.zero _ => return 0
    | .app (.const ``Nat.succ _) predecessor =>
      return (← naturalOf environment fuel predecessor) + 1
    | reduced => throw (.noNatural expression reduced)

/-- Gives the integer that the kernel of Lean reduces an expression to, or refuses with the reason
where it reduces to none or the fuel runs out. -/
def integerOf (environment : Lean.Environment) (fuel : Nat) (expression : Lean.Expr) :
    Except Refusal Int := do
  match ← headOf environment expression with
  | .app (.const ``Int.ofNat _) value => return (← naturalOf environment fuel value)
  | .app (.const ``Int.negSucc _) value => return -((← naturalOf environment fuel value) : Int) - 1
  | reduced => throw (.noInteger expression reduced)

/-- Gives the rational number that the kernel of Lean reduces an expression of {name}`Rat` to, by
its numerator and its denominator, or refuses with the reason where either reduces to no literal. -/
def rationalOf (environment : Lean.Environment) (fuel : Nat) (expression : Lean.Expr) :
    Except Refusal Core.Value := do
  return .rational
    (← integerOf environment fuel (Lean.mkApp (Lean.mkConst ``Rat.num) expression))
    (← naturalOf environment fuel (Lean.mkApp (Lean.mkConst ``Rat.den) expression))

/-- Gives the value of an expression of a type of the theory for a declaration: a rational number
by its numerator and its denominator, a natural number, a boolean, a character, a string, and a
structure that the binding exports by the value of every field, or refuses with the reason where
the type has no value or the fuel runs out. -/
def literalOf (environment : Lean.Environment) (packageNamespace name : Lean.Name) :
    Nat → Lean.Expr → Lean.Expr → Except Refusal Core.Value
  | 0, _, expression => throw (.fuel expression)
  | fuel + 1, type, expression =>
    match type, (type.constName?.bind
        (Falkara.Translation.formerOf? (Falkara.Translation.rulesOf environment) ·)) with
    | .const ``Rat _, _ => rationalOf environment fuel expression
    | _, some .natural => return .natural (← naturalOf environment fuel expression)
    | _, some .integer => return .integer .integer (← integerOf environment fuel expression)
    | _, some .uint8 => return .integer .uint8 (← naturalOf environment fuel
        (Lean.mkApp (Lean.mkConst ``UInt8.toNat) expression))
    | _, some .uint32 => return .integer .uint32 (← naturalOf environment fuel
        (Lean.mkApp (Lean.mkConst ``UInt32.toNat) expression))
    | _, some .float => return .float (Float.ofBits (.ofNat (← naturalOf environment fuel
        (Lean.mkApp (Lean.mkConst ``UInt64.toNat) (Lean.mkApp (Lean.mkConst ``Float.toBits)
          expression)))))
    | _, some .character =>
      return .character (Char.ofNat (← naturalOf environment fuel
        (Lean.mkApp (Lean.mkConst ``Char.toNat) expression)))
    | _, some .boolean => do
      match ← headOf environment expression with
      | .const ``Bool.true _ => return .boolean true
      | .const ``Bool.false _ => return .boolean false
      | reduced => throw (.noBoolean expression reduced)
    | _, some .string => do
      let characters ← literalOf environment packageNamespace name fuel
        (Lean.mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``Char))
        (Lean.mkApp (Lean.mkConst ``String.toList) expression)
      let .array characters := characters | throw (.noValue name type)
      return .string (String.ofList (← characters.mapM fun
        | .character character => pure character
        | _ => throw (.noValue name type)))
    | .const structureName _, _ => do
      unless ExportTypeScript.isExported environment structureName &&
          Lean.isStructure environment structureName do
        throw (.unexportedStructureValue name structureName)
      let fields ← (Lean.getStructureFields environment structureName).toList.mapM fun field ↦ do
        -- A field of a structure without parameters is a function of the structure alone.
        let some (.forallE _ _ fieldType _) :=
            ((environment.find? (structureName ++ field)).map (·.type) : Option Lean.Expr)
          | throw (.parametricStructureValue structureName)
        return (Source.fieldNameOf environment structureName field,
          ← literalOf environment packageNamespace name fuel fieldType
            (Lean.mkApp (Lean.mkConst (structureName ++ field)) expression))
      return .structure (Source.referenceOf environment packageNamespace structureName) fields
    | .app (.app (.const product _) firstType) secondType, _ =>
      -- A pair takes the values of its two components, which the projections of its structure
      -- give.
      if Falkara.Translation.formerOf? (Falkara.Translation.rulesOf environment) product ==
          some .product then do
        let first ← literalOf environment packageNamespace name fuel firstType
          (.proj product 0 expression)
        return .pair first
          (← literalOf environment packageNamespace name fuel secondType
            (.proj product 1 expression))
      else throw (.noValue name type)
    | .app (.const former _) elementType, _ => do
      -- A list takes the values of its elements, which its constructors hold.
      unless Falkara.Translation.formerOf? (Falkara.Translation.rulesOf environment) former ==
          some .array do
        throw (.noValue name type)
      match ← headOf environment expression with
      | .app (.app (.app (.const ``List.cons _) _) head) tail =>
        let first ← literalOf environment packageNamespace name fuel elementType head
        match ← literalOf environment packageNamespace name fuel type tail with
        | .array rest => return .array (first :: rest)
        | _ => throw (.noValue name type)
      | .app (.const ``List.nil _) _ => return .array []
      | _ => throw (.noValue name type)
    | _, _ => throw (.noValue name type)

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
  | .rational .. | .boolean _ | .natural _ | .character _ | .string _ | .integer .. | .float _ =>
    none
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

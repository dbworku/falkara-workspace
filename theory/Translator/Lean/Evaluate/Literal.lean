/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Kernel

public import Core.Declaration
public import Translator.Refusal -- shake: keep

import Lean.Structure
import Translation.Rule
import Translator.Lean.Source

/-!
# Literal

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

A string that reduces to a literal is that literal. Any other string reduces to the structure of
its bytes, so the evaluation reads it by the list of its characters, {name}`String.toList`, and a
character by its code point, {name}`Char.toNat`, which the kernel reduces to a literal. Every
element of that list decodes the bytes again, so such a string takes time quadratic in its length.

An expression that holds a free variable or a metavariable has no value, as the kernel never
reduces either, such as a literal whose instance an elaboration leaves unsynthesized, so the
evaluation refuses it before it reduces anything, with the reason.

Every evaluation takes fuel, a step for every level of a structure and for every successor of a
natural number that the kernel gives as {name}`Nat.succ` rather than as a literal, and refuses
where it runs out, so it ends on every expression. A list is one level however long it is, so its
elements take the fuel of one level each and their count is bounded by {lit}`elementLimit` apart,
as a table of a module, such as the bytes of a module of WebAssembly, holds thousands of elements.

An array of bytes or of floats reduces to the structure of its array, so the evaluation reads it by
the list of its elements, {name}`Array.toList` of its field {lit}`data`, as it reads a string.
-/

public section

namespace Translator.Lean.Evaluate

open Falkara

/-- Gives the weak head normal form of an expression as the kernel of Lean reduces it, or refuses
where the kernel fails. -/
def headOf (environment : Lean.Environment) (expression : Lean.Expr) : Except Refusal Lean.Expr :=
  (Lean.Kernel.whnf environment {} expression).mapError fun _ ↦ .irreducible expression

/-- The most elements that the evaluation reads of one list. -/
def elementLimit : Nat := 2 ^ 20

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
by its numerator and its denominator, a natural number, a boolean, a character, a string, an
array of bytes or of floats by its elements, and a structure that the binding exports by the value
of every field, or refuses with the reason where the type has no value, the fuel runs out, or a list
holds more than {name}`elementLimit` elements. -/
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
    | _, some .int32 => return .integer .int32 (← integerOf environment fuel
        (Lean.mkApp (Lean.mkConst ``Int32.toInt) expression))
    | _, some .uint32 => return .integer .uint32 (← naturalOf environment fuel
        (Lean.mkApp (Lean.mkConst ``UInt32.toNat) expression))
    | _, some .float32 => return .float32 (.ofNat (← naturalOf environment fuel
        (Lean.mkApp (Lean.mkConst ``UInt32.toNat) (Lean.mkApp (Lean.mkConst ``Float32.toBits)
          expression))))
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
      -- A literal of a string is its value, which the kernel reads without reducing it further.
      if let .lit (.strVal value) ← headOf environment expression then return .string value
      let characters ← literalOf environment packageNamespace name fuel
        (Lean.mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst ``Char))
        (Lean.mkApp (Lean.mkConst ``String.toList) expression)
      let .array characters := characters | throw (.noValue name type)
      return .string (String.ofList (← characters.mapM fun
        | .character character => pure character
        | _ => throw (.noValue name type)))
    | _, some (former@.byteArray) | _, some (former@.floatArray)
    | _, some (former@.int32Array) | _, some (former@.uint32Array) | _, some (former@.float32Array) => do
      let (data, element) := match former with
        | .byteArray => (``ByteArray.data, ``UInt8)
        | .int32Array => (``Falkara.Kernel.Int32Array.data, ``Int32)
        | .uint32Array => (``Falkara.Kernel.Uint32Array.data, ``UInt32)
        | .float32Array => (``Falkara.Kernel.Float32Array.data, ``Float32)
        | _ => (``FloatArray.data, ``Float)
      let .array elements ← (literalOf environment packageNamespace name fuel
          (Lean.mkApp (Lean.mkConst ``List [.zero]) (Lean.mkConst element))
          (Lean.mkApp2 (Lean.mkConst ``Array.toList [.zero]) (Lean.mkConst element)
            (Lean.mkApp (Lean.mkConst data) expression))).mapError fun
          | .noValue .. => .noValue name type
          | refusal => refusal
        | throw (.noValue name type)
      return .typedArray former elements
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
      let mut rest := expression
      let mut elements := #[]
      for _ in [0:elementLimit] do
        match ← headOf environment rest with
        | .app (.app (.app (.const ``List.cons _) _) head) tail =>
          elements := elements.push
            (← literalOf environment packageNamespace name fuel elementType head)
          rest := tail
        | .app (.const ``List.nil _) _ => return .array elements.toList
        | _ => throw (.noValue name type)
      throw (.fuel expression)
    | _, _ => throw (.noValue name type)

end Translator.Lean.Evaluate

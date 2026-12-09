/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Binding.Effect.Rules
public import Core.Kernel
public import TypeScript.Syntax
import all Binding.Effect.Rules
import all Binding.Effect.Rules.Number
import all TypeScript.Template
import Init.Data.BitVec.Bitblast
import Lean.Elab.Tactic.Omega

/-! # Scalar numeric and 32-bit word intrinsic agreement -/

@[expose] public section

namespace Translator.JavaScript
open TypeScript

/-- Instantiate the Effect template at the given parameter names. -/
def emitted (p : Core.Primitive) (names : List String) : Option Expression := do
  let .implemented template _ := Effect.rule p | none
  (template.instantiate (names.map .identifier)).toOption

/-- Evaluate 32-bit word expressions (shifts mask distance to five bits). -/
def evalWord (x y : BitVec 32) : Expression → Option (BitVec 32)
  | .binary .bitwiseAnd (.identifier "x") (.identifier "y") => some (x &&& y)
  | .binary .bitwiseOr (.identifier "x") (.identifier "y") => some (x ||| y)
  | .binary .bitwiseExclusiveOr (.identifier "x") (.identifier "y") => some (x ^^^ y)
  | .unary .complement (.identifier "x") => some (~~~x)
  | .binary .shiftLeft (.identifier "x") (.identifier "y") => some (x <<< (y &&& 31))
  | .call (.member (.symbol (.global "Math")) "imul") [.identifier "x", .identifier "y"] =>
    some (x * y)
  | .binary .bitwiseOr (.identifier "x") (.literal (.number 0))
  | .binary .unsignedShiftRight (.identifier "x") (.literal (.number 0)) => some x
  | _ => none

/-- Evaluate scalar float intrinsics, number predicates, {lit}`clz32`, and {lit}`wordOfFloat`. -/
def evalScalar (x : Float) (u : UInt32) : Expression → Option (Float ⊕ Bool ⊕ Nat)
  | .call (.member (.symbol (.global "Math")) m) [.identifier "x"] => match m with
    | "fround" => some (.inl x.toFloat32.toFloat)
    | "trunc" => some (.inl (if x < 0 then x.ceil else x.floor))
    | "abs" => some (.inl x.abs) | "floor" => some (.inl x.floor)
    | "clz32" => some (.inr (.inr u.toBitVec.clz.toNat)) | _ => none
  | .identifier "x" => some (.inl x)
  | .call (.member (.symbol (.global "Number")) m) [.identifier "x"] =>
    let intg := x.isFinite && x == (if x < 0 then x.ceil else x.floor)
    match m with
    | "isInteger" => some (.inr (.inl intg)) | "isFinite" => some (.inr (.inl x.isFinite))
    | "isSafeInteger" => some (.inr (.inl (intg && x.abs ≤ 9007199254740991))) | _ => none
  | .binary .strictEquals (.binary .bitwiseOr (.identifier "x") (.literal (.number 0)))
      (.identifier "x") =>
    some (.inr (.inl ((UInt32.ofInt (x.toModel.unpack.toInt 0 0)).toInt32.toFloat == x)))
  | .binary .unsignedShiftRight (.identifier "x") (.literal (.number 0)) =>
    some (.inr (.inr (UInt32.ofInt (x.toModel.unpack.toInt 0 0)).toNat))
  | _ => none

/-- All 20 emitted scalar numeric intrinsics agree with their Lean specifications. -/
theorem numeric_intrinsics (x y : Int32) (f : Float) (f32 : Float32) (u : UInt32) :
    let runW := fun p ↦ (emitted p ["x", "y"]).bind (evalWord x.toBitVec y.toBitVec)
    let runS := fun p ↦ (emitted p ["x"]).bind (evalScalar f u)
    runW .int32And = some (x &&& y).toBitVec ∧ runW .int32Or = some (x ||| y).toBitVec ∧
    runW .int32Xor = some (x ^^^ y).toBitVec ∧ runW .int32Mul = some (x * y).toBitVec ∧
    runW .int32Complement = some (~~~x).toBitVec ∧ runW .int32ShiftLeft = some (x <<< y).toBitVec ∧
    (emitted .uint32ToInt32 ["x"]).bind (evalWord u.toBitVec 0) = some u.toInt32.toBitVec ∧
    (emitted .int32ToUInt32 ["x"]).bind (evalWord u.toInt32.toBitVec 0) = some u.toBitVec ∧
    runS .floatFround = some (.inl (Falkara.Kernel.fround f)) ∧
    runS .floatToFloat32 = some (.inl f.toFloat32.toFloat) ∧
    runS .floatTrunc = some (.inl (Falkara.Kernel.trunc f)) ∧
    runS .floatAbsolute = some (.inl f.abs) ∧ runS .floatFloor = some (.inl f.floor) ∧
    (emitted .float32ToFloat ["x"]).bind (evalScalar f32.toFloat u) = some (.inl f32.toFloat) ∧
    runS .floatIsFinite = some (.inr (.inl f.isFinite)) ∧
    runS .floatIsInteger = some (.inr (.inl (Falkara.Kernel.isInteger f))) ∧
    runS .floatIsSafeInteger = some (.inr (.inl (Falkara.Kernel.isSafeInteger f))) ∧
    runS .floatIsInt32 = some (.inr (.inl (Falkara.Kernel.isInt32 f))) ∧
    runS .uint32Clz = some (.inr (.inr (Falkara.Kernel.clz32 u))) ∧
    runS .wordOfFloat = some (.inr (.inr (Falkara.Kernel.wordOfFloat f).toNat)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  change some (x.toBitVec <<< (y.toBitVec &&& 31)) = some (x.toBitVec <<< y.toBitVec.smod 32)
  have hdist : y.toBitVec &&& 31 = y.toBitVec.smod 32 := by
    apply BitVec.toInt_inj.mp
    have cl : (y.toBitVec &&& 31).msb = false := by
      rw [BitVec.msb_and]; change (y.toBitVec.msb && false) = false; simp
    rw [BitVec.toInt_eq_toNat_of_msb cl, BitVec.toNat_and, BitVec.toInt_smod]
    change ((y.toBitVec.toNat &&& (2 ^ 5 - 1) : Nat) : Int) = y.toBitVec.toInt.fmod 32
    rw [Nat.and_two_pow_sub_one_eq_mod, Int.fmod_eq_emod_of_nonneg _ (by decide),
      BitVec.toInt_eq_msb_cond]
    split <;> omega
  rw [hdist]

end Translator.JavaScript

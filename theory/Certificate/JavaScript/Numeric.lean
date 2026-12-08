/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Binding.Effect.Rules
public import Core.Kernel
import all Binding.Effect.Rules
import all Binding.Effect.Rules.Number
import all TypeScript.Template
import Init.Data.BitVec.Bitblast
import Lean.Elab.Tactic.Omega

/-! # Numeric intrinsic calls

The functions in this module evaluate the concrete target expression written by a primitive
at scalar operands. Word operators compute the low 32 bits. The signed result interprets
these bits in two's complement. Binary32 rounding and binary64 observations use Lean's IEEE
operations. These checks cover the operation selected by the binding independently of the JIT.
-/

@[expose] public section

namespace Translator.JavaScript.Numeric
open TypeScript

/-- Instantiate the actual Effect template at the indicated parameters. -/
def emitted (p : Core.Primitive) (names : List String) : Option Expression := do
  let .implemented template _ := Effect.rule p | none
  (template.instantiate (names.map .identifier)).toOption


/-- Evaluate a primitive word expression on two 32-bit operands. The shift distance uses
the five low bits as required by ECMAScript. -/
def word (x y : BitVec 32) : Expression → Option (BitVec 32)
  | .binary .bitwiseAnd (.identifier "x") (.identifier "y") => some (x &&& y)
  | .binary .bitwiseOr (.identifier "x") (.identifier "y") => some (x ||| y)
  | .binary .bitwiseExclusiveOr (.identifier "x") (.identifier "y") => some (x ^^^ y)
  | .unary .complement (.identifier "x") => some (~~~x)
  | .binary .shiftLeft (.identifier "x") (.identifier "y") => some (x <<< (y &&& 31))
  | .binary .unsignedShiftRight (.identifier "x") (.identifier "y") => some (x >>> (y &&& 31))
  | .call (.member (.symbol (.global "Math")) "imul") [.identifier "x", .identifier "y"] =>
    some (x * y)
  | .binary .bitwiseOr (.identifier "x") (.literal (.number 0))
  | .binary .unsignedShiftRight (.identifier "x") (.literal (.number 0))
  | .identifier "x" => some x
  | _ => none

/-- Signed bitwise operations and multiplication have the same two's-complement result as Lean. -/
theorem signed_words (x y : Int32) :
    let run := fun p ↦ (emitted p ["x", "y"]).bind (word x.toBitVec y.toBitVec)
    run .int32And = some (x &&& y).toBitVec ∧ run .int32Or = some (x ||| y).toBitVec ∧
    run .int32Xor = some (x ^^^ y).toBitVec ∧ run .int32Mul = some (x * y).toBitVec ∧
    run .int32Complement = some (~~~x).toBitVec := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Reinterpreting signedness preserves the low word, including its sign bit. -/
theorem word_casts (x : UInt32) :
    (emitted .uint32ToInt32 ["x"]).bind (word x.toBitVec 0) = some x.toInt32.toBitVec ∧
    (emitted .int32ToUInt32 ["x"]).bind (word x.toInt32.toBitVec 0) = some x.toBitVec :=
  ⟨rfl, rfl⟩

/-- A masked shift distance equals signed remainder modulo 32 for all input bits. -/
private theorem distance (y : BitVec 32) : y &&& 31 = y.smod 32 := by
  apply BitVec.toInt_inj.mp
  have clear : (y &&& 31).msb = false := by
    rw [BitVec.msb_and]
    change (y.msb && false) = false
    simp
  rw [BitVec.toInt_eq_toNat_of_msb clear, BitVec.toNat_and, BitVec.toInt_smod]
  change ((y.toNat &&& (2 ^ 5 - 1) : Nat) : Int) = y.toInt.fmod 32
  rw [Nat.and_two_pow_sub_one_eq_mod, Int.fmod_eq_emod_of_nonneg _ (by decide),
    BitVec.toInt_eq_msb_cond]
  split <;> omega

/-- Even a negative signed shift distance selects the low five bits. -/
theorem signed_shift (x y : Int32) :
    (emitted .int32ShiftLeft ["x", "y"]).bind (word x.toBitVec y.toBitVec) =
      some (x <<< y).toBitVec := by
  change some (x.toBitVec <<< (y.toBitVec &&& 31)) = some (x.toBitVec <<< y.toBitVec.smod 32)
  rw [distance]

/-- Read the count of zero bits preceding the first one in a 32-bit word. -/
def leadingZeros (x : UInt32) : Expression → Option Nat
  | .call (.member (.symbol (.global "Math")) "clz32") [.identifier "x"] => some x.toBitVec.clz.toNat
  | _ => none

/-- The lowered bit-scan returns the Lean result, including 32 for the zero word. -/
theorem clz32 (x : UInt32) :
    (emitted .uint32Clz ["x"]).bind (leadingZeros x) = some (Falkara.Kernel.clz32 x) := by
  exact congrArg some (Eq.refl x.toBitVec.clz.toNat)

/-- Evaluate the scalar float intrinsics by their IEEE-754 operations. -/
def floating (x : Float) : Expression → Option Float
  | .call (.member (.symbol (.global "Math")) "fround") [.identifier "x"] => some x.toFloat32.toFloat
  | .call (.member (.symbol (.global "Math")) "trunc") [.identifier "x"] =>
    some (if x < 0 then x.ceil else x.floor)
  | .call (.member (.symbol (.global "Math")) "abs") [.identifier "x"] => some x.abs
  | .call (.member (.symbol (.global "Math")) "floor") [.identifier "x"] => some x.floor
  | .identifier "x" => some x
  | _ => none

/-- Binary32 rounding, widening, absolute value, floor, and truncation select the IEEE operation. -/
theorem float_operations (x : Float) (y : Float32) :
    let run := fun p ↦ (emitted p ["x"]).bind (floating x)
    run .floatFround = some (Falkara.Kernel.fround x) ∧
    run .floatToFloat32 = some x.toFloat32.toFloat ∧
    run .floatTrunc = some (Falkara.Kernel.trunc x) ∧
    run .floatAbsolute = some x.abs ∧ run .floatFloor = some x.floor ∧
    (emitted .float32ToFloat ["x"]).bind (floating y.toFloat) = some y.toFloat :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Number predicates on a binary64 operand. The safe-integer bound includes both endpoints. -/
def predicate (x : Float) : Expression → Option Bool
  | .call (.member (.symbol (.global "Number")) method) [.identifier "x"] =>
    let integral := x.isFinite && x == (if x < 0 then x.ceil else x.floor)
    match method with
    | "isInteger" => some integral
    | "isSafeInteger" => some (integral && x.abs ≤ 9007199254740991)
    | "isFinite" => some x.isFinite
    | _ => none
  | _ => none

/-- Each numeric predicate computes the Lean specification. -/
theorem predicates (x : Float) :
    let run := fun p ↦ (emitted p ["x"]).bind (predicate x)
    run .floatIsFinite = some x.isFinite ∧ run .floatIsInteger = some (Falkara.Kernel.isInteger x) ∧
    run .floatIsSafeInteger = some (Falkara.Kernel.isSafeInteger x) := ⟨rfl, rfl, rfl⟩

/-- ECMAScript first truncates a finite operand toward zero, sends nonfinite values to zero,
and reduces modulo the word size before an unsigned shift. -/
def unsignedFloatWord (x : Float) : Expression → Option UInt32
  | .binary .unsignedShiftRight (.identifier "x") (.literal (.number 0)) =>
    some (UInt32.ofInt (x.toModel.unpack.toInt 0 0))
  | _ => none

/-- The emitted unsigned cast agrees with binary64 truncation, including infinities and NaNs. -/
theorem lowered_wordOfFloat (x : Float) :
    (emitted .wordOfFloat ["x"]).bind (unsignedFloatWord x) = some (Falkara.Kernel.wordOfFloat x) := by
  change some (UInt32.ofInt (x.toModel.unpack.toInt 0 0)) = _
  unfold Falkara.Kernel.wordOfFloat
  rfl

/-- Compare the sign-extended low word with the original binary64 value, using IEEE equality. -/
def signedRoundTrip (x : Float) : Expression → Option Bool
  | .binary .strictEquals (.binary .bitwiseOr (.identifier "x") (.literal (.number 0)))
      (.identifier "x") =>
    some ((UInt32.ofInt (x.toModel.unpack.toInt 0 0)).toInt32.toFloat == x)
  | _ => none

/-- The signed fast-path predicate emitted by the translator tests the same round trip as Lean. -/
theorem lowered_isInt32 (x : Float) :
    (emitted .floatIsInt32 ["x"]).bind (signedRoundTrip x) = some (Falkara.Kernel.isInt32 x) := by
  change some ((UInt32.ofInt (x.toModel.unpack.toInt 0 0)).toInt32.toFloat == x) = _
  unfold Falkara.Kernel.isInt32 Falkara.Kernel.wordOfFloat
  rfl

end Translator.JavaScript.Numeric

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Semantics.Primitive
public import Semantics.Type

/-!
# Numeric Signatures

Each numeric operation has fixed argument and result types. Type inference reads the result of the
same signature that gives the denotation.
-/

@[expose] public section

namespace Translator.Core

/-- The result type, parameter types and meaning of an operation at fixed types. -/
abbrev FixedSignature (types : Types) :=
  (result : SemanticType) × (domains : SemanticTypes) ×
    domains.Denotation types (result.Denotation types)

/-- Gives the signature of a numeric or typed-array operation. -/
def Primitive.numericSignature? (types : Types) : Primitive → Option (FixedSignature types)
  | .integerOfNatural => some ⟨.integer, .ofList [.natural],
      (Primitive.denote.{0} .integerOfNatural).down⟩
  | .integerNegate => some ⟨.integer, .ofList [.integer],
      (Primitive.denote.{0} .integerNegate).down⟩
  | .integerAdd => some ⟨.integer, .ofList [.integer, .integer],
      (Primitive.denote.{0} .integerAdd).down⟩
  | .integerSub => some ⟨.integer, .ofList [.integer, .integer],
      (Primitive.denote.{0} .integerSub).down⟩
  | .integerMul => some ⟨.integer, .ofList [.integer, .integer],
      (Primitive.denote.{0} .integerMul).down⟩
  | .integerDiv => some ⟨.integer, .ofList [.integer, .integer],
      (Primitive.denote.{0} .integerDiv).down⟩
  | .integerMod => some ⟨.integer, .ofList [.integer, .integer],
      (Primitive.denote.{0} .integerMod).down⟩
  | .integerMin => some ⟨.integer, .ofList [.integer, .integer],
      (Primitive.denote.{0} .integerMin).down⟩
  | .integerMax => some ⟨.integer, .ofList [.integer, .integer],
      (Primitive.denote.{0} .integerMax).down⟩
  | .integerEquals => some ⟨.boolean, .ofList [.integer, .integer],
      fun (a b : ℤ) ↦ decide (a = b)⟩
  | .integerNotEquals => some ⟨.boolean, .ofList [.integer, .integer],
      fun (a b : ℤ) ↦ decide (a ≠ b)⟩
  | .integerLessThan => some ⟨.boolean, .ofList [.integer, .integer],
      fun (a b : ℤ) ↦ decide (a < b)⟩
  | .integerLessEqual => some ⟨.boolean, .ofList [.integer, .integer],
      fun (a b : ℤ) ↦ decide (a ≤ b)⟩
  | .integerToNatural => some ⟨.natural, .ofList [.integer],
      (Primitive.denote.{0} .integerToNatural).down⟩
  | .integerAbsolute => some ⟨.natural, .ofList [.integer],
      (Primitive.denote.{0} .integerAbsolute).down⟩
  | .uint8OfNatural => some ⟨.uint8, .ofList [.natural],
      (Primitive.denote.{0} .uint8OfNatural).down⟩
  | .uint8ToNatural => some ⟨.natural, .ofList [.uint8],
      (Primitive.denote.{0} .uint8ToNatural).down⟩
  | .uint8Add => some ⟨.uint8, .ofList [.uint8, .uint8],
      (Primitive.denote.{0} .uint8Add).down⟩
  | .uint8Sub => some ⟨.uint8, .ofList [.uint8, .uint8],
      (Primitive.denote.{0} .uint8Sub).down⟩
  | .uint8Mul => some ⟨.uint8, .ofList [.uint8, .uint8],
      (Primitive.denote.{0} .uint8Mul).down⟩
  | .uint8Div => some ⟨.uint8, .ofList [.uint8, .uint8],
      (Primitive.denote.{0} .uint8Div).down⟩
  | .uint8Mod => some ⟨.uint8, .ofList [.uint8, .uint8],
      (Primitive.denote.{0} .uint8Mod).down⟩
  | .uint8And => some ⟨.uint8, .ofList [.uint8, .uint8],
      (Primitive.denote.{0} .uint8And).down⟩
  | .uint8Or => some ⟨.uint8, .ofList [.uint8, .uint8],
      (Primitive.denote.{0} .uint8Or).down⟩
  | .uint8Xor => some ⟨.uint8, .ofList [.uint8, .uint8],
      (Primitive.denote.{0} .uint8Xor).down⟩
  | .uint8ShiftLeft => some ⟨.uint8, .ofList [.uint8, .uint8],
      (Primitive.denote.{0} .uint8ShiftLeft).down⟩
  | .uint8ShiftRight => some ⟨.uint8, .ofList [.uint8, .uint8],
      (Primitive.denote.{0} .uint8ShiftRight).down⟩
  | .uint8Complement => some ⟨.uint8, .ofList [.uint8],
      (Primitive.denote.{0} .uint8Complement).down⟩
  | .uint8Equals => some ⟨.boolean, .ofList [.uint8, .uint8],
      fun (a b : UInt8) ↦ decide (a = b)⟩
  | .uint8NotEquals => some ⟨.boolean, .ofList [.uint8, .uint8],
      fun (a b : UInt8) ↦ decide (a ≠ b)⟩
  | .uint8LessThan => some ⟨.boolean, .ofList [.uint8, .uint8],
      fun (a b : UInt8) ↦ decide (a < b)⟩
  | .uint8LessEqual => some ⟨.boolean, .ofList [.uint8, .uint8],
      fun (a b : UInt8) ↦ decide (a ≤ b)⟩
  | .uint8ToUInt32 => some ⟨.uint32, .ofList [.uint8],
      (Primitive.denote.{0} .uint8ToUInt32).down⟩
  | .uint32OfNatural => some ⟨.uint32, .ofList [.natural],
      (Primitive.denote.{0} .uint32OfNatural).down⟩
  | .uint32ToNatural => some ⟨.natural, .ofList [.uint32],
      (Primitive.denote.{0} .uint32ToNatural).down⟩
  | .uint32Add => some ⟨.uint32, .ofList [.uint32, .uint32],
      (Primitive.denote.{0} .uint32Add).down⟩
  | .uint32Sub => some ⟨.uint32, .ofList [.uint32, .uint32],
      (Primitive.denote.{0} .uint32Sub).down⟩
  | .uint32Mul => some ⟨.uint32, .ofList [.uint32, .uint32],
      (Primitive.denote.{0} .uint32Mul).down⟩
  | .uint32Div => some ⟨.uint32, .ofList [.uint32, .uint32],
      (Primitive.denote.{0} .uint32Div).down⟩
  | .uint32Mod => some ⟨.uint32, .ofList [.uint32, .uint32],
      (Primitive.denote.{0} .uint32Mod).down⟩
  | .uint32And => some ⟨.uint32, .ofList [.uint32, .uint32],
      (Primitive.denote.{0} .uint32And).down⟩
  | .uint32Or => some ⟨.uint32, .ofList [.uint32, .uint32],
      (Primitive.denote.{0} .uint32Or).down⟩
  | .uint32Xor => some ⟨.uint32, .ofList [.uint32, .uint32],
      (Primitive.denote.{0} .uint32Xor).down⟩
  | .uint32ShiftLeft => some ⟨.uint32, .ofList [.uint32, .uint32],
      (Primitive.denote.{0} .uint32ShiftLeft).down⟩
  | .uint32ShiftRight => some ⟨.uint32, .ofList [.uint32, .uint32],
      (Primitive.denote.{0} .uint32ShiftRight).down⟩
  | .uint32Complement => some ⟨.uint32, .ofList [.uint32],
      (Primitive.denote.{0} .uint32Complement).down⟩
  | .uint32Equals => some ⟨.boolean, .ofList [.uint32, .uint32],
      fun (a b : UInt32) ↦ decide (a = b)⟩
  | .uint32NotEquals => some ⟨.boolean, .ofList [.uint32, .uint32],
      fun (a b : UInt32) ↦ decide (a ≠ b)⟩
  | .uint32LessThan => some ⟨.boolean, .ofList [.uint32, .uint32],
      fun (a b : UInt32) ↦ decide (a < b)⟩
  | .uint32LessEqual => some ⟨.boolean, .ofList [.uint32, .uint32],
      fun (a b : UInt32) ↦ decide (a ≤ b)⟩
  | .uint32ToUInt8 => some ⟨.uint8, .ofList [.uint32],
      (Primitive.denote.{0} .uint32ToUInt8).down⟩
  | .floatOfNatural => some ⟨.float, .ofList [.natural],
      (Primitive.denote.{0} .floatOfNatural).down⟩
  | .floatNegate => some ⟨.float, .ofList [.float],
      (Primitive.denote.{0} .floatNegate).down⟩
  | .floatFloor => some ⟨.float, .ofList [.float],
      (Primitive.denote.{0} .floatFloor).down⟩
  | .floatCeil => some ⟨.float, .ofList [.float],
      (Primitive.denote.{0} .floatCeil).down⟩
  | .floatRound => some ⟨.float, .ofList [.float],
      (Primitive.denote.{0} .floatRound).down⟩
  | .floatSqrt => some ⟨.float, .ofList [.float],
      (Primitive.denote.{0} .floatSqrt).down⟩
  | .floatAbsolute => some ⟨.float, .ofList [.float],
      (Primitive.denote.{0} .floatAbsolute).down⟩
  | .floatAdd => some ⟨.float, .ofList [.float, .float],
      (Primitive.denote.{0} .floatAdd).down⟩
  | .floatSub => some ⟨.float, .ofList [.float, .float],
      (Primitive.denote.{0} .floatSub).down⟩
  | .floatMul => some ⟨.float, .ofList [.float, .float],
      (Primitive.denote.{0} .floatMul).down⟩
  | .floatDiv => some ⟨.float, .ofList [.float, .float],
      (Primitive.denote.{0} .floatDiv).down⟩
  | .floatMin => some ⟨.float, .ofList [.float, .float],
      (Primitive.denote.{0} .floatMin).down⟩
  | .floatMax => some ⟨.float, .ofList [.float, .float],
      (Primitive.denote.{0} .floatMax).down⟩
  | .floatLessThan => some ⟨.boolean, .ofList [.float, .float],
      fun (a b : Float) ↦ decide (a < b)⟩
  | .floatLessEqual => some ⟨.boolean, .ofList [.float, .float],
      fun (a b : Float) ↦ decide (a ≤ b)⟩
  | .floatEquals => some ⟨.boolean, .ofList [.float, .float],
      (Primitive.denote.{0} .floatEquals).down⟩
  | .floatNotEquals => some ⟨.boolean, .ofList [.float, .float],
      (Primitive.denote.{0} .floatNotEquals).down⟩
  | .floatToUInt8 => some ⟨.uint8, .ofList [.float],
      (Primitive.denote.{0} .floatToUInt8).down⟩
  | .floatToUInt32 => some ⟨.uint32, .ofList [.float],
      (Primitive.denote.{0} .floatToUInt32).down⟩
  | .byteArrayEmpty => some ⟨.byteArray, .ofList [],
      (Primitive.denote.{0} .byteArrayEmpty).down⟩
  | .byteArrayOfArray => some ⟨.byteArray, .ofList [.array .uint8],
      fun values ↦ (Primitive.denote.{0} .byteArrayOfArray).down values.toArray⟩
  | .byteArraySize => some ⟨.natural, .ofList [.byteArray],
      (Primitive.denote.{0} .byteArraySize).down⟩
  | .byteArrayGet => some ⟨.uint8, .ofList [.byteArray, .natural],
      (Primitive.denote.{0} .byteArrayGet).down⟩
  | .byteArrayPush => some ⟨.byteArray, .ofList [.byteArray, .uint8],
      (Primitive.denote.{0} .byteArrayPush).down⟩
  | .byteArraySet => some ⟨.byteArray, .ofList [.byteArray, .natural, .uint8],
      (Primitive.denote.{0} .byteArraySet).down⟩
  | .floatArrayEmpty => some ⟨.floatArray, .ofList [],
      (Primitive.denote.{0} .floatArrayEmpty).down⟩
  | .floatArrayOfArray => some ⟨.floatArray, .ofList [.array .float],
      fun values ↦ (Primitive.denote.{0} .floatArrayOfArray).down values.toArray⟩
  | .floatArraySize => some ⟨.natural, .ofList [.floatArray],
      (Primitive.denote.{0} .floatArraySize).down⟩
  | .floatArrayGet => some ⟨.float, .ofList [.floatArray, .natural],
      (Primitive.denote.{0} .floatArrayGet).down⟩
  | .floatArrayPush => some ⟨.floatArray, .ofList [.floatArray, .float],
      (Primitive.denote.{0} .floatArrayPush).down⟩
  | .floatArraySet => some ⟨.floatArray, .ofList [.floatArray, .natural, .float],
      (Primitive.denote.{0} .floatArraySet).down⟩
  | _ => none

end Translator.Core

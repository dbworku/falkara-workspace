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
def Primitive.numericSignature? (types : Types) (primitive : Primitive) :
    Option (FixedSignature types) :=
  let comparison (domain : SemanticType)
      (test : domain.Denotation types → domain.Denotation types → Bool) :
      Option (FixedSignature types) :=
    some ⟨.boolean, .ofList [domain, domain], test⟩
  let read : (p : Primitive) → p.Denotation.{0} → Option (FixedSignature types)
    | .integerOfNatural =>
      fun meaning ↦ some ⟨.integer, .ofList [.natural], meaning.down⟩
    | .integerNegate =>
      fun meaning ↦ some ⟨.integer, .ofList [.integer], meaning.down⟩
    | .integerAdd | .integerSub | .integerMul | .integerDiv | .integerMod | .integerMin
    | .integerMax =>
      fun meaning ↦ some ⟨.integer, .ofList [.integer, .integer], meaning.down⟩
    | .integerEquals => fun _ ↦ comparison .integer (fun (a b : ℤ) ↦ decide (a = b))
    | .integerNotEquals => fun _ ↦ comparison .integer (fun (a b : ℤ) ↦ decide (a ≠ b))
    | .integerLessThan => fun _ ↦ comparison .integer (fun (a b : ℤ) ↦ decide (a < b))
    | .integerLessEqual => fun _ ↦ comparison .integer (fun (a b : ℤ) ↦ decide (a ≤ b))
    | .integerToNatural | .integerAbsolute =>
      fun meaning ↦ some ⟨.natural, .ofList [.integer], meaning.down⟩
    | .uint8OfNatural =>
      fun meaning ↦ some ⟨.uint8, .ofList [.natural], meaning.down⟩
    | .uint8ToNatural =>
      fun meaning ↦ some ⟨.natural, .ofList [.uint8], meaning.down⟩
    | .uint8Add | .uint8Sub | .uint8Mul | .uint8Div | .uint8Mod | .uint8And | .uint8Or
    | .uint8Xor | .uint8ShiftLeft | .uint8ShiftRight =>
      fun meaning ↦ some ⟨.uint8, .ofList [.uint8, .uint8], meaning.down⟩
    | .uint8Complement =>
      fun meaning ↦ some ⟨.uint8, .ofList [.uint8], meaning.down⟩
    | .uint8Equals => fun _ ↦ comparison .uint8 (fun (a b : UInt8) ↦ decide (a = b))
    | .uint8NotEquals => fun _ ↦ comparison .uint8 (fun (a b : UInt8) ↦ decide (a ≠ b))
    | .uint8LessThan => fun _ ↦ comparison .uint8 (fun (a b : UInt8) ↦ decide (a < b))
    | .uint8LessEqual => fun _ ↦ comparison .uint8 (fun (a b : UInt8) ↦ decide (a ≤ b))
    | .uint8ToUInt32 =>
      fun meaning ↦ some ⟨.uint32, .ofList [.uint8], meaning.down⟩
    | .uint32OfNatural =>
      fun meaning ↦ some ⟨.uint32, .ofList [.natural], meaning.down⟩
    | .uint32ToNatural =>
      fun meaning ↦ some ⟨.natural, .ofList [.uint32], meaning.down⟩
    | .uint32Add | .uint32Sub | .uint32Mul | .uint32Div | .uint32Mod | .uint32And | .uint32Or
    | .uint32Xor | .uint32ShiftLeft | .uint32ShiftRight =>
      fun meaning ↦ some ⟨.uint32, .ofList [.uint32, .uint32], meaning.down⟩
    | .uint32Complement =>
      fun meaning ↦ some ⟨.uint32, .ofList [.uint32], meaning.down⟩
    | .uint32Equals => fun _ ↦ comparison .uint32 (fun (a b : UInt32) ↦ decide (a = b))
    | .uint32NotEquals => fun _ ↦ comparison .uint32 (fun (a b : UInt32) ↦ decide (a ≠ b))
    | .uint32LessThan => fun _ ↦ comparison .uint32 (fun (a b : UInt32) ↦ decide (a < b))
    | .uint32LessEqual => fun _ ↦ comparison .uint32 (fun (a b : UInt32) ↦ decide (a ≤ b))
    | .uint32ToUInt8 =>
      fun meaning ↦ some ⟨.uint8, .ofList [.uint32], meaning.down⟩
    | .floatOfNatural =>
      fun meaning ↦ some ⟨.float, .ofList [.natural], meaning.down⟩
    | .floatNegate | .floatFloor | .floatCeil | .floatRound | .floatSqrt | .floatAbsolute =>
      fun meaning ↦ some ⟨.float, .ofList [.float], meaning.down⟩
    | .floatAdd | .floatSub | .floatMul | .floatDiv | .floatMin | .floatMax =>
      fun meaning ↦ some ⟨.float, .ofList [.float, .float], meaning.down⟩
    | .floatLessThan => fun _ ↦ comparison .float (fun (a b : Float) ↦ decide (a < b))
    | .floatLessEqual => fun _ ↦ comparison .float (fun (a b : Float) ↦ decide (a ≤ b))
    | .floatEquals | .floatNotEquals =>
      fun meaning ↦ some ⟨.boolean, .ofList [.float, .float], meaning.down⟩
    | .floatToUInt8 =>
      fun meaning ↦ some ⟨.uint8, .ofList [.float], meaning.down⟩
    | .floatToUInt32 =>
      fun meaning ↦ some ⟨.uint32, .ofList [.float], meaning.down⟩
    | .byteArrayEmpty =>
      fun meaning ↦ some ⟨.byteArray, .ofList [], meaning.down⟩
    | .byteArrayOfArray =>
      fun meaning ↦ some ⟨.byteArray, .ofList [.array .uint8],
        fun values ↦ meaning.down values.toArray⟩
    | .byteArraySize =>
      fun meaning ↦ some ⟨.natural, .ofList [.byteArray], meaning.down⟩
    | .byteArrayGet =>
      fun meaning ↦ some ⟨.uint8, .ofList [.byteArray, .natural], meaning.down⟩
    | .byteArrayPush =>
      fun meaning ↦ some ⟨.byteArray, .ofList [.byteArray, .uint8], meaning.down⟩
    | .byteArraySet =>
      fun meaning ↦ some ⟨.byteArray, .ofList [.byteArray, .natural, .uint8], meaning.down⟩
    | .floatArrayEmpty =>
      fun meaning ↦ some ⟨.floatArray, .ofList [], meaning.down⟩
    | .floatArrayOfArray =>
      fun meaning ↦ some ⟨.floatArray, .ofList [.array .float],
        fun values ↦ meaning.down values.toArray⟩
    | .floatArraySize =>
      fun meaning ↦ some ⟨.natural, .ofList [.floatArray], meaning.down⟩
    | .floatArrayGet =>
      fun meaning ↦ some ⟨.float, .ofList [.floatArray, .natural], meaning.down⟩
    | .floatArrayPush =>
      fun meaning ↦ some ⟨.floatArray, .ofList [.floatArray, .float], meaning.down⟩
    | .floatArraySet =>
      fun meaning ↦ some ⟨.floatArray, .ofList [.floatArray, .natural, .float], meaning.down⟩
    | _ => fun _ ↦ none
  read primitive primitive.denote

end Translator.Core

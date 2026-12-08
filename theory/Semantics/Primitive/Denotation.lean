/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Kernel

public import Core.Vocabulary
public import Falkara.Simulation.MonadicResumption

/-!
# Denotation

The module defines the type of the value of Lean that every primitive of the core stands for, a
function of its type parameters where the value is polymorphic.

## Implementation Notes

The primitives take values of different types, so the meaning of a primitive is a value of a type
that the primitive gives, a dependent function rather than a function into one type. A primitive
whose value is polymorphic, such as the map of a stream, means the whole family of its values, a
function of its type parameters, each an explicit parameter in the order in which its constant of
Lean takes it as an implicit one, so a reading instantiates the family at the types of a term, and
every type parameter lies in one universe, as the streams and the resumptions in a monad of the
theory take theirs.

A family over types lies one universe above them, while a primitive of fixed types, such as the
sum of two rational numbers, gives a value of a type in the lowest universe, which Lean lifts to
the universe of the families by {name}`ULift`, as the universes of Lean are not cumulative.
-/

@[expose] public section

namespace Translator.Core

universe u

/-- Gives the type of the value of Lean that a primitive stands for, a function of its type
parameters where the value is polymorphic. -/
def Primitive.Denotation : Primitive → Type (u + 1)
  | .rationalLiteral => ULift (ℕ → Rat)
  | .rationalNegate => ULift (Rat → Rat)
  | .rationalAdd | .rationalSubtract | .rationalMultiply | .rationalQuotient | .rationalMinimum
  | .rationalMaximum => ULift (Rat → Rat → Rat)
  | .optionSome => (α : Type u) → α → Option α
  | .optionNone => (α : Type u) → Option α
  | .streamMap => (α β : Type u) → (α → β) → Stream' α → Stream' β
  | .sequenceMap => (α β : Type u) → (α → β) → Stream'.Seq α → Stream'.Seq β
  | .streamZip => (α β δ : Type u) → (α → β → δ) → Stream' α → Stream' β → Stream' δ
  | .streamCons => (α : Type u) → α → Stream' α → Stream' α
  | .streamTail => (α : Type u) → Stream' α → Stream' α
  | .sequenceDestruct => (α : Type u) → Stream'.Seq α → Option (Stream'.Seq1 α)
  | .streamConst => (α : Type u) → α → Stream' α
  | .sequenceNil => (α : Type u) → Stream'.Seq α
  | .sequenceCons => (α : Type u) → α → Stream'.Seq α → Stream'.Seq α
  | .optionMap => (α β : Type u) → (α → β) → Option α → Option β
  | .streamUnfold => (α β : Type u) → (α → β × α) → α → Stream' β
  | .sequenceUnfold => (α β : Type u) → (β → Option (α × β)) → β → Stream'.Seq α
  | .sumGetRight => (α β : Type u) → α ⊕ β → Option β
  | .sumRight => (α β : Type u) → β → α ⊕ β
  | .streamMapAccum => (σ α β : Type u) → (σ → α → β × σ) → σ → Stream' α → Stream' β
  | .streamScan => (σ α : Type u) → (σ → α → σ) → σ → Stream' α → Stream' σ
  | .monadPure => (m : Type u → Type u) → [Monad m] → (α : Type u) → α → m α
  | .monadMap => (m : Type u → Type u) → [Monad m] → (α β : Type u) → (α → β) → m α → m β
  | .monadBind => (m : Type u → Type u) → [Monad m] → (α β : Type u) → m α → (α → m β) → m β
  | .computationFail =>
    (ε : Type u) → (m : Type u → Type u) → [MonadExcept ε m] → (α : Type u) → ε → m α
  | .monadicStreamUnfold => (m : Type u → Type u) → [Monad m] → (σ β : Type u) →
    (σ → m (β × σ)) → σ → Falkara.Simulation.MonadicStream m β
  | .monadicStreamUnfoldOption => (m : Type u → Type u) → [Monad m] → (σ β : Type u) →
    (σ → m (Option (β × σ))) → σ → Falkara.Simulation.MonadicStream m β
  | .monadicStreamMapAccum => (m : Type u → Type u) → [Monad m] → (σ α β : Type u) →
    (σ → α → m (β × σ)) → σ → Stream' α → Falkara.Simulation.MonadicStream m β
  | .monadicStreamScan => (m : Type u → Type u) → [Monad m] → (σ α : Type u) →
    (σ → α → m σ) → σ → Stream' α → Falkara.Simulation.MonadicStream m σ
  | .monadicStreamMap => (m : Type u → Type u) → [Monad m] → (α β : Type u) →
    (α → β) → Falkara.Simulation.MonadicStream m α → Falkara.Simulation.MonadicStream m β
  | .optionGetD => (α : Type u) → Option α → α → α
  | .sumMap => (ε α β : Type u) → (α → β) → ε ⊕ α → ε ⊕ β
  | .sumLeft => (α β : Type u) → α → α ⊕ β
  | .resumptionUnfold => (α β σ : Type u) →
    (σ → β ⊕ (α × σ)) → σ → Falkara.Simulation.Resumption α β
  | .monadicResumptionUnfold => (m : Type u → Type u) → [Monad m] → (α β σ : Type u) →
    (σ → m (β ⊕ (α × σ))) → σ → Falkara.Simulation.MonadicResumption m α β
  | .rationalDivide => ULift (Rat → Rat → Option Rat)
  | .rationalLessThan | .rationalLessEqual | .rationalEquals => ULift (Rat → Rat → Prop)
  | .booleanOr | .booleanAnd | .booleanImplies | .booleanExclusiveOr | .booleanEquivalent
  | .booleanDifference => ULift (Bool → Bool → Bool)
  | .booleanCond => (α : Type u) → Bool → α → α → α
  | .optionMap₂ => (α β γ : Type u) → (α → β → γ) → Option α → Option β → Option γ
  | .monadMap₂ => (m : Type u → Type u) → [Monad m] → (α β γ : Type u) →
    (α → β → γ) → m α → m β → m γ
  | .resumptionOutputs => (α β : Type u) → Falkara.Simulation.Resumption α β → Stream'.Seq α
  | .monadicResumptionOutputs => (m : Type u → Type u) → [Monad m] → (α β : Type u) →
    Falkara.Simulation.MonadicResumption m α β → Falkara.Simulation.MonadicStream m α
  | .booleanTrue | .booleanFalse => ULift Bool
  | .stringCharacters => ULift (String → List Char)
  | .stringOfCharacters => ULift (List Char → String)
  | .arrayLength => (α : Type u) → List α → ℕ
  | .booleanNot => ULift (Bool → Bool)
  | .arrayEvery => (α : Type u) → List α → (α → Bool) → Bool
  | .arrayContains => (α : Type u) → [BEq α] → List α → α → Bool
  | .arrayHead => (α : Type u) → List α → Option α
  | .arrayLast => (α : Type u) → List α → Option α
  | .optionAny => (α : Type u) → (α → Bool) → Option α → Bool
  | .arrayTakeWhile => (α : Type u) → (α → Bool) → List α → List α
  | .arrayMap => (α β : Type u) → (α → β) → List α → List β
  | .characterToUpper => ULift (Char → Char)
  | .characterEquals | .characterNotEquals => ULift (Char → Char → Bool)
  | .naturalLessEqual | .naturalEquals | .naturalNotEquals | .naturalLessThan =>
    ULift (ℕ → ℕ → Prop)
  | .naturalAdd | .naturalSub | .naturalMul | .naturalMin | .naturalMax | .naturalDiv
  | .naturalMod => ULift (ℕ → ℕ → ℕ)
  | .arrayFoldl => (α β : Type u) → (α → β → α) → α → List β → α
  | .stringPush => ULift (String → Char → String)
  | .integerOfNatural => ULift (ℕ → ℤ)
  | .integerNegate => ULift (ℤ → ℤ)
  | .integerAdd | .integerSub | .integerMul | .integerDiv | .integerMod | .integerMin
  | .integerMax => ULift (ℤ → ℤ → ℤ)
  | .integerEquals | .integerNotEquals | .integerLessThan | .integerLessEqual =>
    ULift (ℤ → ℤ → Prop)
  | .integerToNatural | .integerAbsolute => ULift (ℤ → ℕ)
  | .uint8OfNatural => ULift (ℕ → UInt8)
  | .uint8ToNatural => ULift (UInt8 → ℕ)
  | .uint8Add | .uint8Sub | .uint8Mul | .uint8Div | .uint8Mod | .uint8And | .uint8Or | .uint8Xor
  | .uint8ShiftLeft | .uint8ShiftRight => ULift (UInt8 → UInt8 → UInt8)
  | .uint8Complement => ULift (UInt8 → UInt8)
  | .uint8Equals | .uint8NotEquals | .uint8LessThan | .uint8LessEqual =>
    ULift (UInt8 → UInt8 → Prop)
  | .uint8ToUInt32 => ULift (UInt8 → UInt32)
  | .uint32OfNatural => ULift (ℕ → UInt32)
  | .uint32ToNatural => ULift (UInt32 → ℕ)
  | .uint32Add | .uint32Sub | .uint32Mul | .uint32Div | .uint32Mod | .uint32And | .uint32Or
  | .uint32Xor | .uint32ShiftLeft | .uint32ShiftRight => ULift (UInt32 → UInt32 → UInt32)
  | .uint32Complement => ULift (UInt32 → UInt32)
  | .uint32Equals | .uint32NotEquals | .uint32LessThan | .uint32LessEqual =>
    ULift (UInt32 → UInt32 → Prop)
  | .uint32ToUInt8 => ULift (UInt32 → UInt8)
  | .floatOfNatural => ULift (ℕ → Float)
  | .floatNegate | .floatFloor | .floatCeil | .floatRound | .floatSqrt | .floatAbsolute =>
    ULift (Float → Float)
  | .floatAdd | .floatSub | .floatMul | .floatDiv | .floatMin | .floatMax =>
    ULift (Float → Float → Float)
  | .floatLessThan | .floatLessEqual => ULift (Float → Float → Prop)
  | .floatEquals | .floatNotEquals => ULift (Float → Float → Bool)
  | .floatToUInt8 => ULift (Float → UInt8)
  | .floatToUInt32 => ULift (Float → UInt32)
  | .byteArrayEmpty => ULift ByteArray
  | .byteArrayOfArray => ULift (Array UInt8 → ByteArray)
  | .byteArraySize => ULift (ByteArray → ℕ)
  | .byteArrayGet => ULift (ByteArray → ℕ → UInt8)
  | .byteArrayPush => ULift (ByteArray → UInt8 → ByteArray)
  | .byteArraySet => ULift (ByteArray → ℕ → UInt8 → ByteArray)
  | .floatArrayEmpty => ULift FloatArray
  | .floatArrayOfArray => ULift (Array Float → FloatArray)
  | .floatArraySize => ULift (FloatArray → ℕ)
  | .floatArrayGet => ULift (FloatArray → ℕ → Float)
  | .floatArrayPush => ULift (FloatArray → Float → FloatArray)
  | .floatArraySet => ULift (FloatArray → ℕ → Float → FloatArray)
  | .floatFround => ULift (Float → Float)
  | .floatTrunc => ULift (Float → Float)
  | .floatIsFinite => ULift (Float → Bool)
  | .wordOfFloat => ULift (Float → UInt32)
  | .floatIsInt32 => ULift (Float → Bool)
  | .floatIsInteger => ULift (Float → Bool)
  | .floatIsSafeInteger => ULift (Float → Bool)
  | .uint32Clz => ULift (UInt32 → Nat)
  | .floatToFloat32 => ULift (Float → Float32)
  | .float32ToFloat => ULift (Float32 → Float)
  | .uint32ToInt32 => ULift (UInt32 → Int32)
  | .int32ToUInt32 => ULift (Int32 → UInt32)
  | .int32ToInt => ULift (Int32 → Int)
  | .int32And => ULift (Int32 → Int32 → Int32)
  | .int32Or => ULift (Int32 → Int32 → Int32)
  | .int32Xor => ULift (Int32 → Int32 → Int32)
  | .int32ShiftLeft => ULift (Int32 → Int32 → Int32)
  | .int32Mul => ULift (Int32 → Int32 → Int32)
  | .int32Complement => ULift (Int32 → Int32)
  | .byteArrayIndexOf => ULift (ByteArray → UInt8 → Nat → Int)
  | .byteArraySubview => ULift (ByteArray → Nat → Nat → ByteArray)
  | .int32ArrayGet => ULift (Falkara.Kernel.Int32Array → Nat → Int32)
  | .int32ArraySize => ULift (Falkara.Kernel.Int32Array → Nat)
  | .int32ArrayOfArray => ULift (Array Int32 → Falkara.Kernel.Int32Array)
  | .uint32ArrayGet => ULift (Falkara.Kernel.Uint32Array → Nat → UInt32)
  | .uint32ArraySize => ULift (Falkara.Kernel.Uint32Array → Nat)
  | .uint32ArrayOfArray => ULift (Array UInt32 → Falkara.Kernel.Uint32Array)
  | .float32ArrayGet => ULift (Falkara.Kernel.Float32Array → Nat → Float32)
  | .float32ArraySize => ULift (Falkara.Kernel.Float32Array → Nat)
  | .float32ArrayOfArray => ULift (Array Float32 → Falkara.Kernel.Float32Array)
  | .forRangeFold => (σ : Type u) → Nat → Nat → Nat → σ → (σ → Nat → σ) → σ
  | .whileState => (σ : Type u) → Nat → σ → (σ → Bool) → (σ → σ) → σ
  | .buildUint8Array => ULift (Nat → (Nat → UInt8) → ByteArray)
  | .buildFloat64Array => ULift (Nat → (Nat → Float) → FloatArray)
  | .buildInt32Array => ULift (Nat → (Nat → Int32) → Falkara.Kernel.Int32Array)
  | .buildUint32Array => ULift (Nat → (Nat → UInt32) → Falkara.Kernel.Uint32Array)
  | .buildFloat32Array => ULift (Nat → (Nat → Float32) → Falkara.Kernel.Float32Array)
  | .foldFloat64Rows => (ρ : Type u) → Nat → Nat → Float → (Nat → ρ) →
      (ρ → Float → Nat → Float) → FloatArray
  | .foldByteExits => (σ α : Type u) → ByteArray → σ → (σ → UInt8) → (σ → Nat → σ) → (σ → α) → α
  | .scatterInt32 => (σ α : Type u) → Nat → Nat → Nat → σ → (σ → Nat → σ) →
      (σ → Bool) → (σ → Nat) → (σ → Int32 → Int32 × σ) → (σ → Falkara.Kernel.Int32Array → α) → α
  | .whileResult => (σ α : Type u) → Nat → σ → (σ → Bool) → (σ → σ) → (σ → α) → α
  | .samplesOfArray => ULift (FloatArray → Falkara.Kernel.Samples)
  | .sampleGet => ULift (Falkara.Kernel.Samples → Nat → Float)
  | .foldByteSet => (σ α : Type u) → ByteArray → Nat → σ → (σ → Array UInt8) → (σ → Nat →
      UInt8 → σ) → (σ → α) → α
  | .byteRecords => (σ : Type u) → ByteArray → Nat → σ → (σ → Array UInt8) → (σ → Nat →
      UInt8 → σ) → (σ → Nat → UInt8 → Bool) → (σ → Nat → UInt8 → UInt32 × UInt32 × UInt32) →
      Falkara.Kernel.Uint32Array
  | .denseRows => ULift (Nat → Nat → (Falkara.Kernel.Samples → Nat → Float) →
      (Falkara.Kernel.Samples → Nat → Nat → Float) →
      (Float → Float → Float × Float × Bool) → Falkara.Kernel.Float64Writer)
  | .scatterRows => ULift (Nat → Nat → Nat → Nat → (Falkara.Kernel.Samples → Nat → Nat →
      Float) → (Falkara.Kernel.Samples → Nat → Nat → Float) →
      (Float → Float → Float × Float × Bool) → Falkara.Kernel.Float64Writer)
  | .writtenCells => ULift (Falkara.Kernel.Float64Writer → Falkara.Kernel.Samples → Nat →
      Nat → FloatArray)
  | .recordWriter => (σ : Type u) → Nat → σ → (σ → Array UInt8) → (σ → Nat → UInt8 → UInt32) →
      (σ → Nat → UInt32 → σ) → (σ → Nat → UInt32 → Bool) →
      (σ → Nat → UInt32 → UInt32 × UInt32 × UInt32) → (σ → UInt32) → Falkara.Kernel.RecordWriter
  | .writtenWords =>
    ULift (Falkara.Kernel.RecordWriter → ByteArray → Nat → Falkara.Kernel.Uint32Array)
  | .arrayGet => (α : Type u) → Array α → ℕ → α → α
  | .arrayGetOption => (α : Type u) → Array α → ℕ → Option α
  | .arraySize => (α : Type u) → Array α → ℕ

end Translator.Core

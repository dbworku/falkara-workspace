/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Vocabulary
public import Falkara.Presentation.Rational
public import Falkara.Simulation.MonadicResumption

/-!
# Primitive

The module defines the meaning of every primitive of the core, the value of Lean that the primitive
stands for, such as the sum of two rational numbers or the accumulating map of a stream, by cases
on the primitive, with the type of that value.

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

An operation of a monad holds at every monad, whatever class its constant of Lean asks for, such as
{name}`Pure` for the value of a computation, as the core states every function in a monad for a
monad, and a failure holds at every monad that fails with a type, as its constant asks for no
more.

Whether a natural number is at most another, less than another, equal to another, or different from
another means the proposition, as Lean states the order and the equality of the natural numbers by a
proposition that a reading decides, and the difference of two natural numbers is the truncated
difference of Lean, 0 where the subtrahend is the greater.

The material implication, the exclusive or, and the equivalence of two booleans mean the Heyting
implication, the symmetric difference, and the bi-implication of the Boolean algebra of the
booleans of Mathlib, which are those of logic at the booleans.

The map of a sum is the map of the functor of the sums of Mathlib, rather than the map of both
summands, {name}`Sum.map`, with the identity on the left summand, as the two are equal at every
sum but not by definition.
-/

@[expose] public section

namespace Translator.Core

universe u

/-- Gives the type of the value of Lean that a primitive stands for, a function of its type
parameters where the value is polymorphic. -/
def Primitive.Denotation : Primitive → Type (u + 1)
  | .rationalLiteral => ULift (ℕ → Rat)
  | .rationalNegate => ULift (Rat → Rat)
  | .rationalAdd => ULift (Rat → Rat → Rat)
  | .rationalSubtract => ULift (Rat → Rat → Rat)
  | .rationalMultiply => ULift (Rat → Rat → Rat)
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
  | .rationalQuotient => ULift (Rat → Rat → Rat)
  | .rationalMinimum => ULift (Rat → Rat → Rat)
  | .rationalMaximum => ULift (Rat → Rat → Rat)
  | .rationalLessThan => ULift (Rat → Rat → Prop)
  | .rationalLessEqual => ULift (Rat → Rat → Prop)
  | .rationalEquals => ULift (Rat → Rat → Prop)
  | .booleanOr => ULift (Bool → Bool → Bool)
  | .booleanCond => (α : Type u) → Bool → α → α → α
  | .optionMap₂ => (α β γ : Type u) → (α → β → γ) → Option α → Option β → Option γ
  | .monadMap₂ => (m : Type u → Type u) → [Monad m] → (α β γ : Type u) →
    (α → β → γ) → m α → m β → m γ
  | .resumptionOutputs => (α β : Type u) → Falkara.Simulation.Resumption α β → Stream'.Seq α
  | .monadicResumptionOutputs => (m : Type u → Type u) → [Monad m] → (α β : Type u) →
    Falkara.Simulation.MonadicResumption m α β → Falkara.Simulation.MonadicStream m α
  | .booleanTrue => ULift Bool
  | .booleanFalse => ULift Bool
  | .stringCharacters => ULift (String → List Char)
  | .stringOfCharacters => ULift (List Char → String)
  | .arrayLength => (α : Type u) → List α → ℕ
  | .naturalLessEqual => ULift (ℕ → ℕ → Prop)
  | .booleanAnd => ULift (Bool → Bool → Bool)
  | .booleanNot => ULift (Bool → Bool)
  | .booleanImplies => ULift (Bool → Bool → Bool)
  | .booleanExclusiveOr => ULift (Bool → Bool → Bool)
  | .booleanEquivalent => ULift (Bool → Bool → Bool)
  | .booleanDifference => ULift (Bool → Bool → Bool)
  | .arrayEvery => (α : Type u) → List α → (α → Bool) → Bool
  | .arrayContains => (α : Type u) → [BEq α] → List α → α → Bool
  | .arrayHead => (α : Type u) → List α → Option α
  | .arrayLast => (α : Type u) → List α → Option α
  | .optionAny => (α : Type u) → (α → Bool) → Option α → Bool
  | .arrayTakeWhile => (α : Type u) → (α → Bool) → List α → List α
  | .arrayMap => (α β : Type u) → (α → β) → List α → List β
  | .characterToUpper => ULift (Char → Char)
  | .characterEquals => ULift (Char → Char → Bool)
  | .characterNotEquals => ULift (Char → Char → Bool)
  | .naturalEquals => ULift (ℕ → ℕ → Prop)
  | .naturalNotEquals => ULift (ℕ → ℕ → Prop)
  | .naturalLessThan => ULift (ℕ → ℕ → Prop)
  | .naturalAdd => ULift (ℕ → ℕ → ℕ)
  | .naturalSub => ULift (ℕ → ℕ → ℕ)
  | .naturalMul => ULift (ℕ → ℕ → ℕ)
  | .naturalMin => ULift (ℕ → ℕ → ℕ)
  | .naturalMax => ULift (ℕ → ℕ → ℕ)
  | .arrayFoldl => (α β : Type u) → (α → β → α) → α → List β → α
  | .stringPush => ULift (String → Char → String)
  | .naturalDiv | .naturalMod => ULift (ℕ → ℕ → ℕ)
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
  | .arrayGet => (α : Type u) → [Inhabited α] → Array α → ℕ → α
  | .arrayGetOption => (α : Type u) → Array α → ℕ → Option α
  | .arraySize => (α : Type u) → Array α → ℕ

/-- Gives the value of Lean that a primitive stands for. -/
def Primitive.denote : (primitive : Primitive) → primitive.Denotation.{u}
  | .rationalLiteral => ULift.up fun n ↦ (n : Rat)
  | .rationalNegate => ULift.up fun x ↦ -x
  | .rationalAdd => ULift.up fun x y ↦ x + y
  | .rationalSubtract => ULift.up fun x y ↦ x - y
  | .rationalMultiply => ULift.up fun x y ↦ x * y
  | .optionSome => @Option.some
  | .optionNone => @Option.none
  | .streamMap => @Stream'.map
  | .sequenceMap => @Stream'.Seq.map
  | .streamZip => @Stream'.zip
  | .streamCons => @Stream'.cons
  | .streamTail => @Stream'.tail
  | .sequenceDestruct => @Stream'.Seq.destruct
  | .streamConst => @Stream'.const
  | .sequenceNil => @Stream'.Seq.nil
  | .sequenceCons => @Stream'.Seq.cons
  | .optionMap => @Option.map
  | .streamUnfold => @Stream'.corec'
  | .sequenceUnfold => @Stream'.Seq.corec
  | .sumGetRight => @Sum.getRight?
  | .sumRight => @Sum.inr
  | .streamMapAccum => @Stream'.mapAccum
  | .streamScan => @Stream'.scanl
  | .monadPure => fun _ _ _ ↦ pure
  | .monadMap => fun _ _ _ _ f x ↦ f <$> x
  | .monadBind => fun _ _ _ _ ↦ bind
  | .computationFail => fun _ _ _ _ ↦ throw
  | .monadicStreamUnfold => @Falkara.Simulation.MonadicStream.unfold
  | .monadicStreamUnfoldOption => @Falkara.Simulation.MonadicStream.unfoldOption
  | .monadicStreamMapAccum => @Falkara.Simulation.MonadicStream.mapAccum
  | .monadicStreamScan => @Falkara.Simulation.MonadicStream.scan
  | .monadicStreamMap => @Falkara.Simulation.MonadicStream.map
  | .optionGetD => @Option.getD
  | .sumMap => fun _ _ _ f s ↦ f <$> s
  | .sumLeft => @Sum.inl
  | .resumptionUnfold => @Falkara.Simulation.Resumption.corec
  | .monadicResumptionUnfold => @Falkara.Simulation.MonadicResumption.unfold
  | .rationalDivide => ULift.up Rat.div?
  | .rationalQuotient => ULift.up fun x y ↦ x / y
  | .rationalMinimum => ULift.up fun x y ↦ min x y
  | .rationalMaximum => ULift.up fun x y ↦ max x y
  | .rationalLessThan => ULift.up fun x y ↦ x < y
  | .rationalLessEqual => ULift.up fun x y ↦ x ≤ y
  | .rationalEquals => ULift.up fun x y ↦ x = y
  | .booleanOr => ULift.up fun a b ↦ a || b
  | .booleanCond => @cond
  | .optionMap₂ => @Option.map₂
  | .monadMap₂ => fun _ _ _ _ _ ↦ Applicative.map₂
  | .resumptionOutputs => @Falkara.Simulation.Resumption.outputs
  | .monadicResumptionOutputs => @Falkara.Simulation.MonadicResumption.outputs
  | .booleanTrue => ULift.up true
  | .booleanFalse => ULift.up false
  | .stringCharacters => ULift.up String.toList
  | .stringOfCharacters => ULift.up String.ofList
  | .arrayLength => @List.length
  | .naturalLessEqual => ULift.up fun a b ↦ a ≤ b
  | .booleanAnd => ULift.up fun a b ↦ a && b
  | .booleanNot => ULift.up fun a ↦ !a
  | .booleanImplies => ULift.up fun a b ↦ a ⇨ b
  | .booleanExclusiveOr => ULift.up fun a b ↦ symmDiff a b
  | .booleanEquivalent => ULift.up fun a b ↦ bihimp a b
  | .booleanDifference => ULift.up fun a b ↦ a \ b
  | .arrayEvery => @List.all
  | .arrayContains => @List.contains
  | .arrayHead => @List.head?
  | .arrayLast => @List.getLast?
  | .optionAny => @Option.any
  | .arrayTakeWhile => @List.takeWhile
  | .arrayMap => @List.map
  | .characterToUpper => ULift.up Char.toUpper
  | .characterEquals => ULift.up fun a b ↦ a == b
  | .characterNotEquals => ULift.up fun a b ↦ a != b
  | .naturalEquals => ULift.up fun a b ↦ a = b
  | .naturalNotEquals => ULift.up fun a b ↦ a ≠ b
  | .naturalLessThan => ULift.up fun a b ↦ a < b
  | .naturalAdd => ULift.up fun a b ↦ a + b
  | .naturalSub => ULift.up fun a b ↦ a - b
  | .naturalMul => ULift.up fun a b ↦ a * b
  | .naturalMin => ULift.up fun a b ↦ min a b
  | .naturalMax => ULift.up fun a b ↦ max a b
  | .arrayFoldl => @List.foldl
  | .stringPush => ULift.up String.push
  | .naturalDiv => ULift.up fun a b ↦ a / b
  | .naturalMod => ULift.up fun a b ↦ a % b
  | .integerOfNatural => ULift.up Int.ofNat
  | .integerNegate => ULift.up fun a ↦ -a
  | .integerAdd => ULift.up fun a b ↦ a + b
  | .integerSub => ULift.up fun a b ↦ a - b
  | .integerMul => ULift.up fun a b ↦ a * b
  | .integerDiv => ULift.up fun a b ↦ a / b
  | .integerMod => ULift.up fun a b ↦ a % b
  | .integerMin => ULift.up fun a b ↦ min a b
  | .integerMax => ULift.up fun a b ↦ max a b
  | .integerEquals => ULift.up fun a b ↦ a = b
  | .integerNotEquals => ULift.up fun a b ↦ a ≠ b
  | .integerLessThan => ULift.up fun a b ↦ a < b
  | .integerLessEqual => ULift.up fun a b ↦ a ≤ b
  | .integerToNatural => ULift.up Int.toNat
  | .integerAbsolute => ULift.up Int.natAbs
  | .uint8OfNatural => ULift.up UInt8.ofNat
  | .uint8ToNatural => ULift.up UInt8.toNat
  | .uint8Add => ULift.up fun a b ↦ a + b
  | .uint8Sub => ULift.up fun a b ↦ a - b
  | .uint8Mul => ULift.up fun a b ↦ a * b
  | .uint8Div => ULift.up fun a b ↦ a / b
  | .uint8Mod => ULift.up fun a b ↦ a % b
  | .uint8And => ULift.up fun a b ↦ a &&& b
  | .uint8Or => ULift.up fun a b ↦ a ||| b
  | .uint8Xor => ULift.up fun a b ↦ a ^^^ b
  | .uint8ShiftLeft => ULift.up fun a b ↦ a <<< b
  | .uint8ShiftRight => ULift.up fun a b ↦ a >>> b
  | .uint8Complement => ULift.up fun a ↦ ~~~a
  | .uint8Equals => ULift.up fun a b ↦ a = b
  | .uint8NotEquals => ULift.up fun a b ↦ a ≠ b
  | .uint8LessThan => ULift.up fun a b ↦ a < b
  | .uint8LessEqual => ULift.up fun a b ↦ a ≤ b
  | .uint8ToUInt32 => ULift.up UInt8.toUInt32
  | .uint32OfNatural => ULift.up UInt32.ofNat
  | .uint32ToNatural => ULift.up UInt32.toNat
  | .uint32Add => ULift.up fun a b ↦ a + b
  | .uint32Sub => ULift.up fun a b ↦ a - b
  | .uint32Mul => ULift.up fun a b ↦ a * b
  | .uint32Div => ULift.up fun a b ↦ a / b
  | .uint32Mod => ULift.up fun a b ↦ a % b
  | .uint32And => ULift.up fun a b ↦ a &&& b
  | .uint32Or => ULift.up fun a b ↦ a ||| b
  | .uint32Xor => ULift.up fun a b ↦ a ^^^ b
  | .uint32ShiftLeft => ULift.up fun a b ↦ a <<< b
  | .uint32ShiftRight => ULift.up fun a b ↦ a >>> b
  | .uint32Complement => ULift.up fun a ↦ ~~~a
  | .uint32Equals => ULift.up fun a b ↦ a = b
  | .uint32NotEquals => ULift.up fun a b ↦ a ≠ b
  | .uint32LessThan => ULift.up fun a b ↦ a < b
  | .uint32LessEqual => ULift.up fun a b ↦ a ≤ b
  | .uint32ToUInt8 => ULift.up UInt32.toUInt8
  | .floatOfNatural => ULift.up Float.ofNat
  | .floatNegate => ULift.up fun a ↦ -a
  | .floatAdd => ULift.up fun a b ↦ a + b
  | .floatSub => ULift.up fun a b ↦ a - b
  | .floatMul => ULift.up fun a b ↦ a * b
  | .floatDiv => ULift.up fun a b ↦ a / b
  | .floatLessThan => ULift.up fun a b ↦ a < b
  | .floatLessEqual => ULift.up fun a b ↦ a ≤ b
  | .floatEquals => ULift.up fun a b ↦ a == b
  | .floatNotEquals => ULift.up fun a b ↦ a != b
  | .floatMin => ULift.up fun a b ↦ min a b
  | .floatMax => ULift.up fun a b ↦ max a b
  | .floatFloor => ULift.up Float.floor
  | .floatCeil => ULift.up Float.ceil
  | .floatRound => ULift.up Float.round
  | .floatSqrt => ULift.up Float.sqrt
  | .floatAbsolute => ULift.up Float.abs
  | .floatToUInt8 => ULift.up Float.toUInt8
  | .floatToUInt32 => ULift.up Float.toUInt32
  | .byteArrayEmpty => ULift.up ByteArray.empty
  | .byteArrayOfArray => ULift.up ByteArray.mk
  | .byteArraySize => ULift.up ByteArray.size
  | .byteArrayGet => ULift.up ByteArray.get!
  | .byteArrayPush => ULift.up ByteArray.push
  | .byteArraySet => ULift.up ByteArray.set!
  | .floatArrayEmpty => ULift.up FloatArray.empty
  | .floatArrayOfArray => ULift.up FloatArray.mk
  | .floatArraySize => ULift.up FloatArray.size
  | .floatArrayGet => ULift.up FloatArray.get!
  | .floatArrayPush => ULift.up FloatArray.push
  | .floatArraySet => ULift.up FloatArray.set!
  | .arrayGet => fun _ _ array index ↦ array[index]!
  | .arrayGetOption => fun _ array index ↦ array[index]?
  | .arraySize => @Array.size

end Translator.Core

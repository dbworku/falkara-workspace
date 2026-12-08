/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Falkara.Presentation.Rational
public import Semantics.Primitive.Denotation

/-!
# Primitive

The module defines the meaning of every primitive of the core, the value of Lean that the primitive
stands for, such as the sum of two rational numbers or the accumulating map of a stream, by cases
on the primitive, with the type of that value.

## Implementation Notes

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

The element of an array by its index takes the default of the type of the elements as an argument
after the array and the index, as the reading gives the default that the instance of
{name}`Inhabited` of the type gives, so it means {name}`Array.getD` at the default, which Lean gives
{lit}`array[index]!` by.
-/

@[expose] public section

namespace Translator.Core

universe u

/-- Gives the value of Lean that a primitive stands for. -/
def Primitive.denote : (primitive : Primitive) → primitive.Denotation.{u}
  | .rationalLiteral => ULift.up fun n ↦ (n : Rat)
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
  | .rationalEquals | .naturalEquals | .integerEquals | .uint8Equals | .uint32Equals =>
    ULift.up (· = ·)
  | .naturalNotEquals | .integerNotEquals | .uint8NotEquals | .uint32NotEquals => ULift.up (· ≠ ·)
  | .rationalLessThan | .naturalLessThan | .integerLessThan | .uint8LessThan | .uint32LessThan
  | .floatLessThan => ULift.up (· < ·)
  | .rationalLessEqual | .naturalLessEqual | .integerLessEqual | .uint8LessEqual | .uint32LessEqual
  | .floatLessEqual => ULift.up (· ≤ ·)
  | .rationalAdd | .naturalAdd | .integerAdd | .uint8Add | .uint32Add | .floatAdd =>
    ULift.up (· + ·)
  | .rationalSubtract | .naturalSub | .integerSub | .uint8Sub | .uint32Sub | .floatSub =>
    ULift.up (· - ·)
  | .rationalMultiply | .naturalMul | .integerMul | .uint8Mul | .uint32Mul | .floatMul =>
    ULift.up (· * ·)
  | .rationalQuotient | .naturalDiv | .integerDiv | .uint8Div | .uint32Div | .floatDiv =>
    ULift.up (· / ·)
  | .naturalMod | .integerMod | .uint8Mod | .uint32Mod => ULift.up (· % ·)
  | .rationalMinimum | .naturalMin | .integerMin | .floatMin => ULift.up min
  | .rationalMaximum | .naturalMax | .integerMax | .floatMax => ULift.up max
  | .rationalNegate | .integerNegate | .floatNegate => ULift.up (- ·)
  | .uint8And | .uint32And => ULift.up (· &&& ·)
  | .uint8Or | .uint32Or => ULift.up (· ||| ·)
  | .uint8Xor | .uint32Xor => ULift.up (· ^^^ ·)
  | .uint8ShiftLeft | .uint32ShiftLeft => ULift.up (· <<< ·)
  | .uint8ShiftRight | .uint32ShiftRight => ULift.up (· >>> ·)
  | .uint8Complement | .uint32Complement => ULift.up (~~~ ·)
  | .characterEquals | .floatEquals => ULift.up (· == ·)
  | .characterNotEquals | .floatNotEquals => ULift.up (· != ·)
  | .arrayFoldl => @List.foldl
  | .stringPush => ULift.up String.push
  | .integerOfNatural => ULift.up Int.ofNat
  | .integerToNatural => ULift.up Int.toNat
  | .integerAbsolute => ULift.up Int.natAbs
  | .uint8OfNatural => ULift.up UInt8.ofNat
  | .uint8ToNatural => ULift.up UInt8.toNat
  | .uint8ToUInt32 => ULift.up UInt8.toUInt32
  | .uint32OfNatural => ULift.up UInt32.ofNat
  | .uint32ToNatural => ULift.up UInt32.toNat
  | .uint32ToUInt8 => ULift.up UInt32.toUInt8
  | .floatOfNatural => ULift.up Float.ofNat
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
  | .floatFround => ULift.up Falkara.Kernel.fround
  | .floatTrunc => ULift.up Falkara.Kernel.trunc
  | .floatIsFinite => ULift.up Float.isFinite
  | .wordOfFloat => ULift.up Falkara.Kernel.wordOfFloat
  | .floatIsInt32 => ULift.up Falkara.Kernel.isInt32
  | .floatIsInteger => ULift.up Falkara.Kernel.isInteger
  | .floatIsSafeInteger => ULift.up Falkara.Kernel.isSafeInteger
  | .uint32Clz => ULift.up Falkara.Kernel.clz32
  | .floatToFloat32 => ULift.up Float.toFloat32
  | .float32ToFloat => ULift.up Float32.toFloat
  | .uint32ToInt32 => ULift.up UInt32.toInt32
  | .int32ToUInt32 => ULift.up Int32.toUInt32
  | .int32ToInt => ULift.up Int32.toInt
  | .int32And => ULift.up (· &&& ·)
  | .int32Or => ULift.up (· ||| ·)
  | .int32Xor => ULift.up (· ^^^ ·)
  | .int32ShiftLeft => ULift.up (· <<< ·)
  | .int32Mul => ULift.up (· * ·)
  | .int32Complement => ULift.up (~~~·)
  | .byteArrayIndexOf => ULift.up Falkara.Kernel.indexOf
  | .byteArraySubview => ULift.up ByteArray.extract
  | .int32ArrayGet => ULift.up Falkara.Kernel.Int32Array.get
  | .int32ArraySize => ULift.up Falkara.Kernel.Int32Array.size
  | .int32ArrayOfArray => ULift.up Falkara.Kernel.Int32Array.mk
  | .uint32ArrayGet => ULift.up Falkara.Kernel.Uint32Array.get
  | .uint32ArraySize => ULift.up Falkara.Kernel.Uint32Array.size
  | .uint32ArrayOfArray => ULift.up Falkara.Kernel.Uint32Array.mk
  | .float32ArrayGet => ULift.up Falkara.Kernel.Float32Array.get
  | .float32ArraySize => ULift.up Falkara.Kernel.Float32Array.size
  | .float32ArrayOfArray => ULift.up Falkara.Kernel.Float32Array.mk
  | .forRangeFold => @Falkara.Kernel.forRangeFold
  | .whileState => @Falkara.Kernel.whileState
  | .buildUint8Array => ULift.up Falkara.Kernel.buildUint8Array
  | .buildFloat64Array => ULift.up Falkara.Kernel.buildFloat64Array
  | .buildInt32Array => ULift.up Falkara.Kernel.buildInt32Array
  | .buildUint32Array => ULift.up Falkara.Kernel.buildUint32Array
  | .buildFloat32Array => ULift.up Falkara.Kernel.buildFloat32Array
  | .foldFloat64Rows => @Falkara.Kernel.foldFloat64Rows
  | .foldByteExits => @Falkara.Kernel.foldByteExits
  | .scatterInt32 => @Falkara.Kernel.scatterInt32
  | .whileResult => @Falkara.Kernel.whileResult
  | .samplesOfArray => ULift.up Falkara.Kernel.Samples.mk
  | .sampleGet => ULift.up Falkara.Kernel.Samples.get
  | .foldByteSet => @Falkara.Kernel.foldByteSet
  | .byteRecords => @Falkara.Kernel.byteRecords
  | .denseRows => ULift.up Falkara.Kernel.denseRows
  | .scatterRows => ULift.up Falkara.Kernel.scatterRows
  | .writtenCells => ULift.up Falkara.Kernel.writtenCells
  | .recordWriter => @Falkara.Kernel.recordWriter
  | .writtenWords => ULift.up Falkara.Kernel.writtenWords
  | .arrayGet => fun _ array index fallback ↦ array.getD index fallback
  | .arrayGetOption => fun _ array index ↦ array[index]?
  | .arraySize => @Array.size

end Translator.Core

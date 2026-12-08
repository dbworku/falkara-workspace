/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Kernel

import Translation.Command

/-!
# Number

The module lists the rules by which a translator reads the arithmetic of the types of numbers other
than the rational numbers: the quotient and the remainder of the natural numbers, the integers, the
integers of 8 and of 32 bits without sign, the floats, the arrays of bytes and of floats, and the
elements of an array by their index, each at the number of arguments that an application of its
constant takes.

## Implementation Notes

The arithmetic of every type of numbers holds at that type alone, as the operators of Lean are
generic over their types and a target implements the arithmetic of each type of its own: the
rational numbers, the natural numbers, the integers, the integers of 8 and of 32 bits without sign,
and the floats. A numeral of every type of numbers but the rational and the natural numbers is
structural, a scientific numeral of a float as well, as a target writes each as a number. The orders
{name}`GE.ge` and {name}`GT.gt` unfold to {name}`LE.le` and {name}`LT.lt` of their operands swapped,
so every order reads as the two that a target implements. An array literal is the list that
{name}`List.toArray` takes, as a target writes both as an array, and the size of an array and its
element by an index, or the option of it, are primitives of the arrays of Lean, as their meaning on
an array differs from that of the functions of a list by definition. The arrays of bytes and of
floats take formers of their own, as a target writes each as an array of numbers of its own.
-/

-- The quotient and the remainder of the natural numbers, and the integers.
translation_rule HDiv.hDiv 6 at Nat primitive naturalDiv
translation_rule HMod.hMod 6 at Nat primitive naturalMod
translation_rule Int.ofNat 1 primitive integerOfNatural
translation_rule Nat.cast 3 at Int primitive integerOfNatural
translation_rule Neg.neg 3 at Int primitive integerNegate
translation_rule HAdd.hAdd 6 at Int primitive integerAdd
translation_rule HSub.hSub 6 at Int primitive integerSub
translation_rule HMul.hMul 6 at Int primitive integerMul
translation_rule HDiv.hDiv 6 at Int primitive integerDiv
translation_rule HMod.hMod 6 at Int primitive integerMod
translation_rule Eq 3 at Int primitive integerEquals
translation_rule Ne 3 at Int primitive integerNotEquals
translation_rule LT.lt 4 at Int primitive integerLessThan
translation_rule LE.le 4 at Int primitive integerLessEqual
translation_rule Min.min 4 at Int primitive integerMin
translation_rule Max.max 4 at Int primitive integerMax
translation_rule Int.toNat 1 primitive integerToNatural
translation_rule Int.natAbs 1 primitive integerAbsolute

-- The integers of 8 and of 32 bits without sign.
translation_rule UInt8.ofNat 1 primitive uint8OfNatural
translation_rule UInt8.toNat 1 primitive uint8ToNatural
translation_rule HAdd.hAdd 6 at UInt8 primitive uint8Add
translation_rule HSub.hSub 6 at UInt8 primitive uint8Sub
translation_rule HMul.hMul 6 at UInt8 primitive uint8Mul
translation_rule HDiv.hDiv 6 at UInt8 primitive uint8Div
translation_rule HMod.hMod 6 at UInt8 primitive uint8Mod
translation_rule HAnd.hAnd 6 at UInt8 primitive uint8And
translation_rule HOr.hOr 6 at UInt8 primitive uint8Or
translation_rule HXor.hXor 6 at UInt8 primitive uint8Xor
translation_rule Complement.complement 3 at UInt8 primitive uint8Complement
translation_rule HShiftLeft.hShiftLeft 6 at UInt8 primitive uint8ShiftLeft
translation_rule HShiftRight.hShiftRight 6 at UInt8 primitive uint8ShiftRight
translation_rule Eq 3 at UInt8 primitive uint8Equals
translation_rule Ne 3 at UInt8 primitive uint8NotEquals
translation_rule LT.lt 4 at UInt8 primitive uint8LessThan
translation_rule LE.le 4 at UInt8 primitive uint8LessEqual
translation_rule UInt8.toUInt32 1 primitive uint8ToUInt32
translation_rule UInt32.ofNat 1 primitive uint32OfNatural
translation_rule UInt32.toNat 1 primitive uint32ToNatural
translation_rule HAdd.hAdd 6 at UInt32 primitive uint32Add
translation_rule HSub.hSub 6 at UInt32 primitive uint32Sub
translation_rule HMul.hMul 6 at UInt32 primitive uint32Mul
translation_rule HDiv.hDiv 6 at UInt32 primitive uint32Div
translation_rule HMod.hMod 6 at UInt32 primitive uint32Mod
translation_rule HAnd.hAnd 6 at UInt32 primitive uint32And
translation_rule HOr.hOr 6 at UInt32 primitive uint32Or
translation_rule HXor.hXor 6 at UInt32 primitive uint32Xor
translation_rule Complement.complement 3 at UInt32 primitive uint32Complement
translation_rule HShiftLeft.hShiftLeft 6 at UInt32 primitive uint32ShiftLeft
translation_rule HShiftRight.hShiftRight 6 at UInt32 primitive uint32ShiftRight
translation_rule Eq 3 at UInt32 primitive uint32Equals
translation_rule Ne 3 at UInt32 primitive uint32NotEquals
translation_rule LT.lt 4 at UInt32 primitive uint32LessThan
translation_rule LE.le 4 at UInt32 primitive uint32LessEqual
translation_rule UInt32.toUInt8 1 primitive uint32ToUInt8

-- The floats.
translation_rule Float.ofNat 1 primitive floatOfNatural
translation_rule Neg.neg 3 at Float primitive floatNegate
translation_rule HAdd.hAdd 6 at Float primitive floatAdd
translation_rule HSub.hSub 6 at Float primitive floatSub
translation_rule HMul.hMul 6 at Float primitive floatMul
translation_rule HDiv.hDiv 6 at Float primitive floatDiv
translation_rule LT.lt 4 at Float primitive floatLessThan
translation_rule LE.le 4 at Float primitive floatLessEqual
translation_rule BEq.beq 4 at Float primitive floatEquals
translation_rule bne 4 at Float primitive floatNotEquals
translation_rule Min.min 4 at Float primitive floatMin
translation_rule Max.max 4 at Float primitive floatMax
translation_rule Float.floor 1 primitive floatFloor
translation_rule Float.ceil 1 primitive floatCeil
translation_rule Float.round 1 primitive floatRound
translation_rule Float.sqrt 1 primitive floatSqrt
translation_rule Float.abs 1 primitive floatAbsolute
translation_rule Float.toUInt8 1 primitive floatToUInt8
translation_rule Float.toUInt32 1 primitive floatToUInt32

-- The arrays of bytes and of floats, and the elements of an array by their index.
translation_rule ByteArray.empty 0 primitive byteArrayEmpty
translation_rule ByteArray.mk 1 primitive byteArrayOfArray
translation_rule ByteArray.size 1 primitive byteArraySize
translation_rule ByteArray.get! 2 primitive byteArrayGet
translation_rule GetElem?.getElem! 8 at ByteArray primitive byteArrayGet
translation_rule ByteArray.push 2 primitive byteArrayPush
translation_rule ByteArray.set! 3 primitive byteArraySet
translation_rule FloatArray.empty 0 primitive floatArrayEmpty
translation_rule FloatArray.mk 1 primitive floatArrayOfArray
translation_rule FloatArray.size 1 primitive floatArraySize
translation_rule FloatArray.get! 2 primitive floatArrayGet
translation_rule GetElem?.getElem! 8 at FloatArray primitive floatArrayGet
translation_rule FloatArray.push 2 primitive floatArrayPush
translation_rule FloatArray.set! 3 primitive floatArraySet
translation_rule Array.size 2 primitive arraySize
translation_rule Array.getD 4 primitive arrayGet
translation_rule GetElem?.getElem! 8 at Array primitive arrayGet
translation_rule GetElem?.getElem? 7 at Array primitive arrayGetOption
translation_rule Falkara.Kernel.fround 1 primitive floatFround
translation_rule Falkara.Kernel.trunc 1 primitive floatTrunc
translation_rule Float.isFinite 1 primitive floatIsFinite
translation_rule Falkara.Kernel.wordOfFloat 1 primitive wordOfFloat
translation_rule Falkara.Kernel.isInt32 1 primitive floatIsInt32
translation_rule Falkara.Kernel.isInteger 1 primitive floatIsInteger
translation_rule Falkara.Kernel.isSafeInteger 1 primitive floatIsSafeInteger
translation_rule Falkara.Kernel.clz32 1 primitive uint32Clz
translation_rule Float.toFloat32 1 primitive floatToFloat32
translation_rule Float32.toFloat 1 primitive float32ToFloat
translation_rule UInt32.toInt32 1 primitive uint32ToInt32
translation_rule Int32.toUInt32 1 primitive int32ToUInt32
translation_rule Int32.toInt 1 primitive int32ToInt
translation_rule HAnd.hAnd 6 at Int32 primitive int32And
translation_rule HOr.hOr 6 at Int32 primitive int32Or
translation_rule HXor.hXor 6 at Int32 primitive int32Xor
translation_rule HShiftLeft.hShiftLeft 6 at Int32 primitive int32ShiftLeft
translation_rule HMul.hMul 6 at Int32 primitive int32Mul
translation_rule Complement.complement 3 at Int32 primitive int32Complement
translation_rule Falkara.Kernel.indexOf 3 primitive byteArrayIndexOf
translation_rule ByteArray.extract 3 primitive byteArraySubview
translation_rule Falkara.Kernel.Int32Array.get 2 primitive int32ArrayGet
translation_rule Falkara.Kernel.Int32Array.size 1 primitive int32ArraySize
translation_rule Falkara.Kernel.Int32Array.mk 1 primitive int32ArrayOfArray
translation_rule Falkara.Kernel.Uint32Array.get 2 primitive uint32ArrayGet
translation_rule Falkara.Kernel.Uint32Array.size 1 primitive uint32ArraySize
translation_rule Falkara.Kernel.Uint32Array.mk 1 primitive uint32ArrayOfArray
translation_rule Falkara.Kernel.Float32Array.get 2 primitive float32ArrayGet
translation_rule Falkara.Kernel.Float32Array.size 1 primitive float32ArraySize
translation_rule Falkara.Kernel.Float32Array.mk 1 primitive float32ArrayOfArray
translation_rule Falkara.Kernel.forRangeFold 6 primitive forRangeFold
translation_rule Falkara.Kernel.whileState 5 primitive whileState
translation_rule Falkara.Kernel.buildUint8Array 2 primitive buildUint8Array
translation_rule Falkara.Kernel.buildFloat64Array 2 primitive buildFloat64Array
translation_rule Falkara.Kernel.buildInt32Array 2 primitive buildInt32Array
translation_rule Falkara.Kernel.buildUint32Array 2 primitive buildUint32Array
translation_rule Falkara.Kernel.buildFloat32Array 2 primitive buildFloat32Array
translation_rule Falkara.Kernel.foldFloat64Rows 6 primitive foldFloat64Rows
translation_rule Falkara.Kernel.foldByteExits 7 primitive foldByteExits
translation_rule Falkara.Kernel.scatterInt32 11 primitive scatterInt32
translation_rule Falkara.Kernel.Samples.mk 1 primitive samplesOfArray
translation_rule Falkara.Kernel.Samples.get 2 primitive sampleGet
translation_rule Falkara.Kernel.foldByteSet 8 primitive foldByteSet
translation_rule Falkara.Kernel.byteRecords 8 primitive byteRecords
translation_rule Falkara.Kernel.denseRows 5 primitive denseRows
translation_rule Falkara.Kernel.scatterRows 7 primitive scatterRows
translation_rule Falkara.Kernel.writtenCells 4 primitive writtenCells
translation_rule Falkara.Kernel.recordWriter 9 primitive recordWriter
translation_rule Falkara.Kernel.writtenWords 3 primitive writtenWords
translation_rule Falkara.Kernel.whileResult 7 primitive whileResult

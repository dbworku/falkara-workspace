/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

import Aesop.BuiltinRules
import Falkara.Presentation.Rational
import Falkara.Simulation.Coalgebra.MealyMachine
import Falkara.Simulation.MonadicResumption
import Translation.Command

/-!
# Rules

The module lists every rule by which a translator reads the constants of Lean that the theory builds
on: the formers of the types of the core, the structural parts of the categories and the functors
that the theory states its systems by, the structural parts of the terms of a theorem, the
primitives of a target, and the combinators of the wiring of machines, each at the number of
arguments that an application of its constant takes.

## Implementation Notes

The rules lie in one module, so the list of every constant of Lean that a translator gives a meaning
is audited in one place, and a translator names no constant of Lean but by its rule, wherever the
constant lies, so the module imports modules of the theory of several packages.

A list and an array take the same former, as a target writes both as an array, and a list literal
is structural, as an array literal holds the elements that the list holds.

A character is a code point of Unicode and a string a list of them in Lean, while a string of
TypeScript is a sequence of units of UTF-16, which may hold a lone surrogate that no string of Lean
holds, and a target writes a character as a string of one code point, which a string of TypeScript
of any other length passes for. The rules of the strings and the characters state the strings and
the characters of Lean alone, and the theory states nothing of the others, which the conditions of
a filename that the rules write refuse, the safe side, as a lone surrogate and a string of other
than one code point are no portable filename character.

A decided proposition is the proposition, which has a value only where a rule gives it one, such as
the order of the natural numbers. A choice by a decided proposition, {name}`ite`, is the choice by
the boolean that decides it, and so is a choice whose branches take a proof of the proposition or
of its negation, {name}`dite`, where no branch uses the proof, as the reading drops a proof that a
branch never uses.

The arithmetic of every type of numbers holds at that type alone, as the operators of Lean are
generic over their types and a target implements the arithmetic of each type of its own: the
rational numbers, the natural numbers, the integers, the integers of 8 and of 32 bits without sign,
and the floats. A numeral of every type of numbers but the rational and the natural numbers is
structural, a scientific numeral of a float as well, as a target writes each as a number. The
orders {name}`GE.ge` and {name}`GT.gt` unfold to {name}`LE.le` and {name}`LT.lt` of their operands
swapped, so every order reads as the two that a target implements. An array literal is the list
that {name}`List.toArray` takes, as a target writes both as an array, and the size of an array and
its element by an index, or the option of it, are primitives of the arrays of Lean, as their
meaning on an array differs from that of the functions of a list by definition. The arrays of
bytes and of floats take formers of their own, as a target writes each as an array of numbers of its
own.

The function that a morphism of a concrete category gives is the morphism, applied or not, as a
morphism of the category of types is a function in every target. The morphism of the category of
types that a function gives is a structural part rather than an erasure, so that a target that is
Lean, the round trip of the translator, gives the morphism back wherever the theory makes one.

The accumulating map and the scan of a stream are the combinators of the theory,
{name}`Stream'.mapAccum` and {name}`Stream'.scanl`, which Mathlib lacks, and so are the streams in a
monad and their combinators, {name (full := Falkara.Simulation.MonadicStream)}`MonadicStream`, the
resumptions, {name (full := Falkara.Simulation.Resumption)}`Resumption`, which face the final
coalgebra of Mathlib, and the resumptions in a monad,
{name (full := Falkara.Simulation.MonadicResumption)}`MonadicResumption`, so the module imports the
modules of the theory that state them, and no other. The theory states the accumulating map and the
scan upon streams that never end, and what they give upon a stream that opens with a list,
{name}`Stream'.take_mapAccum_append` and {name}`Stream'.take_scanl_append`, which the rules of a
target assume of its streams that end, and which no vector checks, as no vector holds a stream that
ends, while inputs that fail or need services lie outside the theory. The prefix of a resumption is
structural, as the evaluation of a vector alone reads it, and no target writes it. The checked
quotient of two rational numbers, {name}`Rat.div?`, is a combinator of the theory as well, as
Mathlib divides by 0 and gives 0, and its module builds on the rational numbers of the core of Lean
alone, so the rules bring no notation of Mathlib into the reading of the theory of another package,
while the binary map of two options is that of Mathlib, {name}`Option.map₂`, which a target
implements as the function of its own that takes both options and a function of two parameters.

The operations of a monad, {name}`pure`, {lit}`<$>`, {lit}`>>=`, and the binary map of the theory,
{name}`Applicative.map₂`, which Mathlib lacks, hold at a monad that is a parameter, as the theory
states every function in a monad for every lawful monad, and at {name}`ReaderT`, the monad by which
the theory states the computations of Effect, at which their vectors compute, and at no other monad,
so the map of the options is never read as the map of a monad. A failure holds at every monad, as
its first argument is the failure rather than the monad.

The one value of the type of one value is structural, as every target writes it as the value that
its type of one value holds, and a state of a machine that a diagram of signals compiles into holds
it for every machine of a function. The combinators of the wiring of machines are the machines of
the module of the Mealy machines, which the module imports for them alone, and each takes all its
arguments, the type parameters, the monad and its two instances, and the machines or the function.
-/

-- The formers of the types of the core.
translation_rule Rat 0 type rational
translation_rule String 0 type string
translation_rule Bool 0 type boolean
translation_rule PUnit 0 type unit
translation_rule Option 1 type option
translation_rule Array 1 type array
translation_rule List 1 type array
translation_rule Stream' 1 type stream
translation_rule Stream'.Seq 1 type sequence
translation_rule Prod 2 type product
translation_rule Sum 2 type sum
translation_rule ReaderT 3 type reader
translation_rule Except 2 type except
translation_rule Id 1 type identity
translation_rule Char 0 type character
translation_rule Nat 0 type natural
translation_rule Int 0 type integer
translation_rule UInt8 0 type uint8
translation_rule UInt32 0 type uint32
translation_rule Float 0 type float
translation_rule ByteArray 0 type byteArray
translation_rule FloatArray 0 type floatArray

-- The structural parts of the categories and the functors.
translation_rule CategoryTheory.Functor 4 structural functor
translation_rule CategoryTheory.Functor.obj 6 structural functorObject
translation_rule CategoryTheory.Functor.map 8 structural functorMap
translation_rule CategoryTheory.Category 1 structural category
translation_rule CategoryTheory.types 0 structural types
translation_rule CategoryTheory.ofTypeFunctor 3 structural typeFunctor
translation_rule CategoryTheory.Functor.id 2 structural identityFunctor
translation_rule CategoryTheory.CategoryStruct.id 3 structural identityMorphism
translation_rule CategoryTheory.CategoryStruct.comp 7 structural composition
translation_rule Quiver.Hom 4 structural hom
translation_rule TypeCat.Hom 2 structural typeHom
translation_rule Opposite 1 structural opposite
translation_rule Opposite.op 2 structural toOpposite
translation_rule Opposite.unop 2 structural fromOpposite

-- The structural parts of the terms of a theorem.
translation_rule Prod.mk 4 structural pair
translation_rule Prod.fst 3 structural first
translation_rule Prod.snd 3 structural second
translation_rule DFunLike.coe 6 structural coercion
translation_rule DFunLike.coe 5 erase 4
translation_rule CategoryTheory.ConcreteCategory.hom 9 erase 8
translation_rule TypeCat.ofHom 3 structural morphism
translation_rule Stream'.head 2 structural head
translation_rule Decidable.decide 2 erase 0
translation_rule Char.ofNat 1 structural characterLiteral
translation_rule OfNat.ofNat 3 at Nat structural naturalLiteral
translation_rule OfNat.ofNat 3 at Int structural numeral
translation_rule OfNat.ofNat 3 at UInt8 structural numeral
translation_rule OfNat.ofNat 3 at UInt32 structural numeral
translation_rule OfNat.ofNat 3 at Float structural numeral
translation_rule OfScientific.ofScientific 5 at Float structural numeral
translation_rule List.toArray 2 erase 1
translation_rule List.cons 3 structural arrayCons
translation_rule List.nil 1 structural arrayNil
translation_rule PUnit.unit 0 structural unitValue

-- The primitives of a target.
translation_rule OfNat.ofNat 3 at Rat primitive rationalLiteral
translation_rule Neg.neg 3 at Rat primitive rationalNegate
translation_rule HAdd.hAdd 6 at Rat primitive rationalAdd
translation_rule HSub.hSub 6 at Rat primitive rationalSubtract
translation_rule HMul.hMul 6 at Rat primitive rationalMultiply
translation_rule HDiv.hDiv 6 at Rat primitive rationalQuotient
translation_rule Min.min 4 at Rat primitive rationalMinimum
translation_rule Max.max 4 at Rat primitive rationalMaximum
translation_rule Option.some 2 primitive optionSome
translation_rule Option.none 1 primitive optionNone
translation_rule Stream'.map 4 primitive streamMap
translation_rule Stream'.Seq.map 4 primitive sequenceMap
translation_rule Stream'.zip 6 primitive streamZip
translation_rule Stream'.cons 3 primitive streamCons
translation_rule Stream'.tail 2 primitive streamTail
translation_rule Stream'.Seq.destruct 2 primitive sequenceDestruct
translation_rule Stream'.const 2 primitive streamConst
translation_rule Stream'.Seq.nil 1 primitive sequenceNil
translation_rule Stream'.Seq.cons 3 primitive sequenceCons
translation_rule Option.map 4 primitive optionMap
translation_rule Stream'.corec' 4 primitive streamUnfold
translation_rule Stream'.Seq.corec 4 primitive sequenceUnfold
translation_rule Sum.getRight? 3 primitive sumGetRight
translation_rule Sum.inr 3 primitive sumRight
translation_rule Sum.inl 3 primitive sumLeft
translation_rule Functor.map 6 at Sum primitive sumMap
translation_rule Stream'.mapAccum 6 primitive streamMapAccum
translation_rule Stream'.scanl 5 primitive streamScan

-- The operations of the monad that a function takes as a parameter, and of the model of Effect,
-- at which their vectors compute.
translation_rule Pure.pure 4 at parameter primitive monadPure
translation_rule Functor.map 6 at parameter primitive monadMap
translation_rule Bind.bind 6 at parameter primitive monadBind
translation_rule Pure.pure 4 at ReaderT primitive monadPure
translation_rule Functor.map 6 at ReaderT primitive monadMap
translation_rule Bind.bind 6 at ReaderT primitive monadBind
translation_rule Applicative.map₂ 8 at parameter primitive monadMap₂
translation_rule Applicative.map₂ 8 at ReaderT primitive monadMap₂
translation_rule MonadExcept.throw 5 primitive computationFail
translation_rule Option.getD 3 primitive optionGetD

-- The checked quotient of two rational numbers, and the binary map of two options.
translation_rule Rat.div? 2 primitive rationalDivide
translation_rule Option.map₂ 6 primitive optionMap₂

-- The streams in a monad.
translation_rule Falkara.Simulation.MonadicStream 2 type monadicStream
translation_rule Falkara.Simulation.MonadicStream.unfold 6 primitive monadicStreamUnfold
translation_rule Falkara.Simulation.MonadicStream.unfoldOption 6 primitive
  monadicStreamUnfoldOption
translation_rule Falkara.Simulation.MonadicStream.mapAccum 8 primitive monadicStreamMapAccum
translation_rule Falkara.Simulation.MonadicStream.scan 7 primitive monadicStreamScan
translation_rule Falkara.Simulation.MonadicStream.map 6 primitive monadicStreamMap

-- The resumptions, and the resumptions in a monad.
translation_rule Falkara.Simulation.Resumption 2 type resumption
translation_rule Falkara.Simulation.Resumption.corec 5 primitive resumptionUnfold
translation_rule Falkara.Simulation.Resumption.take 4 structural resumptionPrefix
translation_rule Falkara.Simulation.MonadicResumption 3 type monadicResumption
translation_rule Falkara.Simulation.MonadicResumption.unfold 7 primitive monadicResumptionUnfold
translation_rule Falkara.Simulation.Resumption.outputs 3 primitive resumptionOutputs
translation_rule Falkara.Simulation.MonadicResumption.outputs 5 primitive monadicResumptionOutputs

-- The booleans, the natural numbers, the characters, the strings, and the lists.
translation_rule Bool.true 0 primitive booleanTrue
translation_rule Bool.false 0 primitive booleanFalse
translation_rule String.toList 1 primitive stringCharacters
translation_rule String.ofList 1 primitive stringOfCharacters
translation_rule List.length 2 primitive arrayLength
translation_rule LE.le 4 at Nat primitive naturalLessEqual
translation_rule Bool.and 2 primitive booleanAnd
translation_rule Bool.not 1 primitive booleanNot
translation_rule Bool.or 2 primitive booleanOr
translation_rule HImp.himp 4 at Bool primitive booleanImplies
translation_rule symmDiff 5 at Bool primitive booleanExclusiveOr
translation_rule bihimp 5 at Bool primitive booleanEquivalent
translation_rule SDiff.sdiff 4 at Bool primitive booleanDifference
translation_rule Min.min 4 at Bool primitive booleanAnd
translation_rule Max.max 4 at Bool primitive booleanOr
translation_rule Compl.compl 3 at Bool primitive booleanNot
translation_rule cond 4 primitive booleanCond
translation_rule LT.lt 4 at Rat primitive rationalLessThan
translation_rule LE.le 4 at Rat primitive rationalLessEqual
translation_rule Eq 3 at Rat primitive rationalEquals
translation_rule List.all 3 primitive arrayEvery
translation_rule List.contains 4 at String primitive arrayContains
translation_rule List.contains 4 at Char primitive arrayContains
translation_rule List.contains 4 at Nat primitive arrayContains
translation_rule List.contains 4 at Bool primitive arrayContains
translation_rule List.head? 2 primitive arrayHead
translation_rule List.getLast? 2 primitive arrayLast
translation_rule Option.any 3 primitive optionAny
translation_rule List.takeWhile 3 primitive arrayTakeWhile
translation_rule List.map 4 primitive arrayMap
translation_rule List.foldl 5 primitive arrayFoldl
translation_rule String.push 2 primitive stringPush
translation_rule Char.toUpper 1 primitive characterToUpper
translation_rule BEq.beq 4 at Char primitive characterEquals
translation_rule bne 4 at Char primitive characterNotEquals
translation_rule Eq 3 at Nat primitive naturalEquals
translation_rule Ne 3 at Nat primitive naturalNotEquals
translation_rule LT.lt 4 at Nat primitive naturalLessThan
translation_rule HAdd.hAdd 6 at Nat primitive naturalAdd
translation_rule HSub.hSub 6 at Nat primitive naturalSub
translation_rule HMul.hMul 6 at Nat primitive naturalMul
translation_rule Min.min 4 at Nat primitive naturalMin
translation_rule Max.max 4 at Nat primitive naturalMax
translation_rule ite 5 primitive booleanCond
translation_rule dite 5 primitive booleanCond
translation_rule GE.ge 4 unfold
translation_rule GT.gt 4 unfold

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
translation_rule GetElem?.getElem! 8 at Array primitive arrayGet
translation_rule GetElem?.getElem? 7 at Array primitive arrayGetOption

-- The combinators of the wiring of machines.
translation_rule Falkara.Simulation.MealyMachine.identity 4 combinator identity
translation_rule Falkara.Simulation.MealyMachine.ofFunction 6 combinator ofFunction
translation_rule Falkara.Simulation.MealyMachine.series 8 combinator series
translation_rule Falkara.Simulation.MealyMachine.parallel 9 combinator parallel
translation_rule Falkara.Simulation.MealyMachine.feedback 7 combinator feedback

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

meta import Mathlib.Init -- shake: keep
import Core.Command

/-!
# Vocabulary

The module defines the four closed vocabularies of the core, each with every value and the word
that names it: the formers of the types of the core, such as the rational numbers or the options,
the structural parts of a term or a type, such as a pair or the object of a functor, the
primitives, the operations of a library that every target implements by a rule of its own, such as
the sum of two rational numbers, and the combinators of the wiring of machines, such as two
machines in series, which the compiler of a diagram of signals builds its term of.

## Implementation Notes

A rule names a value of a vocabulary by a word, as a rule is read from text, and the word of a value
is the name of its constructor, which the command {lit}`vocabulary` gives every vocabulary with the
list of its values, so the words and the values stay one to one.

A former, a structural part, and a primitive are kinds of their own, as a reading takes a former
into a type of the core, takes a structural part apart by a reading of its own, and passes a
primitive to the rule of a target alone. A combinator is a kind of its own as well, as it names a
function of the theory that the compiler of a diagram applies, which every reading still reads as
the function that it is.
-/

public section

namespace Translator.Core

/-- A former of a type of the core that a constant of Lean takes. -/
inductive Former where
  /-- The rational numbers. -/
  | rational
  /-- The strings. -/
  | string
  /-- The booleans. -/
  | boolean
  /-- The type of one value. -/
  | unit
  /-- The options of a type. -/
  | option
  /-- The finite arrays of a type. -/
  | array
  /-- The infinite streams of a type. -/
  | stream
  /-- The sequences of a type, which may end. -/
  | sequence
  /-- The product of two types. -/
  | product
  /-- The binary sum of two types. -/
  | sum
  /-- A computation that reads requirements and gives a result that may fail. -/
  | reader
  /-- A result that may fail. -/
  | except
  /-- The identity monad. -/
  | identity
  /-- The streams in a monad of a type, whose elements come one computation after another. -/
  | monadicStream
  /-- The resumptions of a type of outputs and a type of results, which end in a result where they
  end. -/
  | resumption
  /-- The resumptions in a monad of a type of outputs and a type of results, whose steps come one
  computation after another. -/
  | monadicResumption
  /-- The characters, the code points of Unicode. -/
  | character
  /-- The natural numbers. -/
  | natural
  /-- The integers. -/
  | integer
  /-- The integers modulo $`2^{8}`, the bytes. -/
  | uint8
  /-- The integers modulo $`2^{32}`. -/
  | uint32
  /-- The floating-point numbers of IEEE 754 in the binary64 format. -/
  | float
  /-- The finite arrays of bytes. -/
  | byteArray
  /-- The finite arrays of floating-point numbers. -/
  | floatArray
  deriving Repr, DecidableEq

vocabulary Former

/-- A structural part of a type or a term that a reading takes apart by a reading of its own. -/
inductive Structural where
  /-- The type of the functors between two categories. -/
  | functor
  /-- The object of a functor at an object. -/
  | functorObject
  /-- The morphism of a functor at a morphism. -/
  | functorMap
  /-- The class of the categories. -/
  | category
  /-- The category of types. -/
  | types
  /-- The functor on types of a type constructor. -/
  | typeFunctor
  /-- The identity functor of a category. -/
  | identityFunctor
  /-- The identity morphism of an object. -/
  | identityMorphism
  /-- The composite of two morphisms. -/
  | composition
  /-- The type of the morphisms between two objects of a category. -/
  | hom
  /-- The type of the morphisms between two types. -/
  | typeHom
  /-- The opposite of a type. -/
  | opposite
  /-- The object of the opposite that an object gives. -/
  | toOpposite
  /-- The object that an object of the opposite gives. -/
  | fromOpposite
  /-- The pair of two values. -/
  | pair
  /-- The first component of a pair. -/
  | first
  /-- The second component of a pair. -/
  | second
  /-- The function that a value of a type of functions gives, applied to an argument. -/
  | coercion
  /-- The first element of a stream. -/
  | head
  /-- The morphism of the category of types that a function gives. -/
  | morphism
  /-- The prefix of a resumption at a count of steps, the outputs and the result where it is
  reached, which an evaluation of a vector reads. -/
  | resumptionPrefix
  /-- The character of a code point literal. -/
  | characterLiteral
  /-- The natural number of a literal. -/
  | naturalLiteral
  /-- The list of an element followed by a list. -/
  | arrayCons
  /-- The list without elements. -/
  | arrayNil
  /-- The one value of the type of one value. -/
  | unitValue
  /-- The number of a literal of a type of numbers other than the natural numbers, by its digits
  and the power of ten that scales them. -/
  | numeral
  deriving Repr, DecidableEq

vocabulary Structural

/-- An operation of a library that a target implements by a rule of its own. -/
inductive Primitive where
  /-- A rational number of a natural number literal. -/
  | rationalLiteral
  /-- The negation of a rational number. -/
  | rationalNegate
  /-- The sum of two rational numbers. -/
  | rationalAdd
  /-- The difference of two rational numbers. -/
  | rationalSubtract
  /-- The product of two rational numbers. -/
  | rationalMultiply
  /-- The option that holds a value. -/
  | optionSome
  /-- The option that holds no value. -/
  | optionNone
  /-- The stream of the values that a function gives at the elements of a stream. -/
  | streamMap
  /-- The sequence of the values that a function gives at the elements of a sequence. -/
  | sequenceMap
  /-- The stream of the values that a function gives at the elements of two streams, pairwise. -/
  | streamZip
  /-- The stream of an element followed by a stream. -/
  | streamCons
  /-- The stream after its first element. -/
  | streamTail
  /-- The first element and the rest of a sequence, where it has a first element. -/
  | sequenceDestruct
  /-- The stream that repeats a value. -/
  | streamConst
  /-- The sequence without elements. -/
  | sequenceNil
  /-- The sequence of an element followed by a sequence. -/
  | sequenceCons
  /-- The option of the value that a function gives at the value of an option. -/
  | optionMap
  /-- The stream of the first components of the pairs that a step gives from a seed on, each from
  the second component of the pair before. -/
  | streamUnfold
  /-- The sequence of the first components of the pairs that a step gives from a seed on, each from
  the second component of the pair before, until the step gives none. -/
  | sequenceUnfold
  /-- The right summand of a sum as an option, none where the sum is its left summand. -/
  | sumGetRight
  /-- The sum that is its right summand. -/
  | sumRight
  /-- The stream of the outputs that a step gives from a state upon the elements of a stream one
  after another, each from the state that the step before gives. -/
  | streamMapAccum
  /-- The stream of a state and of every state that a step gives upon the elements of a stream one
  after another. -/
  | streamScan
  /-- The computation of a monad that gives a value. -/
  | monadPure
  /-- The computation of a monad that gives the value that a function gives at the value of a
  computation. -/
  | monadMap
  /-- The computation of a monad that runs a computation and then the computation that a function
  gives at its value. -/
  | monadBind
  /-- The computation that fails with a value. -/
  | computationFail
  /-- The stream in a monad of the first components of the pairs that a step in the monad gives
  from a seed on, each from the second component of the pair before. -/
  | monadicStreamUnfold
  /-- The stream in a monad of the first components of the pairs that a step in the monad gives
  from a seed on, each from the second component of the pair before, until the step gives none. -/
  | monadicStreamUnfoldOption
  /-- The stream in a monad of the outputs that a step in the monad gives from a state upon the
  elements of a stream one after another, each from the state that the step before gives. -/
  | monadicStreamMapAccum
  /-- The stream in a monad of a state and of every state that a step in the monad gives upon the
  elements of a stream one after another. -/
  | monadicStreamScan
  /-- The stream in a monad of the values that a function gives at the elements of a stream in
  the monad. -/
  | monadicStreamMap
  /-- The value that an option holds, and a default where it holds none. -/
  | optionGetD
  /-- The sum whose right summand a function maps, and whose left summand stays as it is. -/
  | sumMap
  /-- The sum that is its left summand. -/
  | sumLeft
  /-- The resumption of the outputs that a step gives from a seed on, each from the state that the
  step before gives, which ends with the result that a step gives. -/
  | resumptionUnfold
  /-- The resumption in a monad of the outputs that a step in the monad gives from a seed on, each
  from the state that the step before gives, which ends with the result that a step gives. -/
  | monadicResumptionUnfold
  /-- The quotient of two rational numbers, and none where the divisor is 0. -/
  | rationalDivide
  /-- The quotient of two rational numbers, and 0 where the divisor is 0. -/
  | rationalQuotient
  /-- The lesser of two rational numbers. -/
  | rationalMinimum
  /-- The greater of two rational numbers. -/
  | rationalMaximum
  /-- Whether a rational number is less than another. -/
  | rationalLessThan
  /-- Whether a rational number is at most another. -/
  | rationalLessEqual
  /-- Whether two rational numbers are equal. -/
  | rationalEquals
  /-- The disjunction of two booleans. -/
  | booleanOr
  /-- The first of two values where a boolean holds, and the second where it does not. -/
  | booleanCond
  /-- The option of the value that a function gives at the values of two options, and none where
  either holds none. -/
  | optionMap₂
  /-- The computation of a monad that runs two computations one after another and gives the value
  that a function gives at their values. -/
  | monadMap₂
  /-- The sequence of the outputs of a resumption, which forgets its result. -/
  | resumptionOutputs
  /-- The stream in a monad of the outputs of a resumption in the monad, which forgets its
  result. -/
  | monadicResumptionOutputs
  /-- The boolean that holds. -/
  | booleanTrue
  /-- The boolean that does not hold. -/
  | booleanFalse
  /-- The list of the characters of a string, one for every code point. -/
  | stringCharacters
  /-- The string of a list of characters. -/
  | stringOfCharacters
  /-- The number of the elements of a list. -/
  | arrayLength
  /-- Whether a natural number is at most another. -/
  | naturalLessEqual
  /-- Whether two booleans both hold. -/
  | booleanAnd
  /-- Whether a boolean does not hold. -/
  | booleanNot
  /-- Whether a boolean implies another, their material implication. -/
  | booleanImplies
  /-- Whether exactly one of two booleans holds, their exclusive or. -/
  | booleanExclusiveOr
  /-- Whether two booleans are equivalent, both holding or neither. -/
  | booleanEquivalent
  /-- Whether a boolean holds and another does not, their difference. -/
  | booleanDifference
  /-- Whether a predicate holds of every element of a list. -/
  | arrayEvery
  /-- Whether a value is an element of a list. -/
  | arrayContains
  /-- The option of the first element of a list, which holds none where the list is empty. -/
  | arrayHead
  /-- The option of the last element of a list, which holds none where the list is empty. -/
  | arrayLast
  /-- Whether an option holds a value of which a predicate holds. -/
  | optionAny
  /-- The elements of a list before the first of which a predicate does not hold. -/
  | arrayTakeWhile
  /-- The list of the values that a function gives at the elements of a list. -/
  | arrayMap
  /-- The capital of a letter from {lit}`a` to {lit}`z`, and every other character as it is. -/
  | characterToUpper
  /-- Whether two characters are one. -/
  | characterEquals
  /-- Whether two characters differ. -/
  | characterNotEquals
  /-- Whether two natural numbers are equal. -/
  | naturalEquals
  /-- Whether two natural numbers differ. -/
  | naturalNotEquals
  /-- Whether a natural number is less than another. -/
  | naturalLessThan
  /-- The sum of two natural numbers. -/
  | naturalAdd
  /-- The difference of two natural numbers, and 0 where the subtrahend is the greater. -/
  | naturalSub
  /-- The product of two natural numbers. -/
  | naturalMul
  /-- The lesser of two natural numbers. -/
  | naturalMin
  /-- The greater of two natural numbers. -/
  | naturalMax
  /-- The value that a function gives from an initial value at the value before and every element
  of a list in turn, the left fold of the list. -/
  | arrayFoldl
  /-- The string of a string followed by a character. -/
  | stringPush
  /-- The quotient of two natural numbers rounded down, and 0 where the divisor is 0. -/
  | naturalDiv
  /-- The remainder of two natural numbers, and the dividend where the divisor is 0. -/
  | naturalMod
  /-- The integer of a natural number. -/
  | integerOfNatural
  /-- The negation of an integer. -/
  | integerNegate
  /-- The sum of two integers. -/
  | integerAdd
  /-- The difference of two integers. -/
  | integerSub
  /-- The product of two integers. -/
  | integerMul
  /-- The Euclidean quotient of two integers, and 0 where the divisor is 0. -/
  | integerDiv
  /-- The Euclidean remainder of two integers, never negative, and the dividend where the divisor
  is 0. -/
  | integerMod
  /-- Whether two integers are equal. -/
  | integerEquals
  /-- Whether two integers differ. -/
  | integerNotEquals
  /-- Whether an integer is less than another. -/
  | integerLessThan
  /-- Whether an integer is at most another. -/
  | integerLessEqual
  /-- The lesser of two integers. -/
  | integerMin
  /-- The greater of two integers. -/
  | integerMax
  /-- The natural number of an integer, and 0 where the integer is negative. -/
  | integerToNatural
  /-- The absolute value of an integer, a natural number. -/
  | integerAbsolute
  /-- The byte of a natural number modulo $`2^{8}`. -/
  | uint8OfNatural
  /-- The natural number of a byte. -/
  | uint8ToNatural
  /-- The sum of two bytes modulo $`2^{8}`. -/
  | uint8Add
  /-- The difference of two bytes modulo $`2^{8}`. -/
  | uint8Sub
  /-- The product of two bytes modulo $`2^{8}`. -/
  | uint8Mul
  /-- The quotient of two bytes rounded down, and 0 where the divisor is 0. -/
  | uint8Div
  /-- The remainder of two bytes, and the dividend where the divisor is 0. -/
  | uint8Mod
  /-- The conjunction of two bytes, bit by bit. -/
  | uint8And
  /-- The disjunction of two bytes, bit by bit. -/
  | uint8Or
  /-- The exclusive or of two bytes, bit by bit. -/
  | uint8Xor
  /-- The complement of a byte, bit by bit. -/
  | uint8Complement
  /-- A byte shifted to the left by a count of bits modulo 8, modulo $`2^{8}`. -/
  | uint8ShiftLeft
  /-- A byte shifted to the right by a count of bits modulo 8. -/
  | uint8ShiftRight
  /-- Whether two bytes are equal. -/
  | uint8Equals
  /-- Whether two bytes differ. -/
  | uint8NotEquals
  /-- Whether a byte is less than another. -/
  | uint8LessThan
  /-- Whether a byte is at most another. -/
  | uint8LessEqual
  /-- The integer modulo $`2^{32}` of a byte. -/
  | uint8ToUInt32
  /-- The integer modulo $`2^{32}` of a natural number. -/
  | uint32OfNatural
  /-- The natural number of an integer modulo $`2^{32}`. -/
  | uint32ToNatural
  /-- The sum of two integers modulo $`2^{32}`. -/
  | uint32Add
  /-- The difference of two integers modulo $`2^{32}`. -/
  | uint32Sub
  /-- The product of two integers modulo $`2^{32}`. -/
  | uint32Mul
  /-- The quotient of two integers modulo $`2^{32}` rounded down, and 0 where the divisor is 0. -/
  | uint32Div
  /-- The remainder of two integers modulo $`2^{32}`, and the dividend where the divisor is 0. -/
  | uint32Mod
  /-- The conjunction of two integers modulo $`2^{32}`, bit by bit. -/
  | uint32And
  /-- The disjunction of two integers modulo $`2^{32}`, bit by bit. -/
  | uint32Or
  /-- The exclusive or of two integers modulo $`2^{32}`, bit by bit. -/
  | uint32Xor
  /-- The complement of an integer modulo $`2^{32}`, bit by bit. -/
  | uint32Complement
  /-- An integer modulo $`2^{32}` shifted to the left by a count of bits modulo 32. -/
  | uint32ShiftLeft
  /-- An integer modulo $`2^{32}` shifted to the right by a count of bits modulo 32. -/
  | uint32ShiftRight
  /-- Whether two integers modulo $`2^{32}` are equal. -/
  | uint32Equals
  /-- Whether two integers modulo $`2^{32}` differ. -/
  | uint32NotEquals
  /-- Whether an integer modulo $`2^{32}` is less than another. -/
  | uint32LessThan
  /-- Whether an integer modulo $`2^{32}` is at most another. -/
  | uint32LessEqual
  /-- The byte of an integer modulo $`2^{32}`, its remainder modulo $`2^{8}`. -/
  | uint32ToUInt8
  /-- The floating-point number nearest to a natural number. -/
  | floatOfNatural
  /-- The negation of a floating-point number. -/
  | floatNegate
  /-- The sum of two floating-point numbers, rounded. -/
  | floatAdd
  /-- The difference of two floating-point numbers, rounded. -/
  | floatSub
  /-- The product of two floating-point numbers, rounded. -/
  | floatMul
  /-- The quotient of two floating-point numbers, rounded. -/
  | floatDiv
  /-- Whether a floating-point number is less than another. -/
  | floatLessThan
  /-- Whether a floating-point number is at most another. -/
  | floatLessEqual
  /-- Whether two floating-point numbers are equal, which a NaN never is. -/
  | floatEquals
  /-- Whether two floating-point numbers differ, which a NaN always does. -/
  | floatNotEquals
  /-- The lesser of two floating-point numbers. -/
  | floatMin
  /-- The greater of two floating-point numbers. -/
  | floatMax
  /-- The greatest integer at most a floating-point number. -/
  | floatFloor
  /-- The least integer at least a floating-point number. -/
  | floatCeil
  /-- The integer nearest to a floating-point number, away from 0 at a tie. -/
  | floatRound
  /-- The square root of a floating-point number, rounded. -/
  | floatSqrt
  /-- The absolute value of a floating-point number. -/
  | floatAbsolute
  /-- The byte of a floating-point number rounded toward 0, 0 below 0 and at a NaN, and $`2^{8} - 1`
  from $`2^{8}` on. -/
  | floatToUInt8
  /-- The integer modulo $`2^{32}` of a floating-point number rounded toward 0, 0 below 0 and at a
  NaN, and $`2^{32} - 1` from $`2^{32}` on. -/
  | floatToUInt32
  /-- The array of bytes without elements. -/
  | byteArrayEmpty
  /-- The array of the bytes of an array. -/
  | byteArrayOfArray
  /-- The number of the bytes of an array. -/
  | byteArraySize
  /-- The byte of an array at an index below its size. -/
  | byteArrayGet
  /-- The array of bytes followed by a byte. -/
  | byteArrayPush
  /-- The array of bytes with the byte at an index below its size replaced. -/
  | byteArraySet
  /-- The array of floating-point numbers without elements. -/
  | floatArrayEmpty
  /-- The array of the floating-point numbers of an array. -/
  | floatArrayOfArray
  /-- The number of the floating-point numbers of an array. -/
  | floatArraySize
  /-- The floating-point number of an array at an index below its size. -/
  | floatArrayGet
  /-- The array of floating-point numbers followed by a floating-point number. -/
  | floatArrayPush
  /-- The array of floating-point numbers with the one at an index below its size replaced. -/
  | floatArraySet
  /-- The element of an array at an index below its size. -/
  | arrayGet
  /-- The option of the element of an array at an index, which holds none from the size on. -/
  | arrayGetOption
  /-- The number of the elements of an array. -/
  | arraySize
  deriving Repr, DecidableEq

vocabulary Primitive

/-- A combinator of the wiring of machines, a function of the theory that the compiler of a diagram
of signals applies to build the machine of the diagram. -/
inductive Combinator where
  /-- The machine that gives every input as its output. -/
  | identity
  /-- The machine that gives upon every input the value of a function at the input. -/
  | ofFunction
  /-- The machine that feeds every output of a machine into another as its input. -/
  | series
  /-- The machine that runs two machines side by side, each upon its part of every input. -/
  | parallel
  /-- The machine that feeds a part of every output of a machine back into its next input. -/
  | feedback
  deriving Repr, DecidableEq

vocabulary Combinator

end Translator.Core

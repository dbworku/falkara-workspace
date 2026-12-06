/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

meta import Mathlib.Init -- shake: keep

/-!
# Vocabulary

The module defines the four closed vocabularies of the core, each with every value and the word
that names it: the formers of the types of the core, such as the rational numbers or the options,
the structural parts of a term or a type, such as a pair or the object of a functor, the
primitives, the operations of a library that every target implements by a rule of its own, such as
the sum of two rational numbers, and the combinators of the wiring of machines, such as two
machines in series, which the compiler of a diagram of signals builds its term of.

## Implementation Notes

A rule names a value of a vocabulary by a word, as a rule is read from text, and every vocabulary
lists its values once, so the words and the values stay one to one.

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
  deriving Repr, DecidableEq

/-- Every former, in the order of its declaration. -/
def Former.all : List Former :=
  [.rational, .string, .boolean, .unit, .option, .array, .stream, .sequence, .product, .sum,
    .reader, .except, .identity, .monadicStream, .resumption, .monadicResumption, .character,
    .natural]

/-- Gives the word that names a former in a rule. -/
def Former.word : Former → String
  | .rational => "rational"
  | .string => "string"
  | .boolean => "boolean"
  | .unit => "unit"
  | .option => "option"
  | .array => "array"
  | .stream => "stream"
  | .sequence => "sequence"
  | .product => "product"
  | .sum => "sum"
  | .reader => "reader"
  | .except => "except"
  | .identity => "identity"
  | .monadicStream => "monadicStream"
  | .resumption => "resumption"
  | .monadicResumption => "monadicResumption"
  | .character => "character"
  | .natural => "natural"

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
  deriving Repr, DecidableEq

/-- Every structural part, in the order of its declaration. -/
def Structural.all : List Structural :=
  [.functor, .functorObject, .functorMap, .category, .types, .typeFunctor, .identityFunctor,
    .identityMorphism, .composition, .hom, .typeHom, .opposite, .toOpposite, .fromOpposite, .pair,
    .first, .second, .coercion, .head, .morphism, .resumptionPrefix, .characterLiteral,
    .naturalLiteral, .arrayCons, .arrayNil, .unitValue]

/-- Gives the word that names a structural part in a rule. -/
def Structural.word : Structural → String
  | .functor => "functor"
  | .functorObject => "functorObject"
  | .functorMap => "functorMap"
  | .category => "category"
  | .types => "types"
  | .typeFunctor => "typeFunctor"
  | .identityFunctor => "identityFunctor"
  | .identityMorphism => "identityMorphism"
  | .composition => "composition"
  | .hom => "hom"
  | .typeHom => "typeHom"
  | .opposite => "opposite"
  | .toOpposite => "toOpposite"
  | .fromOpposite => "fromOpposite"
  | .pair => "pair"
  | .first => "first"
  | .second => "second"
  | .coercion => "coercion"
  | .head => "head"
  | .morphism => "morphism"
  | .resumptionPrefix => "resumptionPrefix"
  | .characterLiteral => "characterLiteral"
  | .naturalLiteral => "naturalLiteral"
  | .arrayCons => "arrayCons"
  | .arrayNil => "arrayNil"
  | .unitValue => "unitValue"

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
  deriving Repr, DecidableEq

/-- Every primitive, in the order of its declaration. -/
def Primitive.all : List Primitive :=
  [.rationalLiteral, .rationalNegate, .rationalAdd, .rationalSubtract, .rationalMultiply,
    .optionSome, .optionNone, .streamMap, .sequenceMap, .streamZip, .streamCons, .streamTail,
    .sequenceDestruct, .streamConst, .sequenceNil, .sequenceCons, .optionMap, .streamUnfold,
    .sequenceUnfold, .sumGetRight, .sumRight, .streamMapAccum, .streamScan, .monadPure, .monadMap,
    .monadBind, .computationFail, .monadicStreamUnfold, .monadicStreamUnfoldOption,
    .monadicStreamMapAccum, .monadicStreamScan, .monadicStreamMap, .optionGetD, .sumMap, .sumLeft,
    .resumptionUnfold, .monadicResumptionUnfold, .rationalDivide, .rationalQuotient,
    .rationalMinimum, .rationalMaximum, .rationalLessThan, .rationalLessEqual, .rationalEquals,
    .booleanOr, .booleanCond, .optionMap₂, .monadMap₂,
    .resumptionOutputs, .monadicResumptionOutputs, .booleanTrue, .booleanFalse,
    .stringCharacters, .stringOfCharacters, .arrayLength, .naturalLessEqual, .booleanAnd,
    .booleanNot, .booleanImplies, .booleanExclusiveOr, .booleanEquivalent, .booleanDifference,
    .arrayEvery,
    .arrayContains, .arrayHead, .arrayLast, .optionAny, .arrayTakeWhile, .arrayMap,
    .characterToUpper, .characterEquals, .characterNotEquals, .naturalEquals, .naturalNotEquals,
    .naturalLessThan, .naturalAdd, .naturalSub, .naturalMul, .naturalMin, .naturalMax,
    .arrayFoldl, .stringPush]

/-- Gives the word that names a primitive in a rule. -/
def Primitive.word : Primitive → String
  | .rationalLiteral => "rationalLiteral"
  | .rationalNegate => "rationalNegate"
  | .rationalAdd => "rationalAdd"
  | .rationalSubtract => "rationalSubtract"
  | .rationalMultiply => "rationalMultiply"
  | .optionSome => "optionSome"
  | .optionNone => "optionNone"
  | .streamMap => "streamMap"
  | .sequenceMap => "sequenceMap"
  | .streamZip => "streamZip"
  | .streamCons => "streamCons"
  | .streamTail => "streamTail"
  | .sequenceDestruct => "sequenceDestruct"
  | .streamConst => "streamConst"
  | .sequenceNil => "sequenceNil"
  | .sequenceCons => "sequenceCons"
  | .optionMap => "optionMap"
  | .streamUnfold => "streamUnfold"
  | .sequenceUnfold => "sequenceUnfold"
  | .sumGetRight => "sumGetRight"
  | .sumRight => "sumRight"
  | .streamMapAccum => "streamMapAccum"
  | .streamScan => "streamScan"
  | .monadPure => "monadPure"
  | .monadMap => "monadMap"
  | .monadBind => "monadBind"
  | .computationFail => "computationFail"
  | .monadicStreamUnfold => "monadicStreamUnfold"
  | .monadicStreamUnfoldOption => "monadicStreamUnfoldOption"
  | .monadicStreamMapAccum => "monadicStreamMapAccum"
  | .monadicStreamScan => "monadicStreamScan"
  | .monadicStreamMap => "monadicStreamMap"
  | .optionGetD => "optionGetD"
  | .sumMap => "sumMap"
  | .sumLeft => "sumLeft"
  | .resumptionUnfold => "resumptionUnfold"
  | .monadicResumptionUnfold => "monadicResumptionUnfold"
  | .rationalDivide => "rationalDivide"
  | .rationalQuotient => "rationalQuotient"
  | .rationalMinimum => "rationalMinimum"
  | .rationalMaximum => "rationalMaximum"
  | .rationalLessThan => "rationalLessThan"
  | .rationalLessEqual => "rationalLessEqual"
  | .rationalEquals => "rationalEquals"
  | .booleanOr => "booleanOr"
  | .booleanCond => "booleanCond"
  | .optionMap₂ => "optionMap₂"
  | .monadMap₂ => "monadMap₂"
  | .resumptionOutputs => "resumptionOutputs"
  | .monadicResumptionOutputs => "monadicResumptionOutputs"
  | .booleanTrue => "booleanTrue"
  | .booleanFalse => "booleanFalse"
  | .stringCharacters => "stringCharacters"
  | .stringOfCharacters => "stringOfCharacters"
  | .arrayLength => "arrayLength"
  | .naturalLessEqual => "naturalLessEqual"
  | .booleanAnd => "booleanAnd"
  | .booleanNot => "booleanNot"
  | .booleanImplies => "booleanImplies"
  | .booleanExclusiveOr => "booleanExclusiveOr"
  | .booleanEquivalent => "booleanEquivalent"
  | .booleanDifference => "booleanDifference"
  | .arrayEvery => "arrayEvery"
  | .arrayContains => "arrayContains"
  | .arrayHead => "arrayHead"
  | .arrayLast => "arrayLast"
  | .optionAny => "optionAny"
  | .arrayTakeWhile => "arrayTakeWhile"
  | .arrayMap => "arrayMap"
  | .characterToUpper => "characterToUpper"
  | .characterEquals => "characterEquals"
  | .characterNotEquals => "characterNotEquals"
  | .naturalEquals => "naturalEquals"
  | .naturalNotEquals => "naturalNotEquals"
  | .naturalLessThan => "naturalLessThan"
  | .naturalAdd => "naturalAdd"
  | .naturalSub => "naturalSub"
  | .naturalMul => "naturalMul"
  | .naturalMin => "naturalMin"
  | .naturalMax => "naturalMax"
  | .arrayFoldl => "arrayFoldl"
  | .stringPush => "stringPush"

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

/-- Every combinator, in the order of its declaration. -/
def Combinator.all : List Combinator :=
  [.identity, .ofFunction, .series, .parallel, .feedback]

/-- Gives the word that names a combinator in a rule. -/
def Combinator.word : Combinator → String
  | .identity => "identity"
  | .ofFunction => "ofFunction"
  | .series => "series"
  | .parallel => "parallel"
  | .feedback => "feedback"

end Translator.Core

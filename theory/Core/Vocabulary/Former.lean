/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

meta import Mathlib.Init -- shake: keep

import Core.Command

/-!
# Former

The module defines the closed vocabularies of the core that a reading takes apart beside the
primitives, each with every value and the word that names it: the formers of the types of the core,
such as the rational numbers or the options, the structural parts of a term or a type, such as a
pair or the object of a functor, and the combinators of the wiring of machines, such as two machines
in series, which the compiler of a diagram of signals builds its term of.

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
  /-- Signed 32-bit words. -/
  | int32
  /-- IEEE binary32 values. -/
  | float32
  /-- Finite arrays represented by Int32Array. -/
  | int32Array
  /-- Finite arrays represented by Uint32Array. -/
  | uint32Array
  /-- Finite arrays represented by Float32Array. -/
  | float32Array
  /-- An immutable binary32 or binary64 input view. -/
  | samples
  /-- A checked operation on caller-provided binary64 views. -/
  | float64Writer
  /-- An operation appending complete records to a caller-owned word sink. -/
  | recordWriter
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
  /-- A rational constant given by its numerator and denominator. -/
  | rationalFraction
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

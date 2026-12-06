/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Reference
public import Core.Vocabulary

/-!
# Type

The module defines the types of the core of the translator, which neither the theory nor a target
dictates: the primitive types, the characters and the natural numbers among them, the other types of
numbers and of arrays of numbers, the type parameters, the object of a type lambda, options, arrays,
streams, sequences, products, sums, computations, objects of type constructors, declarations of the
theory with their arguments, functions, and morphisms of the category of types, with the type
constructors and the arguments they take, and the schemas of the types of data.

## Implementation Notes

A product holds an optional presentation, the declaration of the functor whose object the product
is, where that declaration names the fields of the product, as a product that a functor gives and
any other product are one type in Lean but take two forms in a target.

An infinite stream and a sequence, which may end, are types of their own, so a target tells them
apart even where it writes both alike. A stream in the monad of the computations that read
requirements and may fail is a type of its own as well, with the failure and the requirements of
its computations, as a target that writes the monad as computations of its own writes such a stream
as a stream of them.

A morphism of the category of types is a type of its own beside a function type, as Lean tells
{lit}`X ⟶ Y` from {lit}`X → Y`, so a target that is Lean writes each back as it was read, while
every other target writes a morphism as a function, which takes the parameters of the function type
that the morphism gives after its own.

A declaration of the theory carries, for every argument, the polarities at which the declaration
takes it, which the reading of the theory gives from the definition of the declaration, so a
target annotates the variance of a type parameter from the types of its own declaration alone.

The types, the type constructors, and the arguments derive {name}`BEq` in place of
{name}`DecidableEq`, as Lean derives no decidable equality for an inductive type nested in a list.
-/

public section

namespace Translator.Core

mutual

/-- A type of the core. -/
inductive TypeTerm where
  /-- The rational numbers. -/
  | rational
  /-- The strings. -/
  | string
  /-- The booleans. -/
  | boolean
  /-- The type of one value. -/
  | unit
  /-- The characters, the code points of Unicode. -/
  | character
  /-- The natural numbers. -/
  | natural
  /-- A type of numbers other than the natural numbers, or of finite arrays of numbers, that every
  target holds as a type of its own, by its former. -/
  | numeric (former : Former)
  /-- A type parameter by its name. -/
  | parameter (name : String)
  /-- The object of a type lambda, the type it maps. -/
  | target
  /-- The options of a type. -/
  | option (element : TypeTerm)
  /-- The finite arrays of a type. -/
  | array (element : TypeTerm)
  /-- The infinite streams of a type. -/
  | stream (element : TypeTerm)
  /-- The sequences of a type, streams that may end. -/
  | sequence (element : TypeTerm)
  /-- A product by its fields, presented as the declaration of its functor names it where it has a
  presentation. -/
  | product (presentation : Option Reference) (fields : List NamedType)
  /-- A binary sum, whose right summand is the one a computation goes on with. -/
  | sum (left right : TypeTerm)
  /-- A computation that reads requirements and either fails or succeeds. -/
  | computation (success failure requirements : TypeTerm)
  /-- A stream whose elements come one computation after another, each of which reads
  requirements and may fail. -/
  | computationStream (element failure requirements : TypeTerm)
  /-- A resumption, a stream of outputs that may end in a result. -/
  | resumption (element result : TypeTerm)
  /-- A resumption whose steps come one computation after another, each of which reads
  requirements and may fail. -/
  | computationResumption (element result failure requirements : TypeTerm)
  /-- The object of a type constructor at a type. -/
  | apply (constructor : Constructor) (argument : TypeTerm)
  /-- A declaration of the theory with its arguments, each with the polarities at which the
  declaration takes it. -/
  | named (reference : Reference) (arguments : List Argument) (variances : List (List Bool))
  /-- A function by its type parameters, its parameters, and its result. -/
  | function (typeParameters : List String) (parameters : List NamedType) (result : TypeTerm)
  /-- A morphism of the category of types by its domain, with the name that a target gives its
  parameter, and its codomain. -/
  | morphism (domain : NamedType) (codomain : TypeTerm)

/-- A type constructor of the core. -/
inductive Constructor where
  /-- A type constructor that is a parameter, by its name. -/
  | parameter (name : String)
  /-- The identity, by the declaration that labels the identity functor. -/
  | identity (label : Reference)
  /-- The options. -/
  | option
  /-- A declaration of the theory with its arguments, each with the polarities at which the
  declaration takes it. -/
  | named (reference : Reference) (arguments : List Argument) (variances : List (List Bool))

/-- An argument of a declaration, a type or a type constructor. -/
inductive Argument where
  /-- A type. -/
  | type (type : TypeTerm)
  /-- A type constructor. -/
  | constructor (constructor : Constructor)

/-- A type with a name, a field of a product or a parameter of a function. -/
inductive NamedType where
  /-- A type by its name. -/
  | mk (name : String) (type : TypeTerm)

end

deriving instance Repr, BEq for TypeTerm, Constructor, Argument, NamedType

/-- Gives the parameters and the result of a type as a target writes it, where a morphism of the
category of types is a function: those of a function type without type parameters, the parameter of
the domain of a morphism followed by the parameters of the function type without type parameters
that it gives, and no parameters and the type itself otherwise. -/
def TypeTerm.parametersAndResult : TypeTerm → List NamedType × TypeTerm
  | .function [] parameters result => (parameters, result)
  | .morphism domain (.function [] parameters result) => (domain :: parameters, result)
  | .morphism domain codomain => ([domain], codomain)
  | type => ([], type)

/-- The schema of a type of data, which decodes a value of the type. -/
inductive Schema where
  /-- The schema of the rational numbers. -/
  | rational
  /-- The schema of the strings. -/
  | string
  /-- The schema of the booleans. -/
  | boolean
  /-- The schema of the options of a type. -/
  | option (element : Schema)
  /-- The schema of the finite arrays of a type. -/
  | array (element : Schema)
  /-- The schema of a declaration of the theory. -/
  | named (reference : Reference)
  deriving Repr, DecidableEq

end Translator.Core

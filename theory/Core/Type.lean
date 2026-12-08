/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Reference
public import Core.Vocabulary -- shake: keep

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
@[expose] def TypeTerm.parametersAndResult : TypeTerm → List NamedType × TypeTerm
  | .function [] parameters result => (parameters, result)
  | .morphism domain (.function [] parameters result) => (domain :: parameters, result)
  | .morphism domain codomain => ([domain], codomain)
  | type => ([], type)

mutual

/-- Kernel-reducible structural equality on {name}`TypeTerm`. -/
@[expose] def TypeTerm.equal : TypeTerm → TypeTerm → Bool
  | .rational, .rational | .string, .string | .boolean, .boolean | .unit, .unit
  | .character, .character | .natural, .natural | .target, .target => true
  | .numeric a, .numeric b => a.ctorIdx == b.ctorIdx
  | .parameter a, .parameter b => a == b
  | .option a, .option b | .array a, .array b | .stream a, .stream b
  | .sequence a, .sequence b => TypeTerm.equal a b
  | .product p₁ f₁, .product p₂ f₂ =>
    (match p₁, p₂ with
      | none, none => true
      | some a, some b => a.equal b
      | _, _ => false) && NamedType.equalList f₁ f₂
  | .sum a₁ b₁, .sum a₂ b₂ | .resumption a₁ b₁, .resumption a₂ b₂ =>
    TypeTerm.equal a₁ a₂ && TypeTerm.equal b₁ b₂
  | .computation a₁ b₁ c₁, .computation a₂ b₂ c₂
  | .computationStream a₁ b₁ c₁, .computationStream a₂ b₂ c₂ =>
    TypeTerm.equal a₁ a₂ && TypeTerm.equal b₁ b₂ && TypeTerm.equal c₁ c₂
  | .computationResumption a₁ b₁ c₁ d₁, .computationResumption a₂ b₂ c₂ d₂ =>
    TypeTerm.equal a₁ a₂ && TypeTerm.equal b₁ b₂ && TypeTerm.equal c₁ c₂ && TypeTerm.equal d₁ d₂
  | .apply c₁ a₁, .apply c₂ a₂ => Constructor.equal c₁ c₂ && TypeTerm.equal a₁ a₂
  | .named r₁ a₁ v₁, .named r₂ a₂ v₂ =>
    r₁.equal r₂ && Argument.equalList a₁ a₂ && v₁ == v₂
  | .function tp₁ p₁ r₁, .function tp₂ p₂ r₂ =>
    tp₁ == tp₂ && NamedType.equalList p₁ p₂ && TypeTerm.equal r₁ r₂
  | .morphism d₁ c₁, .morphism d₂ c₂ => NamedType.equal d₁ d₂ && TypeTerm.equal c₁ c₂
  | _, _ => false

/-- Kernel-reducible structural equality on {name}`Constructor`. -/
@[expose] def Constructor.equal : Constructor → Constructor → Bool
  | .parameter a, .parameter b => a == b
  | .identity a, .identity b => a.equal b
  | .option, .option => true
  | .named r₁ a₁ v₁, .named r₂ a₂ v₂ => r₁.equal r₂ && Argument.equalList a₁ a₂ && v₁ == v₂
  | _, _ => false

/-- Kernel-reducible structural equality on {name}`Argument`. -/
@[expose] def Argument.equal : Argument → Argument → Bool
  | .type a, .type b => TypeTerm.equal a b
  | .constructor a, .constructor b => Constructor.equal a b
  | _, _ => false

/-- Kernel-reducible structural equality on lists of {name}`Argument`. -/
@[expose] def Argument.equalList : List Argument → List Argument → Bool
  | [], [] => true
  | a :: as, b :: bs => Argument.equal a b && Argument.equalList as bs
  | _, _ => false

/-- Kernel-reducible structural equality on {name}`NamedType`. -/
@[expose] def NamedType.equal : NamedType → NamedType → Bool
  | .mk n₁ t₁, .mk n₂ t₂ => n₁ == n₂ && TypeTerm.equal t₁ t₂

/-- Kernel-reducible structural equality on lists of {name}`NamedType`. -/
@[expose] def NamedType.equalList : List NamedType → List NamedType → Bool
  | [], [] => true
  | a :: as, b :: bs => NamedType.equal a b && NamedType.equalList as bs
  | _, _ => false

end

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

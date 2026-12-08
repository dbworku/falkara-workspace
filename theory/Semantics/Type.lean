/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Reference
public import Falkara.Simulation.MonadicResumption
public import Mathlib.CategoryTheory.Types.Basic

/-!
# Type

The module defines the semantic types, the types of the core as the meaning reads them, the type of
Lean that each stands for, given the types of Lean that the structures, the type parameters, and the
monad stand for, and the decision whether two references are one.

## Implementation Notes

A semantic type is a type of its own rather than a type of the core, as the meaning compares two
semantic types where a variable of one type stands at another, which a type of the core, nested in
a list, decides by no equality that Lean derives. A type parameter stands for the type of Lean that
the interpretation gives it, a computation for the monad that the interpretation gives, and a
stream and a resumption in the monad for those of the monad. Every type lies in the lowest universe,
so the meaning speaks of a definition of the theory at the lowest universe alone, as the rational
numbers, the strings, and every other type of data lie there, and no universe lifts into another by
definition. A record is a chain of fields, each by its name, which ends in the type of one value,
rather than a list of fields, for the same reason as the semantic types are a type of their own.

A product holds the names of its two fields where a declaration names them, such as the output and
the next state of a step, as the meaning reads a field of it by its name and a target writes it as
an object rather than a tuple. The meaning ignores the names, while two products of different names
are two types, so an element of a tuple reads a product without names alone and a pair is a product
of its own names alone.

A morphism of the category of types stands for the morphism of Lean, as the theory states the
structure of a coalgebra as a morphism.

Two references are one where their names are one component by component, as the module decides,
since Lean holds the equality of its names opaque to its kernel, which would stop the meaning of a
term that compares two references short of a value.
-/

@[expose] public section

namespace Translator.Core

open CategoryTheory

/-- Decides whether two names are one, component by component. -/
def nameDecEq : (first second : Lean.Name) → Decidable (first = second)
  | .anonymous, .anonymous => isTrue rfl
  | .str firstPrefix firstString, .str secondPrefix secondString =>
    match nameDecEq firstPrefix secondPrefix, decEq firstString secondString with
    | isTrue samePrefix, isTrue sameString => isTrue (by subst samePrefix sameString; rfl)
    | isFalse differ, _ => isFalse fun same ↦ differ (Lean.Name.str.inj same).1
    | _, isFalse differ => isFalse fun same ↦ differ (Lean.Name.str.inj same).2
  | .num firstPrefix firstNumber, .num secondPrefix secondNumber =>
    match nameDecEq firstPrefix secondPrefix, decEq firstNumber secondNumber with
    | isTrue samePrefix, isTrue sameNumber => isTrue (by subst samePrefix sameNumber; rfl)
    | isFalse differ, _ => isFalse fun same ↦ differ (Lean.Name.num.inj same).1
    | _, isFalse differ => isFalse fun same ↦ differ (Lean.Name.num.inj same).2
  | .anonymous, .str .. | .anonymous, .num .. | .str .., .anonymous | .str .., .num ..
  | .num .., .anonymous | .num .., .str .. => isFalse Lean.Name.noConfusion

/-- Decides whether two references are one, field by field. -/
def Reference.decEq : (first second : Reference) → Decidable (first = second)
  | ⟨firstDeclaration, firstModule, firstWords, firstTakes⟩,
    ⟨secondDeclaration, secondModule, secondWords, secondTakes⟩ =>
    match nameDecEq firstDeclaration secondDeclaration, nameDecEq firstModule secondModule,
      _root_.decEq firstWords secondWords, _root_.decEq firstTakes secondTakes with
    | isTrue sameDeclaration, isTrue sameModule, isTrue sameWords, isTrue sameTakes =>
      isTrue (by subst sameDeclaration sameModule sameWords sameTakes; rfl)
    | isFalse differ, _, _, _ => isFalse fun same ↦ differ (Reference.mk.inj same).1
    | _, isFalse differ, _, _ => isFalse fun same ↦ differ (Reference.mk.inj same).2.1
    | _, _, isFalse differ, _ => isFalse fun same ↦ differ (Reference.mk.inj same).2.2.1
    | _, _, _, isFalse differ => isFalse fun same ↦ differ (Reference.mk.inj same).2.2.2

/-- The decision of the semantics whether two references are one, which the kernel of Lean
reduces. -/
scoped instance (priority := high) decidableEqReference : DecidableEq Reference := Reference.decEq

mutual

/-- A semantic type, a type of the core as the meaning reads it, whose type parameters, monad, and
structures stand for the types of Lean that an interpretation gives them. -/
inductive SemanticType where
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
  /-- The values of {name}`Int`. -/
  | integer
  /-- The values of {name}`UInt8`. -/
  | uint8
  /-- The values of {name}`UInt32`. -/
  | uint32
  /-- The values of {name}`Float`. -/
  | float
  /-- The values of {name}`ByteArray`. -/
  | byteArray
  /-- The values of {name}`FloatArray`. -/
  | floatArray
  /-- A structure of the theory by its declaration. -/
  | named (reference : Reference)
  /-- A type parameter by its name. -/
  | parameter (name : String)
  /-- The options of a type. -/
  | option (element : SemanticType)
  /-- The finite arrays of a type. -/
  | array (element : SemanticType)
  /-- The infinite streams of a type. -/
  | stream (element : SemanticType)
  /-- The sequences of a type, streams that may end. -/
  | sequence (element : SemanticType)
  /-- The resumptions of a type of outputs that end in a result where they end. -/
  | resumption (element result : SemanticType)
  /-- The product of two types, with the names of its two fields where a declaration names
  them. -/
  | product (fields : Option (String × String)) (first second : SemanticType)
  /-- The binary sum of two types. -/
  | sum (left right : SemanticType)
  /-- The functions of parameters taken at once into a codomain. -/
  | function (domains : SemanticTypes) (codomain : SemanticType)
  /-- The morphisms of the category of types from a type to a type. -/
  | morphism (domain codomain : SemanticType)
  /-- The computations of a type in the monad of the interpretation. -/
  | monadic (element : SemanticType)
  /-- The streams of a type in the monad of the interpretation. -/
  | monadicStream (element : SemanticType)
  /-- The resumptions of a type of outputs in the monad of the interpretation. -/
  | monadicResumption (element result : SemanticType)
  /-- The record without fields. -/
  | recordNil
  /-- A record by its first field, its name and its type, and the record of the rest. -/
  | recordCons (name : String) (type rest : SemanticType)

/-- The parameter types of a function taken at once, in order. -/
inductive SemanticTypes where
  /-- No parameters. -/
  | nil
  /-- A first parameter type and the rest. -/
  | cons (head : SemanticType) (tail : SemanticTypes)

end

deriving instance Repr, DecidableEq for SemanticType, SemanticTypes

/-- Converts a list of semantic types into parameter types in order. -/
def SemanticTypes.ofList : List SemanticType → SemanticTypes
  | [] => .nil
  | head :: tail => .cons head (SemanticTypes.ofList tail)

/-- Gives the list of semantic types of parameters taken at once. -/
def SemanticTypes.toList : SemanticTypes → List SemanticType
  | .nil => []
  | .cons head tail => head :: tail.toList

/-- Gives the number of parameter types. -/
def SemanticTypes.length : SemanticTypes → ℕ
  | .nil => 0
  | .cons _ tail => tail.length + 1

/-- Gives the semantic type of a function of one parameter. -/
abbrev SemanticType.unary (domain codomain : SemanticType) : SemanticType :=
  .function (.cons domain .nil) codomain

/-- Gives the semantic type of a function of two parameters taken at once. -/
abbrev SemanticType.binary (first second codomain : SemanticType) : SemanticType :=
  .function (.cons first (.cons second .nil)) codomain

/-- The types of Lean that the names of the semantic types stand for: a structure of the theory by
its declaration, a type parameter by its name, and the monad of the computations. -/
structure Types where
  /-- The type of Lean that every structure stands for. -/
  named : Reference → Type
  /-- The type of Lean that every type parameter stands for. -/
  parameters : String → Type
  /-- The monad of the computations. -/
  monad : Type → Type

mutual

/-- Gives the type of Lean that a semantic type stands for, given the types that its names stand
for. -/
def SemanticType.Denotation (types : Types) : SemanticType → Type
  | .rational => Rat
  | .string => String
  | .boolean => Bool
  | .unit => Unit
  | .character => Char
  | .natural => ℕ
  | .integer => Int
  | .uint8 => UInt8
  | .uint32 => UInt32
  | .float => Float
  | .byteArray => ByteArray
  | .floatArray => FloatArray
  | .named reference => types.named reference
  | .parameter name => types.parameters name
  | .option element => Option (element.Denotation types)
  | .array element => List (element.Denotation types)
  | .stream element => Stream' (element.Denotation types)
  | .sequence element => Stream'.Seq (element.Denotation types)
  | .resumption element result =>
    Falkara.Simulation.Resumption (element.Denotation types) (result.Denotation types)
  | .product _ first second => first.Denotation types × second.Denotation types
  | .sum left right => left.Denotation types ⊕ right.Denotation types
  | .function domains codomain => domains.Denotation types (codomain.Denotation types)
  | .morphism domain codomain => domain.Denotation types ⟶ codomain.Denotation types
  | .monadic element => types.monad (element.Denotation types)
  | .monadicStream element =>
    Falkara.Simulation.MonadicStream types.monad (element.Denotation types)
  | .monadicResumption element result =>
    Falkara.Simulation.MonadicResumption types.monad (element.Denotation types)
      (result.Denotation types)
  | .recordNil => Unit
  | .recordCons _ type rest => type.Denotation types × rest.Denotation types

/-- Gives the function type of Lean that parameters taken at once into a codomain stand for. -/
def SemanticTypes.Denotation (types : Types) : SemanticTypes → Type → Type
  | .nil, codomain => codomain
  | .cons domain rest, codomain => domain.Denotation types → rest.Denotation types codomain

end

/-- Gives the equality of Lean of a string, a boolean, a character, or a natural number, or none
for every other semantic type. Rational numbers are excluded because JavaScript
{lit}`Array.includes` compares objects by reference rather than by value. -/
def SemanticType.equality? (types : Types) :
    (type : SemanticType) → Option (BEq (type.Denotation types))
  | .string => some (inferInstanceAs (BEq String))
  | .boolean => some (inferInstanceAs (BEq Bool))
  | .character => some (inferInstanceAs (BEq Char))
  | .natural => some (inferInstanceAs (BEq ℕ))
  | _ => none

/-- Gives the type of a field of a product that names its fields or of a record by its name, and
its value at a value of the product or the record, or none where it has no field of the name. -/
def SemanticType.field? (types : Types) : (whole : SemanticType) → String →
    Option ((type : SemanticType) × (whole.Denotation types → type.Denotation types))
  | .product (some (firstName, secondName)) first second, name =>
    if firstName = name then some ⟨first, fun value ↦ value.1⟩
    else if secondName = name then some ⟨second, fun value ↦ value.2⟩
    else none
  | .recordCons field type rest, name =>
    if field = name then some ⟨type, fun value ↦ value.1⟩
    else (rest.field? types name).map fun found ↦ ⟨found.1, fun value ↦ found.2 value.2⟩
  | _, _ => none

/-- Gives the semantic type of a function of parameters taken at once into a codomain, and the
codomain itself where there are no parameters. -/
def SemanticType.ofParameters : List SemanticType → SemanticType → SemanticType
  | [], codomain => codomain
  | parameters, codomain => .function (.ofList parameters) codomain

/-- Gives the semantic type of the value that a value of a semantic type gives called with a number
of arguments at once: the type itself for none, the codomain of a function of as many parameters,
and the codomain of a morphism for one. -/
def SemanticType.called? : SemanticType → ℕ → Option SemanticType
  | type, 0 => some type
  | .function domains codomain, count => if count = domains.length then some codomain else none
  | .morphism _ codomain, 1 => some codomain
  | _, _ => none

end Translator.Core

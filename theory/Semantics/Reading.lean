/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Declaration
public import Semantics.Type

/-!
# Reading

The module defines the reading of a type of the core as a semantic type, as the type of a parameter
or of the result of a function, where a bundled structure reads as the record of its fields, and as
the signature of a function.

## Implementation Notes

A bundled structure, such as a kind of system, holds a type, its carrier, which lies in a universe
above the semantic types, so it reads as the record of its other fields alone, at a type parameter
of the function for its carrier, as the signature of a function names the carrier of every bundled
structure that it takes by a type parameter.
-/

@[expose] public section

namespace Translator.Core

/-- What a type of the core reads as beside itself: the semantic type of every type parameter that
stands for another type than itself, the type parameters of type constructors that stand for the
monad of the computations or for the identity, the declaration whose object at a type stands for
the computations of the type, where one does, and the type that the object of a type lambda maps,
where the reading reads one. -/
structure TypeReading where
  /-- The semantic type of every type parameter that stands for another type than itself. -/
  parameters : List (String × SemanticType) := []
  /-- The type parameters of type constructors that stand for the monad of the computations. -/
  monads : List String := []
  /-- The type parameters of type constructors that stand for the identity. -/
  identities : List String := []
  /-- The declaration whose object at a type stands for the computations of the type. -/
  computation : Option Reference := none
  /-- The type that the object of a type lambda maps, where the reading reads an object. -/
  target : Option SemanticType := none

mutual

/-- Gives the semantic type that a type of the core reads as, or none where it has none: a type
parameter as the type that the reading gives it or else as itself, the object of a type lambda as
the type that the reading maps, a product of two fields as the
product of their types, named where a declaration presents it, a computation and the object of the
monad at a type as the computations of the type, the object of the identity as its argument, a
function without type parameters as a function of one parameter or a positional function of several
parameters, and a morphism as the morphism of its domain to its codomain. -/
def TypeTerm.semantic? (reading : TypeReading) : TypeTerm → Option SemanticType
  | .rational => some .rational
  | .string => some .string
  | .boolean => some .boolean
  | .unit => some .unit
  | .character => some .character
  | .natural => some .natural
  | .numeric .integer => some .integer
  | .numeric .uint8 => some .uint8
  | .numeric .uint32 => some .uint32
  | .numeric .float => some .float
  | .numeric .byteArray => some .byteArray
  | .numeric .floatArray => some .floatArray
  | .parameter name => some ((reading.parameters.lookup name).getD (.parameter name))
  | .target => reading.target
  | .named reference [] _ => some (.named reference)
  | .option element => return .option (← element.semantic? reading)
  | .array element => return .array (← element.semantic? reading)
  | .stream element => return .stream (← element.semantic? reading)
  | .sequence element => return .sequence (← element.semantic? reading)
  | .resumption element result =>
    return .resumption (← element.semantic? reading) (← result.semantic? reading)
  | .product presentation [.mk firstName first, .mk secondName second] =>
    return .product (presentation.map fun _ ↦ (firstName, secondName))
      (← first.semantic? reading) (← second.semantic? reading)
  | .sum left right => return .sum (← left.semantic? reading) (← right.semantic? reading)
  | .computation success _ _ => return .monadic (← success.semantic? reading)
  | .computationStream element _ _ => return .monadicStream (← element.semantic? reading)
  | .computationResumption element result _ _ =>
    return .monadicResumption (← element.semantic? reading) (← result.semantic? reading)
  | .apply (.parameter name) argument => do
    let element ← argument.semantic? reading
    if reading.monads.contains name then some (.monadic element)
    else if reading.identities.contains name then some element
    else none
  | .apply (.identity _) argument => argument.semantic? reading
  | .apply .option argument => return .option (← argument.semantic? reading)
  | .apply (.named reference _ _) argument => do
    let element ← argument.semantic? reading
    if reading.computation = some reference then some (.monadic element) else none
  | .function [] parameters result =>
    return SemanticType.ofParameters (← TypeTerm.semanticParameters? reading parameters)
      (← result.semantic? reading)
  | .morphism (.mk _ domain) codomain =>
    return .morphism (← domain.semantic? reading) (← codomain.semantic? reading)
  | _ => none

/-- Gives the semantic types of the parameters of a function, in order, or none where one has
none. -/
def TypeTerm.semanticParameters? (reading : TypeReading) :
    List NamedType → Option (List SemanticType)
  | [] => some []
  | .mk _ type :: rest =>
    return (← type.semantic? reading) :: (← TypeTerm.semanticParameters? reading rest)

end

/-- Gives the reading of the types of the fields of a bundled structure at the arguments that a
reading reads: every type parameter of the structure bound to the semantic type of its argument,
or to the monad of the computations or to the identity where its argument stands for one, and a
type parameter without an argument to the identity where the identity is its default, or none
where an argument stands for no type of the reading. -/
def TypeReading.bind (reading : TypeReading) :
    List (TypeParameter Argument) → List Argument → Option TypeReading
  | [], _ => some { computation := reading.computation }
  | parameter :: parameters, arguments => do
    let inner ← reading.bind parameters arguments.tail
    match arguments.head?, parameter.default with
    | some (.type type), _ =>
      return { inner with parameters := (parameter.name, ← type.semantic? reading) ::
        inner.parameters }
    | some (.constructor (.parameter name)), _ =>
      if reading.monads.contains name then
        return { inner with monads := parameter.name :: inner.monads }
      else if reading.identities.contains name then
        return { inner with identities := parameter.name :: inner.identities }
      else none
    | some (.constructor (.identity _)), _ | none, some (.constructor (.identity _)) =>
      return { inner with identities := parameter.name :: inner.identities }
    | some (.constructor (.named reference _ _)), _ =>
      if reading.computation = some reference then
        return { inner with monads := parameter.name :: inner.monads }
      else none
    | _, _ => none

/-- Gives the semantic type of a type of the core as the type of a parameter or of the result of a
function: a bundled structure among the declarations of a list as the record of its fields at the
types of its arguments, and every other type as the reading reads it. -/
def TypeTerm.semanticBundle? (reading : TypeReading)
    (bundles : List (Reference × List (TypeParameter Argument) × List (Field TypeTerm))) :
    TypeTerm → Option SemanticType
  | .named reference arguments variances =>
    match bundles.find? fun bundle ↦ decide (bundle.1 = reference) with
    | some (_, typeParameters, fields) => do
      let inner ← reading.bind typeParameters arguments
      fields.foldrM (init := .recordNil) fun field rest ↦ do
        return .recordCons field.name (← field.type.semantic? inner) rest
    | none => TypeTerm.semantic? reading (.named reference arguments variances)
  | type => type.semantic? reading

/-- Gives the semantic type of the signature of a function, every bundled structure among the
declarations of a list that it takes or gives as the record of its fields, or none where a type has
none. -/
def TypeTerm.semanticSignature? (reading : TypeReading)
    (bundles : List (Reference × List (TypeParameter Argument) × List (Field TypeTerm))) :
    TypeTerm → Option SemanticType
  | .function [] parameters result => do
    let types ← parameters.mapM fun | .mk _ type => type.semanticBundle? reading bundles
    return SemanticType.ofParameters types (← result.semanticBundle? reading bundles)
  | type => type.semanticBundle? reading bundles

end Translator.Core

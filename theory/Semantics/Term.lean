/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Declaration
public import Mathlib.CategoryTheory.Types.Basic
public import Semantics.Primitive

/-!
# Term

The module defines the meaning of the terms of the core: the semantic types, a type of Lean for
each, the reading of a type of the core as a semantic type, the contexts of the variables of a term,
the interpretation of the type parameters, of the monad, and of the declarations of the theory that
a term names, and the value of Lean that a term means in a context at a semantic type, built from
the meaning of every primitive, and the value that the body of a function of the theory means at
the type of the function.

## Implementation Notes

The meaning is a function of Lean into the values of Lean that the semantic types stand for, rather
than a translation of a term into an expression of Lean or a function into one type of every value,
so a theorem may speak of the meaning of every term, and the meaning of a term is the value itself,
which the definition that a reading reads it from equals by definition.

A term of the core carries no type, as no function names the type of its parameter and no
primitive its type parameters, so a term means a value at a type alone. The meaning checks a term
against a semantic type that it is given, a function against a function type and a primitive
against the type of its result, and infers the type of a term only where a type parameter of a
primitive lies in no type it is given, such as the element of a list whose length a term takes or
the state of an accumulating map, and where a variable or a declaration of the theory is applied.
The meaning is none where a term has no value at the type, and otherwise a value that Lean computes
from the term by definition, so the meaning of a term that a reading gives closes against the
definition it was read from by {tactic}`rfl`.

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

A bundled structure, such as a kind of system, holds a type, its carrier, which lies in a universe
above the semantic types, so it means the record of its other fields alone, at a type parameter of
the function for its carrier, as the signature of a function names the carrier of every bundled
structure that it takes by a type parameter. A structure built at a record means the values of its
fields, where the interpretation takes its declaration as a bundled structure.

A morphism of the category of types stands for the morphism of Lean, which Lean applies by its
function, {name}`CategoryTheory.ConcreteCategory.hom`, and makes of a function by
{name}`TypeCat.ofHom`, as the theory states the structure of a coalgebra as a morphism. A variable
of a morphism stands for its function where a function is expected, as Lean takes a morphism as its
function there, such as the morphism that the map of a sum or of a computation maps by.

Two references are one where their names are one component by component, as the module decides,
since Lean holds the equality of its names opaque to its kernel, which would stop the meaning of a
term that compares two references short of a value.

A declaration of the theory means what an interpretation gives it: a structure a type of Lean with
its fields, the structure of the values of its fields, and the values of the fields of a structure,
and a function or a value its value with its semantic type. A structure that the interpretation
leaves out stands for the empty type, as the meaning of a type is total.

The integer of a rational literal, the term {name}`Translator.Core.Term.natural`, means a value as
the argument of the literal alone, the one place where the reading builds it, and nothing
elsewhere, as Effect writes it as an integer of arbitrary size that only {lit}`Rational.fromBigInt`
takes, while a natural number of the type of the natural numbers is the term
{name}`Translator.Core.Term.number`, which a number of JavaScript represents.

A primitive means the value of Lean that its meaning gives at the types of the term, and a
proposition that stands for a boolean, whether a natural number is at most another, means the
boolean that decides it, as the reading decides again every proposition that stands for a boolean.
An operation of a monad and a stream in a monad mean their values at the monad that the
interpretation gives, with its instance. A list holds a value by the equality of Lean of a rational
number, a string, a boolean, a character, or a natural number alone, as Lean synthesizes another
equality for every other type.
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

/-- The decision of the module whether two references are one, which the kernel of Lean reduces. -/
local instance (priority := high) decidableEqReference : DecidableEq Reference := Reference.decEq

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

/-- A context, the semantic type of every variable by its name, the variable bound last first. -/
abbrev Context := List (String × SemanticType)

/-- Gives the type of the values of the variables of a context, the product of their types in the
order of the context. -/
def Context.Denotation (types : Types) : Context → Type
  | [] => Unit
  | (_, type) :: context => type.Denotation types × Context.Denotation types context

/-- Gives the semantic type of the variable that a context binds last by a name, and its value at
the values of the variables of the context, or none where the context binds no variable by the
name. -/
def Context.lookup? (types : Types) : (context : Context) → String →
    Option ((type : SemanticType) × (context.Denotation types → type.Denotation types))
  | [], _ => none
  | (bound, type) :: context, name =>
    if bound = name then some ⟨type, fun values ↦ values.1⟩
    else (Context.lookup? types context name).map fun found ↦
      ⟨found.1, fun values ↦ found.2 values.2⟩

/-- The interpretation of a structure of the theory by its fields. -/
structure StructureInterpretation (types : Types) (reference : Reference) where
  /-- The fields by their names and semantic types, in the order of their declaration. -/
  fields : Context
  /-- The structure of the values of its fields. -/
  make : fields.Denotation types → types.named reference
  /-- The values of the fields of a structure. -/
  project : types.named reference → fields.Denotation types

/-- An interpretation of the type parameters, the monad, and the declarations of the theory that a
term names. -/
structure Interpretation where
  /-- The types of Lean that the names of the semantic types stand for. -/
  types : Types
  /-- The instance of the class of monads on the monad of the computations. -/
  monadInstance : Monad types.monad
  /-- The interpretation of every structure that the interpretation interprets. -/
  structures : List ((reference : Reference) × StructureInterpretation types reference)
  /-- The bundled structures by the names of their fields, which a term builds at the record of
  their fields. -/
  bundles : List (Reference × List String)
  /-- The semantic type and the value of every function and value that the interpretation
  interprets. -/
  globals : List (Reference × (type : SemanticType) × type.Denotation types)

/-- Gives the interpretation of a structure that an interpretation interprets, or none. -/
def Interpretation.structure? (interpretation : Interpretation) (reference : Reference) :
    Option (StructureInterpretation interpretation.types reference) :=
  interpretation.structures.findSome? fun found ↦
    if h : found.1 = reference then some (h ▸ found.2) else none

/-- Gives the context that a pattern binds a value of a semantic type in after a context, and the
values of its variables at the value and the values of the context, or none where the pattern does
not take the type apart: a name binds the whole value, the one value of the type of one value binds
none, and a pair binds its first component and then its second, where the product names its fields
as the pair does. -/
def Pattern.extend? (types : Types) : Pattern → (type : SemanticType) →
    (context : Context) → Option ((extended : Context) ×
      (type.Denotation types × context.Denotation types → extended.Denotation types))
  | .name bound, type, context => some ⟨(bound, type) :: context, fun values ↦ values⟩
  | .unit, .unit, context => some ⟨context, fun values ↦ values.2⟩
  | .pair fields first second, .product typeFields firstType secondType, context => do
    unless fields = typeFields do none
    let ⟨inner, bindFirst⟩ ← Pattern.extend? types first firstType context
    let ⟨outer, bindSecond⟩ ← Pattern.extend? types second secondType inner
    return ⟨outer, fun values ↦ bindSecond (values.1.2, bindFirst (values.1.1, values.2))⟩
  | _, _, _ => none

/-- Extends a context by the binders of a function and builds its parameter types and codomain, or
none where a binder names no type or fails to extend the context. -/
def extendBindersType? (types : Types) (codomain : Context → Option SemanticType)
    (context : Context) : List Binder → Option (SemanticTypes × SemanticType)
  | [] => (.nil, ·) <$> codomain context
  | binder :: rest => do
    let domain ← (← binder.type).semantic? {}
    let ⟨extended, _⟩ ← binder.pattern.extend? types domain context
    let (restDomains, result) ← extendBindersType? types codomain extended rest
    return (.cons domain restDomains, result)

/-- Extends a context by the binders of a function and builds its denotation from the denotation of
its body in the extended context at the codomain, or none where a binder disagrees with its domain
or fails to extend the context. -/
def denoteBinders (types : Types)
    (body : (extended : Context) → (codomain : SemanticType) →
      Option (extended.Denotation types → codomain.Denotation types))
    (context : Context) : List Binder → (domains : SemanticTypes) → (codomain : SemanticType) →
    Option (context.Denotation types → domains.Denotation types (codomain.Denotation types))
  | [], .nil, codomain => body context codomain
  | binder :: rest, .cons domain restDomains, codomain => do
    unless binder.type.all (·.semantic? {} == some domain) do none
    let ⟨extended, binding⟩ ← binder.pattern.extend? types domain context
    let restValue ← denoteBinders types body extended rest restDomains codomain
    return fun values argument ↦ restValue (binding (argument, values))
  | _, _, _ => none

variable (interpretation : Interpretation)

/-- Gives the semantic type of a term in a context where the term determines it, or none: the type
of a variable, a literal, a pair, a field, a structure, the result of a call of a function or of an
application of a morphism, of a binding, of a function whose binders name their types and of the
morphism it gives, of a declaration of the theory on its arguments, and of a primitive whose type
parameters its arguments determine. -/
def Term.type? (context : Context) : Term → Option SemanticType
  | .bound name => (context.lookup? interpretation.types name).map (·.1)
  | .number _ => some .natural
  | .character _ => some .character
  | .text _ => some .string
  | .unit => some .unit
  | .element tuple 0 => do
    let .product none first _ ← Term.type? context tuple | none
    return first
  | .element tuple 1 => do
    let .product none _ second ← Term.type? context tuple | none
    return second
  | .field value name => do
    match ← Term.type? context value with
    | .named reference =>
      return (← (← interpretation.structure? reference).fields.lookup? interpretation.types name).1
    | whole => return (← whole.field? interpretation.types name).1
  | .pair fields first second => do
    return .product fields (← Term.type? context first) (← Term.type? context second)
  | .applyMorphism function _ => do
    match ← Term.type? context function with
    | .morphism _ codomain => some codomain
    | _ => none
  | .call function arguments => do (← Term.type? context function).called? arguments.length
  | .lambda binders body _ => do
    let (domains, codomain) ← extendBindersType? interpretation.types
      (fun extended ↦ Term.type? extended body) context binders
    return .function domains codomain
  | .morphism function => do
    let .function (.cons domain .nil) codomain ← Term.type? context function | none
    return .morphism domain codomain
  | .bind name value body => do
    Term.type? ((name, ← Term.type? context value) :: context) body
  | .construct reference none _ => some (.named reference)
  | .global reference arguments => do
    (← interpretation.globals.lookup reference).1.called? arguments.length
  | .primitive .rationalLiteral _ | .primitive .rationalNegate _ | .primitive .rationalAdd _
  | .primitive .rationalSubtract _ | .primitive .rationalMultiply _
  | .primitive .rationalQuotient _ | .primitive .rationalMinimum _
  | .primitive .rationalMaximum _ => some .rational
  | .primitive .rationalDivide _ => some (.option .rational)
  | .primitive .booleanTrue _ | .primitive .booleanFalse _ | .primitive .booleanAnd _
  | .primitive .booleanNot _ | .primitive .naturalLessEqual _ | .primitive .characterEquals _
  | .primitive .characterNotEquals _ | .primitive .arrayEvery _ | .primitive .arrayContains _
  | .primitive .optionAny _ | .primitive .rationalLessThan _ | .primitive .rationalLessEqual _
  | .primitive .rationalEquals _ | .primitive .booleanOr _ | .primitive .booleanImplies _
  | .primitive .booleanExclusiveOr _ | .primitive .booleanEquivalent _
  | .primitive .booleanDifference _ | .primitive .naturalEquals _
  | .primitive .naturalNotEquals _ | .primitive .naturalLessThan _ => some .boolean
  | .primitive .naturalAdd _ | .primitive .naturalSub _ | .primitive .naturalMul _
  | .primitive .naturalMin _ | .primitive .naturalMax _ | .primitive .naturalDiv _
  | .primitive .naturalMod _ => some .natural
  | .primitive .booleanCond [_, whenTrue, _] => Term.type? context whenTrue
  | .primitive .stringCharacters _ => some (.array .character)
  | .primitive .stringOfCharacters _ | .primitive .stringPush _ => some .string
  | .primitive .characterToUpper _ => some .character
  | .primitive .arrayLength _ => some .natural
  | .primitive .optionSome [value] => return .option (← Term.type? context value)
  | .primitive .optionGetD [option, _] => do
    let .option item ← Term.type? context option | none
    return item
  | .primitive .optionMap [function, _] => do
    let .function (.cons _ .nil) codomain ← Term.type? context function | none
    return .option codomain
  | .primitive .optionMap₂ [function, _, _] => do
    let .function (.cons _ (.cons _ .nil)) codomain ← Term.type? context function | none
    return .option codomain
  | .primitive .sumGetRight [sum] => do
    let .sum _ right ← Term.type? context sum | none
    return .option right
  | .primitive .sumMap [function, sum] => do
    let .function (.cons _ .nil) codomain ← Term.type? context function | none
    let .sum left _ ← Term.type? context sum | none
    return .sum left codomain
  | .primitive .arrayHead [list] | .primitive .arrayLast [list] => do
    let .array item ← Term.type? context list | none
    return .option item
  | .primitive .arrayTakeWhile [_, list] => Term.type? context list
  | .primitive .arrayFoldl [_, initial, _] => Term.type? context initial
  | .primitive .arrayMap [function, _] => do
    let .function (.cons _ .nil) codomain ← Term.type? context function | none
    return .array codomain
  | .primitive .streamScan [_, state, _] => return .stream (← Term.type? context state)
  | .primitive .monadicStreamScan [_, state, _] =>
    return .monadicStream (← Term.type? context state)
  | .primitive .sequenceMap [function, _] => do
    let .function (.cons _ .nil) codomain ← Term.type? context function | none
    return .sequence codomain
  | .primitive .streamCons [head, _] | .primitive .streamConst [head] =>
    return .stream (← Term.type? context head)
  | .primitive .streamTail [stream] => Term.type? context stream
  | .primitive .sequenceCons [head, _] => return .sequence (← Term.type? context head)
  | .primitive .resumptionOutputs [resumption] => do
    let .resumption output _ ← Term.type? context resumption | none
    return .sequence output
  | .primitive .monadicResumptionOutputs [resumption] => do
    let .monadicResumption output _ ← Term.type? context resumption | none
    return .monadicStream output
  | _ => none

/-- Infers the auxiliary semantic types that a primitive application takes from its arguments, or
none where an argument lacks the expected head type. -/
def Primitive.inferTypes? (context : Context) (op : Primitive) (arguments : List Term) :
    Option (List SemanticType) :=
  let ty := Term.type? interpretation context
  match op, arguments with
  | .optionMap, [_, x] | .optionAny, [_, x] =>
    match ty x with | some (.option a) => some [a] | _ => none
  | .optionMap₂, [_, x, y] =>
    match ty x, ty y with | some (.option a), some (.option b) => some [a, b] | _, _ => none
  | .sumGetRight, [x] => match ty x with | some (.sum a _) => some [a] | _ => none
  | .sumMap, [_, x] => match ty x with | some (.sum _ a) => some [a] | _ => none
  | .arrayLength, [x] | .arrayEvery, [x, _] | .arrayContains, [x, _] | .arrayMap, [_, x]
  | .arrayFoldl, [_, _, x] =>
    match ty x with | some (.array a) => some [a] | _ => none
  | .streamMap, [_, x] | .streamScan, [_, _, x] | .monadicStreamScan, [_, _, x] =>
    match ty x with | some (.stream a) => some [a] | _ => none
  | .sequenceMap, [_, x] => match ty x with | some (.sequence a) => some [a] | _ => none
  | .resumptionOutputs, [x] => match ty x with | some (.resumption _ b) => some [b] | _ => none
  | .monadicResumptionOutputs, [x] =>
    match ty x with | some (.monadicResumption _ b) => some [b] | _ => none
  | .streamMapAccum, [_, s, x] | .monadicStreamMapAccum, [_, s, x] =>
    match ty s, ty x with | some a, some (.stream b) => some [a, b] | _, _ => none
  | .streamUnfold, [_, s] | .sequenceUnfold, [_, s] | .resumptionUnfold, [_, s]
  | .monadicStreamUnfold, [_, s] | .monadicStreamUnfoldOption, [_, s]
  | .monadicResumptionUnfold, [_, s] => (ty s).map ([·])
  | .monadMap, [_, x] | .monadBind, [x, _] =>
    match ty x with | some (.monadic a) => some [a] | _ => none
  | .monadMap₂, [_, x, y] =>
    match ty x, ty y with | some (.monadic a), some (.monadic b) => some [a, b] | _, _ => none
  | .monadicStreamMap, [_, x] =>
    match ty x with | some (.monadicStream a) => some [a] | _ => none
  | _, _ => some []

/-- Gives the parameter types and denotation of a covered primitive other than a rational literal,
given its inferred auxiliary types and its result type. -/
def Primitive.signature? : Primitive → List SemanticType → (result : SemanticType) →
    Option ((domains : SemanticTypes) ×
      domains.Denotation interpretation.types (result.Denotation interpretation.types))
  | .rationalNegate, [], .rational =>
    some ⟨.ofList [.rational], (Primitive.denote.{0} .rationalNegate).down⟩
  | .rationalAdd, [], .rational =>
    some ⟨.ofList [.rational, .rational], (Primitive.denote.{0} .rationalAdd).down⟩
  | .rationalSubtract, [], .rational =>
    some ⟨.ofList [.rational, .rational], (Primitive.denote.{0} .rationalSubtract).down⟩
  | .rationalMultiply, [], .rational =>
    some ⟨.ofList [.rational, .rational], (Primitive.denote.{0} .rationalMultiply).down⟩
  | .rationalDivide, [], .option .rational =>
    some ⟨.ofList [.rational, .rational], (Primitive.denote.{0} .rationalDivide).down⟩
  | .rationalQuotient, [], .rational =>
    some ⟨.ofList [.rational, .rational], (Primitive.denote.{0} .rationalQuotient).down⟩
  | .rationalMinimum, [], .rational =>
    some ⟨.ofList [.rational, .rational], (Primitive.denote.{0} .rationalMinimum).down⟩
  | .rationalMaximum, [], .rational =>
    some ⟨.ofList [.rational, .rational], (Primitive.denote.{0} .rationalMaximum).down⟩
  | .optionSome, [], .option item =>
    some ⟨.ofList [item], Primitive.denote.{0} .optionSome _⟩
  | .optionNone, [], .option item =>
    some ⟨.nil, Primitive.denote.{0} .optionNone (item.Denotation interpretation.types)⟩
  | .optionMap, [domain], .option codomain =>
    some ⟨.ofList [.unary domain codomain, .option domain], Primitive.denote.{0} .optionMap _ _⟩
  | .optionMap₂, [a, b], .option codomain =>
    some ⟨.ofList [.binary a b codomain, .option a, .option b],
      Primitive.denote.{0} .optionMap₂ _ _ _⟩
  | .optionGetD, [], type =>
    some ⟨.ofList [.option type, type], Primitive.denote.{0} .optionGetD _⟩
  | .optionAny, [item], .boolean =>
    some ⟨.ofList [.unary item .boolean, .option item], Primitive.denote.{0} .optionAny _⟩
  | .sumLeft, [], .sum left right =>
    some ⟨.ofList [left], Primitive.denote.{0} .sumLeft _ (right.Denotation interpretation.types)⟩
  | .sumRight, [], .sum left right =>
    some ⟨.ofList [right], Primitive.denote.{0} .sumRight (left.Denotation interpretation.types) _⟩
  | .sumGetRight, [left], .option right =>
    some ⟨.ofList [.sum left right], Primitive.denote.{0} .sumGetRight _ _⟩
  | .sumMap, [domain], .sum left codomain =>
    some ⟨.ofList [.unary domain codomain, .sum left domain], Primitive.denote.{0} .sumMap _ _ _⟩
  | .booleanTrue, [], .boolean => some ⟨.nil, (Primitive.denote.{0} .booleanTrue).down⟩
  | .booleanFalse, [], .boolean => some ⟨.nil, (Primitive.denote.{0} .booleanFalse).down⟩
  | .booleanAnd, [], .boolean =>
    some ⟨.ofList [.boolean, .boolean], (Primitive.denote.{0} .booleanAnd).down⟩
  | .booleanNot, [], .boolean =>
    some ⟨.ofList [.boolean], (Primitive.denote.{0} .booleanNot).down⟩
  | .booleanOr, [], .boolean =>
    some ⟨.ofList [.boolean, .boolean], (Primitive.denote.{0} .booleanOr).down⟩
  | .booleanImplies, [], .boolean =>
    some ⟨.ofList [.boolean, .boolean], (Primitive.denote.{0} .booleanImplies).down⟩
  | .booleanExclusiveOr, [], .boolean =>
    some ⟨.ofList [.boolean, .boolean], (Primitive.denote.{0} .booleanExclusiveOr).down⟩
  | .booleanEquivalent, [], .boolean =>
    some ⟨.ofList [.boolean, .boolean], (Primitive.denote.{0} .booleanEquivalent).down⟩
  | .booleanDifference, [], .boolean =>
    some ⟨.ofList [.boolean, .boolean], (Primitive.denote.{0} .booleanDifference).down⟩
  | .rationalLessThan, [], .boolean =>
    some ⟨.ofList [.rational, .rational], fun a b ↦
      @decide ((Primitive.denote.{0} .rationalLessThan).down a b) (Rat.instDecidableLt a b)⟩
  | .rationalLessEqual, [], .boolean =>
    some ⟨.ofList [.rational, .rational], fun a b ↦
      @decide ((Primitive.denote.{0} .rationalLessEqual).down a b) (Rat.instDecidableLe a b)⟩
  | .rationalEquals, [], .boolean =>
    some ⟨.ofList [.rational, .rational], fun a b ↦
      @decide ((Primitive.denote.{0} .rationalEquals).down a b) (instDecidableEqRat a b)⟩
  | .booleanCond, [], type =>
    some ⟨.ofList [.boolean, type, type], Primitive.denote.{0} .booleanCond _⟩
  | .naturalLessEqual, [], .boolean =>
    some ⟨.ofList [.natural, .natural], fun a b ↦
      @decide ((Primitive.denote.{0} .naturalLessEqual).down a b) (Nat.decLe a b)⟩
  | .naturalEquals, [], .boolean =>
    some ⟨.ofList [.natural, .natural], fun a b ↦
      @decide ((Primitive.denote.{0} .naturalEquals).down a b) (instDecidableEqNat a b)⟩
  | .naturalNotEquals, [], .boolean =>
    some ⟨.ofList [.natural, .natural], fun a b ↦
      @decide ((Primitive.denote.{0} .naturalNotEquals).down a b)
        (instDecidableNot (dp := instDecidableEqNat a b))⟩
  | .naturalLessThan, [], .boolean =>
    some ⟨.ofList [.natural, .natural], fun a b ↦
      @decide ((Primitive.denote.{0} .naturalLessThan).down a b) (Nat.decLt a b)⟩
  | .naturalAdd, [], .natural =>
    some ⟨.ofList [.natural, .natural], (Primitive.denote.{0} .naturalAdd).down⟩
  | .naturalSub, [], .natural =>
    some ⟨.ofList [.natural, .natural], (Primitive.denote.{0} .naturalSub).down⟩
  | .naturalMul, [], .natural =>
    some ⟨.ofList [.natural, .natural], (Primitive.denote.{0} .naturalMul).down⟩
  | .naturalMin, [], .natural =>
    some ⟨.ofList [.natural, .natural], (Primitive.denote.{0} .naturalMin).down⟩
  | .naturalMax, [], .natural =>
    some ⟨.ofList [.natural, .natural], (Primitive.denote.{0} .naturalMax).down⟩
  | .naturalDiv, [], .natural =>
    some ⟨.ofList [.natural, .natural], (Primitive.denote.{0} .naturalDiv).down⟩
  | .naturalMod, [], .natural =>
    some ⟨.ofList [.natural, .natural], (Primitive.denote.{0} .naturalMod).down⟩
  | .stringCharacters, [], .array .character =>
    some ⟨.ofList [.string], (Primitive.denote.{0} .stringCharacters).down⟩
  | .stringOfCharacters, [], .string =>
    some ⟨.ofList [.array .character], (Primitive.denote.{0} .stringOfCharacters).down⟩
  | .characterToUpper, [], .character =>
    some ⟨.ofList [.character], (Primitive.denote.{0} .characterToUpper).down⟩
  | .characterEquals, [], .boolean =>
    some ⟨.ofList [.character, .character], (Primitive.denote.{0} .characterEquals).down⟩
  | .characterNotEquals, [], .boolean =>
    some ⟨.ofList [.character, .character], (Primitive.denote.{0} .characterNotEquals).down⟩
  | .arrayLength, [item], .natural =>
    some ⟨.ofList [.array item], Primitive.denote.{0} .arrayLength _⟩
  | .arrayEvery, [item], .boolean =>
    some ⟨.ofList [.array item, .unary item .boolean], Primitive.denote.{0} .arrayEvery _⟩
  | .arrayContains, [item], .boolean => do
    let equality ← item.equality? interpretation.types
    return ⟨.ofList [.array item, item],
      letI := equality; Primitive.denote.{0} .arrayContains (item.Denotation interpretation.types)⟩
  | .arrayHead, [], .option item =>
    some ⟨.ofList [.array item], Primitive.denote.{0} .arrayHead _⟩
  | .arrayLast, [], .option item =>
    some ⟨.ofList [.array item], Primitive.denote.{0} .arrayLast _⟩
  | .arrayTakeWhile, [], .array item =>
    some ⟨.ofList [.unary item .boolean, .array item], Primitive.denote.{0} .arrayTakeWhile _⟩
  | .arrayMap, [domain], .array codomain =>
    some ⟨.ofList [.unary domain codomain, .array domain], Primitive.denote.{0} .arrayMap _ _⟩
  | .arrayFoldl, [item], accumulator =>
    some ⟨.ofList [.binary accumulator item accumulator, accumulator, .array item],
      Primitive.denote.{0} .arrayFoldl _ _⟩
  | .stringPush, [], .string =>
    some ⟨.ofList [.string, .character], (Primitive.denote.{0} .stringPush).down⟩
  | .streamMap, [domain], .stream codomain =>
    some ⟨.ofList [.unary domain codomain, .stream domain], Primitive.denote.{0} .streamMap _ _⟩
  | .sequenceMap, [domain], .sequence codomain =>
    some ⟨.ofList [.unary domain codomain, .sequence domain],
      Primitive.denote.{0} .sequenceMap _ _⟩
  | .streamCons, [], .stream item =>
    some ⟨.ofList [item, .stream item], Primitive.denote.{0} .streamCons _⟩
  | .streamTail, [], .stream item =>
    some ⟨.ofList [.stream item], Primitive.denote.{0} .streamTail _⟩
  | .streamConst, [], .stream item =>
    some ⟨.ofList [item], Primitive.denote.{0} .streamConst _⟩
  | .sequenceNil, [], .sequence item =>
    some ⟨.nil, Primitive.denote.{0} .sequenceNil (item.Denotation interpretation.types)⟩
  | .sequenceCons, [], .sequence item =>
    some ⟨.ofList [item, .sequence item], Primitive.denote.{0} .sequenceCons _⟩
  | .resumptionOutputs, [res], .sequence output =>
    some ⟨.ofList [.resumption output res], Primitive.denote.{0} .resumptionOutputs _ _⟩
  | .monadicResumptionOutputs, [res], .monadicStream output =>
    some ⟨.ofList [.monadicResumption output res],
      letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicResumptionOutputs interpretation.types.monad _ _⟩
  | .streamMapAccum, [stateType, input], .stream output =>
    some ⟨.ofList [.binary stateType input (.product none output stateType), stateType,
      .stream input], Primitive.denote.{0} .streamMapAccum _ _ _⟩
  | .streamScan, [input], .stream stateType =>
    some ⟨.ofList [.binary stateType input stateType, stateType, .stream input],
      Primitive.denote.{0} .streamScan _ _⟩
  | .streamUnfold, [stateType], .stream output =>
    some ⟨.ofList [.unary stateType (.product none output stateType), stateType],
      Primitive.denote.{0} .streamUnfold _ _⟩
  | .sequenceUnfold, [stateType], .sequence output =>
    some ⟨.ofList [.unary stateType (.option (.product none output stateType)), stateType],
      Primitive.denote.{0} .sequenceUnfold _ _⟩
  | .resumptionUnfold, [stateType], .resumption output result =>
    some ⟨.ofList [.unary stateType (.sum result (.product none output stateType)), stateType],
      Primitive.denote.{0} .resumptionUnfold _ _ _⟩
  | .monadPure, [], .monadic item =>
    some ⟨.ofList [item],
      letI := interpretation.monadInstance
      Primitive.denote.{0} .monadPure interpretation.types.monad _⟩
  | .monadMap, [domain], .monadic codomain =>
    some ⟨.ofList [.unary domain codomain, .monadic domain],
      letI := interpretation.monadInstance
      Primitive.denote.{0} .monadMap interpretation.types.monad _ _⟩
  | .monadBind, [domain], .monadic codomain =>
    some ⟨.ofList [.monadic domain, .unary domain (.monadic codomain)],
      letI := interpretation.monadInstance
      Primitive.denote.{0} .monadBind interpretation.types.monad _ _⟩
  | .monadMap₂, [a, b], .monadic codomain =>
    some ⟨.ofList [.binary a b codomain, .monadic a, .monadic b],
      letI := interpretation.monadInstance
      Primitive.denote.{0} .monadMap₂ interpretation.types.monad _ _ _⟩
  | .monadicStreamUnfold, [stateType], .monadicStream output =>
    some ⟨.ofList [.unary stateType (.monadic (.product none output stateType)), stateType],
      letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicStreamUnfold interpretation.types.monad _ _⟩
  | .monadicStreamUnfoldOption, [stateType], .monadicStream output =>
    some ⟨.ofList [.unary stateType (.monadic (.option (.product none output stateType))),
      stateType], letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicStreamUnfoldOption interpretation.types.monad _ _⟩
  | .monadicStreamMapAccum, [stateType, input], .monadicStream output =>
    some ⟨.ofList [.binary stateType input (.monadic (.product none output stateType)), stateType,
      .stream input], letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicStreamMapAccum interpretation.types.monad _ _ _⟩
  | .monadicStreamScan, [input], .monadicStream stateType =>
    some ⟨.ofList [.binary stateType input (.monadic stateType), stateType, .stream input],
      letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicStreamScan interpretation.types.monad _ _⟩
  | .monadicStreamMap, [domain], .monadicStream codomain =>
    some ⟨.ofList [.unary domain codomain, .monadicStream domain],
      letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicStreamMap interpretation.types.monad _ _⟩
  | .monadicResumptionUnfold, [stateType], .monadicResumption output result =>
    some ⟨.ofList [.unary stateType (.monadic (.sum result (.product none output stateType))),
      stateType], letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicResumptionUnfold interpretation.types.monad _ _ _⟩
  | _, _, _ => none

mutual

/-- Gives the value that a term means at a semantic type, at the values of the variables of a
context, or none where the term has no value at the type: a variable its value, a literal itself,
an element of a pair and a field their projections, a pair, an application of a function or of a
morphism, a function of its argument by the pattern of its binder and the morphism it gives, a
binding the body at the value, a structure of the theory the structure of the values of its fields,
and a bundled structure of the names of its fields the record of them, a declaration of the theory
its value applied to its arguments, and a primitive its meaning at the types of the term applied to
its arguments. -/
def Term.denote (context : Context) : Term → (type : SemanticType) →
    Option (context.Denotation interpretation.types → type.Denotation interpretation.types)
  | .bound name, type => do
    let ⟨found, value⟩ ← context.lookup? interpretation.types name
    if h : found = type then some (h ▸ value)
    -- A morphism stands for its function where a function is expected.
    else match found, value with
      | .morphism domain codomain, value =>
        if h : SemanticType.unary domain codomain = type then
          some (h ▸ fun values argument ↦ ConcreteCategory.hom (value values) argument)
        else none
      | _, _ => none
  | .number value, .natural => some fun _ ↦ value
  | .character value, .character => some fun _ ↦ value
  | .text value, .string => some fun _ ↦ value
  | .unit, .unit => some fun _ ↦ ()
  | .array elements, .array item => Term.denoteElements context elements item
  | .element tuple 0, type => do
    let .product none _ second ← Term.type? interpretation context tuple | none
    let value ← Term.denote context tuple (.product none type second)
    return fun values ↦ (value values).1
  | .element tuple 1, type => do
    let .product none first _ ← Term.type? interpretation context tuple | none
    let value ← Term.denote context tuple (.product none first type)
    return fun values ↦ (value values).2
  | .field value name, type => do
    match ← Term.type? interpretation context value with
    | .named reference =>
      let interpreted ← interpretation.structure? reference
      let ⟨found, project⟩ ← interpreted.fields.lookup? interpretation.types name
      let whole ← Term.denote context value (.named reference)
      if h : found = type then some fun values ↦ h ▸ project (interpreted.project (whole values))
      else none
    | wholeType =>
      let ⟨found, project⟩ ← wholeType.field? interpretation.types name
      let whole ← Term.denote context value wholeType
      if h : found = type then some fun values ↦ h ▸ project (whole values) else none
  | .pair fields first second, .product typeFields firstType secondType => do
    unless fields = typeFields do none
    let firstValue ← Term.denote context first firstType
    let secondValue ← Term.denote context second secondType
    return fun values ↦ (firstValue values, secondValue values)
  | .applyMorphism arrow argument, type => do
    let .morphism domain _ ← Term.type? interpretation context arrow | none
    let morphismValue ← Term.denote context arrow (.morphism domain type)
    let argumentValue ← Term.denote context argument domain
    return fun values ↦ ConcreteCategory.hom (morphismValue values) (argumentValue values)
  | .call function [], type => do
    let functionType ← Term.type? interpretation context function
    let functionValue ← Term.denote context function functionType
    if h : functionType = type then some (h ▸ functionValue) else none
  | .call function (first :: rest), type => do
    let functionType ← Term.type? interpretation context function
    let functionValue ← Term.denote context function functionType
    match functionType, functionValue with
    | .function domains codomain, functionValue =>
      if h : codomain = type then
        h ▸ Term.denoteApplied context (first :: rest) domains codomain functionValue
      else none
    | .morphism domain codomain, functionValue =>
      match rest with
      | [] => do
        let argumentValue ← Term.denote context first domain
        if h : codomain = type then
          some fun values ↦ h ▸ ConcreteCategory.hom (functionValue values) (argumentValue values)
        else none
      | _ :: _ => none
    | _, _ => none
  | .lambda binders body _, .function domains codomain =>
    denoteBinders interpretation.types
      (fun extended codomain ↦ Term.denote extended body codomain) context binders domains codomain
  | .morphism function, .morphism domain codomain => do
    let functionValue ← Term.denote context function (.unary domain codomain)
    return fun values ↦ TypeCat.ofHom (functionValue values)
  | .bind name value body, type => do
    let valueType ← Term.type? interpretation context value
    let valueValue ← Term.denote context value valueType
    let bodyValue ← Term.denote ((name, valueType) :: context) body type
    return fun values ↦ bodyValue (valueValue values, values)
  | .construct reference none fields, .named expected => do
    unless reference = expected do none
    let interpreted ← interpretation.structure? expected
    let fieldValues ← Term.denoteFields context fields interpreted.fields
    return fun values ↦ interpreted.make (fieldValues values)
  | .construct reference _ fields, .recordCons name type rest => do
    unless interpretation.bundles.any fun bundle ↦
        decide (bundle.1 = reference ∧ bundle.2 = fields.map (·.1)) do none
    Term.denoteRecord context fields (.recordCons name type rest)
  | .global reference arguments, type => do
    let ⟨globalType, value⟩ ← interpretation.globals.lookup reference
    match arguments with
    | [] => if h : globalType = type then some (h ▸ fun _ ↦ value) else none
    | _ :: _ =>
      match globalType, value with
      | .function domains codomain, value =>
        if h : codomain = type then
          h ▸ Term.denoteApplied context arguments domains codomain fun _ ↦ value
        else none
      | _, _ => none
  -- The integer of a rational literal means its value as the argument of the literal alone.
  | .primitive op arguments, type =>
    if op = .rationalLiteral then
      match arguments, type with
      | [.natural value], .rational =>
        some fun _ ↦ (Primitive.denote.{0} .rationalLiteral).down value
      | _, _ => none
    else do
      let inferred ← op.inferTypes? interpretation context arguments
      let ⟨domains, operation⟩ ← op.signature? interpretation inferred type
      Term.denoteApplied context arguments domains type fun _ ↦ operation
  | _, _ => none

/-- Gives the value that a function of parameter types into a codomain means applied to its
arguments at once, or none where the number of arguments differs or an argument means none. -/
def Term.denoteApplied (context : Context) : List Term → (domains : SemanticTypes) →
    (codomain : SemanticType) →
    (context.Denotation interpretation.types →
      domains.Denotation interpretation.types (codomain.Denotation interpretation.types)) →
    Option (context.Denotation interpretation.types → codomain.Denotation interpretation.types)
  | [], .nil, _, f => some f
  | argument :: rest, .cons domain restDomains, codomain, f => do
    let argumentValue ← Term.denote context argument domain
    Term.denoteApplied context rest restDomains codomain fun values ↦
      f values (argumentValue values)
  | _, _, _, _ => none

/-- Gives the list of the values that the elements of a list mean at a semantic type, in order, or
none where one means none. -/
def Term.denoteElements (context : Context) : List Term → (item : SemanticType) →
    Option (context.Denotation interpretation.types → List (item.Denotation interpretation.types))
  | [], _ => some fun _ ↦ []
  | first :: rest, item => do
    let firstValue ← Term.denote context first item
    let restValue ← Term.denoteElements context rest item
    return fun values ↦ firstValue values :: restValue values

/-- Gives the values of the fields of a structure that terms mean at the semantic types of the
fields, each by the name of its field in the order of their declaration, or none where a name
differs or a term means none. -/
def Term.denoteFields (context : Context) : List (String × Term) → (fields : Context) →
    Option (context.Denotation interpretation.types → fields.Denotation interpretation.types)
  | [], [] => some fun _ ↦ ()
  | (name, first) :: rest, (declared, type) :: fields => do
    unless name = declared do none
    let firstValue ← Term.denote context first type
    let restValue ← Term.denoteFields context rest fields
    return fun values ↦ (firstValue values, restValue values)
  | _, _ => none

/-- Gives the record of the values that terms mean at the types of the fields of a record, each by
the name of its field in the order of the record, or none where a name differs or a term means
none. -/
def Term.denoteRecord (context : Context) : List (String × Term) → (record : SemanticType) →
    Option (context.Denotation interpretation.types → record.Denotation interpretation.types)
  | [], .recordNil => some fun _ ↦ ()
  | (name, first) :: rest, .recordCons declared type record => do
    unless name = declared do none
    let firstValue ← Term.denote context first type
    let restValue ← Term.denoteRecord context rest record
    return fun values ↦ (firstValue values, restValue values)
  | _, _ => none

end

/-- Gives the term of the function of its parameters that a body is, its term where it takes no
parameters and a function of its parameters taken at once otherwise. -/
def Body.lambda (body : Body) : Term :=
  match body.parameters with
  | [] => body.term
  | parameters => .lambda (parameters.map fun parameter ↦ ⟨.name parameter, none⟩) body.term

/-- Gives the value that the body of a function of the theory means at the semantic type of the
function, the function of its parameters taken at once that its term means, or none where it means
none. -/
def Body.denote (body : Body) (type : SemanticType) :
    Option (type.Denotation interpretation.types) :=
  (Term.denote interpretation [] body.lambda type).map fun value ↦ value ()

end Translator.Core

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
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
  /-- The functions of one parameter from a type to a type. -/
  | function (domain codomain : SemanticType)
  /-- The functions of several parameters taken at once: the first parameter and the rest, ending
  in a function of one parameter. -/
  | positional (domain rest : SemanticType)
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
  deriving Repr, DecidableEq

/-- The types of Lean that the names of the semantic types stand for: a structure of the theory by
its declaration, a type parameter by its name, and the monad of the computations. -/
structure Types where
  /-- The type of Lean that every structure stands for. -/
  named : Reference → Type
  /-- The type of Lean that every type parameter stands for. -/
  parameters : String → Type
  /-- The monad of the computations. -/
  monad : Type → Type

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
  | .function domain codomain => domain.Denotation types → codomain.Denotation types
  | .positional domain rest => domain.Denotation types → rest.Denotation types
  | .morphism domain codomain => domain.Denotation types ⟶ codomain.Denotation types
  | .monadic element => types.monad (element.Denotation types)
  | .monadicStream element =>
    Falkara.Simulation.MonadicStream types.monad (element.Denotation types)
  | .monadicResumption element result =>
    Falkara.Simulation.MonadicResumption types.monad (element.Denotation types)
      (result.Denotation types)
  | .recordNil => Unit
  | .recordCons _ type rest => type.Denotation types × rest.Denotation types

/-- Gives the equality of Lean of a rational number, a string, a boolean, a character, or a natural
number, or none for every other semantic type. -/
def SemanticType.equality? (types : Types) :
    (type : SemanticType) → Option (BEq (type.Denotation types))
  | .rational => some (inferInstanceAs (BEq Rat))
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

/-- Gives the semantic type of a function of parameters into a codomain: one parameter as
{name}`SemanticType.function`, several as {name}`SemanticType.positional` ending in
{name}`SemanticType.function`, and none as the codomain itself. -/
def SemanticType.ofParameters : List SemanticType → SemanticType → SemanticType
  | [], codomain => codomain
  | [domain], codomain => .function domain codomain
  | domain :: rest, codomain => .positional domain (SemanticType.ofParameters rest codomain)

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

/-- Gives the semantic type of the signature of a function, the function of its first parameter to
the function of the rest, every bundled structure among the declarations of a list that it takes
or gives as the record of its fields, or none where a type has none. -/
def TypeTerm.semanticSignature? (reading : TypeReading)
    (bundles : List (Reference × List (TypeParameter Argument) × List (Field TypeTerm))) :
    TypeTerm → Option SemanticType
  | .function [] parameters result => do
    let types ← parameters.mapM fun | .mk _ type => type.semanticBundle? reading bundles
    return types.foldr .function (← result.semanticBundle? reading bundles)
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
  /-- The bundled structures, which a term builds at the record of their fields. -/
  bundles : List Reference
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

/-- Extends a context by the binders of a positional function and builds its semantic type from the
codomain in the extended context, or none where a binder names no type or fails to extend the
context. -/
def extendPositionalType? (types : Types) (codomain : Context → Option SemanticType)
    (context : Context) : List Binder → Option SemanticType
  | [binder] => do
    let domain ← (← binder.type).semantic? {}
    let ⟨extended, _⟩ ← binder.pattern.extend? types domain context
    return .function domain (← codomain extended)
  | binder :: second :: rest => do
    let domain ← (← binder.type).semantic? {}
    let ⟨extended, _⟩ ← binder.pattern.extend? types domain context
    return .positional domain (← extendPositionalType? types codomain extended (second :: rest))
  | [] => none

/-- Extends a context by the binders of a positional function and builds its denotation from the
denotation of its body in the extended context at the codomain, or none where a binder disagrees
with the domain or fails to extend the context. -/
def denotePositionalBinders (types : Types)
    (body : (extended : Context) → (codomain : SemanticType) →
      Option (extended.Denotation types → codomain.Denotation types))
    (context : Context) : List Binder → (type : SemanticType) →
    Option (context.Denotation types → type.Denotation types)
  | [binder], .function domain codomain => do
    unless binder.type.all (·.semantic? {} == some domain) do none
    let ⟨extended, binding⟩ ← binder.pattern.extend? types domain context
    let bodyValue ← body extended codomain
    return fun values argument ↦ bodyValue (binding (argument, values))
  | binder :: second :: rest, .positional domain restType => do
    unless binder.type.all (·.semantic? {} == some domain) do none
    let ⟨extended, binding⟩ ← binder.pattern.extend? types domain context
    let restValue ← denotePositionalBinders types body extended (second :: rest) restType
    return fun values argument ↦ restValue (binding (argument, values))
  | _, _ => none

variable (interpretation : Interpretation)

mutual

/-- Gives the semantic type of a term in a context where the term determines it, or none: the type
of a variable, a literal, a pair, a field, a structure, the result of an application of a function
or a morphism, of a binding, of a function whose binder names its type and of the morphism it gives,
of a declaration of the theory on its arguments, and of a primitive whose type parameters its
arguments determine. -/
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
  | .apply function _ | .applyMorphism function _ => do
    match ← Term.type? context function with
    | .function _ codomain | .morphism _ codomain => some codomain
    | _ => none
  | .call function arguments => do
    Term.positionalType? (← Term.type? context function) arguments
  | .lambda binder body _ => do
    let domain ← (← binder.type).semantic? {}
    let ⟨extended, _⟩ ← binder.pattern.extend? interpretation.types domain context
    return .function domain (← Term.type? extended body)
  | .positional first second rest body _ =>
    extendPositionalType? interpretation.types (fun extended ↦ Term.type? extended body) context
      (first :: second :: rest)
  | .morphism function => do
    let .function domain codomain ← Term.type? context function | none
    return .morphism domain codomain
  | .bind name value body => do
    Term.type? ((name, ← Term.type? context value) :: context) body
  | .construct reference none _ => some (.named reference)
  | .global reference arguments => do
    Term.argumentsType? context (← interpretation.globals.lookup reference).1 arguments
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
  | .primitive .booleanDifference _ => some .boolean
  | .primitive .booleanCond [_, whenTrue, _] => Term.type? context whenTrue
  | .primitive .stringCharacters _ => some (.array .character)
  | .primitive .stringOfCharacters _ => some .string
  | .primitive .characterToUpper _ => some .character
  | .primitive .arrayLength _ => some .natural
  | .primitive .optionSome [value] => return .option (← Term.type? context value)
  | .primitive .optionGetD [option, _] => do
    let .option item ← Term.type? context option | none
    return item
  | .primitive .optionMap [function, _] => do
    let .function _ codomain ← Term.type? context function | none
    return .option codomain
  | .primitive .optionMap₂ [function, _, _] => do
    let .function _ (.function _ codomain) ← Term.type? context function | none
    return .option codomain
  | .primitive .sumGetRight [sum] => do
    let .sum _ right ← Term.type? context sum | none
    return .option right
  | .primitive .sumMap [function, sum] => do
    let .function _ codomain ← Term.type? context function | none
    let .sum left _ ← Term.type? context sum | none
    return .sum left codomain
  | .primitive .arrayHead [list] | .primitive .arrayLast [list] => do
    let .array item ← Term.type? context list | none
    return .option item
  | .primitive .arrayTakeWhile [_, list] => Term.type? context list
  | .primitive .arrayMap [function, _] => do
    let .function _ codomain ← Term.type? context function | none
    return .array codomain
  | .primitive .streamScan [_, state, _] => return .stream (← Term.type? context state)
  | .primitive .monadicStreamScan [_, state, _] =>
    return .monadicStream (← Term.type? context state)
  | _ => none

/-- Gives the semantic type of the result of a function of a semantic type applied to arguments,
one after another, or none where it takes fewer. -/
def Term.argumentsType? (context : Context) : SemanticType → List Term → Option SemanticType
  | type, [] => some type
  | .function _ codomain, _ :: rest | .positional _ codomain, _ :: rest =>
    Term.argumentsType? context codomain rest
  | _, _ => none

/-- Gives the semantic type of the result of a positional function called with all of its arguments
at once, or none where the number of arguments differs from the arity of the function. -/
def Term.positionalType? : SemanticType → List Term → Option SemanticType
  | type, [] => some type
  | .function _ codomain, [_] => some codomain
  | .positional _ rest, _ :: second :: tail => Term.positionalType? rest (second :: tail)
  | _, _ => none

end

mutual

/-- Gives the value that a term means at a semantic type, at the values of the variables of a
context, or none where the term has no value at the type: a variable its value, a literal itself,
an element of a pair and a field their projections, a pair, an application of a function or of a
morphism, a function of its argument by the pattern of its binder and the morphism it gives, a
binding the body at the value, a structure of the theory the structure of the values of its fields,
and a bundled structure the record of them, a declaration of the theory its value applied to its
arguments, and a primitive its meaning at the types of the term applied to its arguments. -/
def Term.denote (context : Context) : Term → (type : SemanticType) →
    Option (context.Denotation interpretation.types → type.Denotation interpretation.types)
  | .bound name, type => do
    let ⟨found, value⟩ ← context.lookup? interpretation.types name
    if h : found = type then some (h ▸ value)
    -- A morphism stands for its function where a function is expected.
    else match found, value with
      | .morphism domain codomain, value =>
        if h : SemanticType.function domain codomain = type then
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
  | .apply function argument, type => do
    match ← Term.type? interpretation context function with
    | .function domain _ =>
      let functionValue ← Term.denote context function (.function domain type)
      let argumentValue ← Term.denote context argument domain
      return fun values ↦ functionValue values (argumentValue values)
    | .morphism domain _ =>
      let morphismValue ← Term.denote context function (.morphism domain type)
      let argumentValue ← Term.denote context argument domain
      return fun values ↦ ConcreteCategory.hom (morphismValue values) (argumentValue values)
    | _ => none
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
    Term.denotePositionalArguments context (first :: rest) functionType type functionValue
  | .lambda binder body _, .function domain codomain => do
    unless binder.type.all (·.semantic? {} == some domain) do none
    let ⟨extended, binding⟩ ← binder.pattern.extend? interpretation.types domain context
    let bodyValue ← Term.denote extended body codomain
    return fun values argument ↦ bodyValue (binding (argument, values))
  | .positional first second rest body _, type =>
    denotePositionalBinders interpretation.types
      (fun extended codomain ↦ Term.denote extended body codomain) context
      (first :: second :: rest) type
  | .morphism function, .morphism domain codomain => do
    let functionValue ← Term.denote context function (.function domain codomain)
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
    unless interpretation.bundles.any fun bundle ↦ decide (bundle = reference) do none
    Term.denoteRecord context fields (.recordCons name type rest)
  | .global reference arguments, type => do
    let ⟨globalType, value⟩ ← interpretation.globals.lookup reference
    Term.denoteArguments context arguments globalType type fun _ ↦ value
  -- The integer of a rational literal means its value as the argument of the literal alone.
  | .primitive .rationalLiteral [.natural value], .rational =>
    some fun _ ↦ (Primitive.denote.{0} .rationalLiteral).down value
  | .primitive .rationalNegate [rational], .rational => do
    let rationalValue ← Term.denote context rational .rational
    return fun values ↦ (Primitive.denote.{0} .rationalNegate).down (rationalValue values)
  | .primitive .rationalAdd [left, right], .rational => do
    let leftValue ← Term.denote context left .rational
    let rightValue ← Term.denote context right .rational
    return fun values ↦
      (Primitive.denote.{0} .rationalAdd).down (leftValue values) (rightValue values)
  | .primitive .rationalSubtract [left, right], .rational => do
    let leftValue ← Term.denote context left .rational
    let rightValue ← Term.denote context right .rational
    return fun values ↦
      (Primitive.denote.{0} .rationalSubtract).down (leftValue values) (rightValue values)
  | .primitive .rationalMultiply [left, right], .rational => do
    let leftValue ← Term.denote context left .rational
    let rightValue ← Term.denote context right .rational
    return fun values ↦
      (Primitive.denote.{0} .rationalMultiply).down (leftValue values) (rightValue values)
  | .primitive .rationalDivide [left, right], .option .rational => do
    let leftValue ← Term.denote context left .rational
    let rightValue ← Term.denote context right .rational
    return fun values ↦
      (Primitive.denote.{0} .rationalDivide).down (leftValue values) (rightValue values)
  | .primitive .rationalQuotient [left, right], .rational => do
    let leftValue ← Term.denote context left .rational
    let rightValue ← Term.denote context right .rational
    return fun values ↦
      (Primitive.denote.{0} .rationalQuotient).down (leftValue values) (rightValue values)
  | .primitive .rationalMinimum [left, right], .rational => do
    let leftValue ← Term.denote context left .rational
    let rightValue ← Term.denote context right .rational
    return fun values ↦
      (Primitive.denote.{0} .rationalMinimum).down (leftValue values) (rightValue values)
  | .primitive .rationalMaximum [left, right], .rational => do
    let leftValue ← Term.denote context left .rational
    let rightValue ← Term.denote context right .rational
    return fun values ↦
      (Primitive.denote.{0} .rationalMaximum).down (leftValue values) (rightValue values)
  | .primitive .optionSome [value], .option item => do
    let valueValue ← Term.denote context value item
    return fun values ↦ Primitive.denote.{0} .optionSome _ (valueValue values)
  | .primitive .optionNone [], .option item => some fun _ ↦
    Primitive.denote.{0} .optionNone (item.Denotation interpretation.types)
  | .primitive .optionMap [function, option], .option codomain => do
    let .option domain ← Term.type? interpretation context option | none
    let functionValue ← Term.denote context function (.function domain codomain)
    let optionValue ← Term.denote context option (.option domain)
    return fun values ↦
      Primitive.denote.{0} .optionMap _ _ (functionValue values) (optionValue values)
  | .primitive .optionMap₂ [function, first, second], .option codomain => do
    let .option firstType ← Term.type? interpretation context first | none
    let .option secondType ← Term.type? interpretation context second | none
    let functionValue ←
      Term.denote context function (.function firstType (.function secondType codomain))
    let firstValue ← Term.denote context first (.option firstType)
    let secondValue ← Term.denote context second (.option secondType)
    return fun values ↦ Primitive.denote.{0} .optionMap₂ _ _ _ (functionValue values)
      (firstValue values) (secondValue values)
  | .primitive .optionGetD [option, default], type => do
    let optionValue ← Term.denote context option (.option type)
    let defaultValue ← Term.denote context default type
    return fun values ↦
      Primitive.denote.{0} .optionGetD _ (optionValue values) (defaultValue values)
  | .primitive .optionAny [predicate, option], .boolean => do
    let .option item ← Term.type? interpretation context option | none
    let predicateValue ← Term.denote context predicate (.function item .boolean)
    let optionValue ← Term.denote context option (.option item)
    return fun values ↦
      Primitive.denote.{0} .optionAny _ (predicateValue values) (optionValue values)
  | .primitive .sumLeft [value], .sum left right => do
    let valueValue ← Term.denote context value left
    return fun values ↦ Primitive.denote.{0} .sumLeft _ (right.Denotation interpretation.types)
      (valueValue values)
  | .primitive .sumRight [value], .sum left right => do
    let valueValue ← Term.denote context value right
    return fun values ↦ Primitive.denote.{0} .sumRight (left.Denotation interpretation.types) _
      (valueValue values)
  | .primitive .sumGetRight [sum], .option right => do
    let .sum left _ ← Term.type? interpretation context sum | none
    let sumValue ← Term.denote context sum (.sum left right)
    return fun values ↦ Primitive.denote.{0} .sumGetRight _ _ (sumValue values)
  | .primitive .sumMap [function, sum], .sum left codomain => do
    let .sum _ domain ← Term.type? interpretation context sum | none
    let functionValue ← Term.denote context function (.function domain codomain)
    let sumValue ← Term.denote context sum (.sum left domain)
    return fun values ↦
      Primitive.denote.{0} .sumMap _ _ _ (functionValue values) (sumValue values)
  | .primitive .booleanTrue [], .boolean => some fun _ ↦ (Primitive.denote.{0} .booleanTrue).down
  | .primitive .booleanFalse [], .boolean => some fun _ ↦ (Primitive.denote.{0} .booleanFalse).down
  | .primitive .booleanAnd [left, right], .boolean => do
    let leftValue ← Term.denote context left .boolean
    let rightValue ← Term.denote context right .boolean
    return fun values ↦
      (Primitive.denote.{0} .booleanAnd).down (leftValue values) (rightValue values)
  | .primitive .booleanNot [boolean], .boolean => do
    let booleanValue ← Term.denote context boolean .boolean
    return fun values ↦ (Primitive.denote.{0} .booleanNot).down (booleanValue values)
  | .primitive .booleanOr [left, right], .boolean => do
    let leftValue ← Term.denote context left .boolean
    let rightValue ← Term.denote context right .boolean
    return fun values ↦
      (Primitive.denote.{0} .booleanOr).down (leftValue values) (rightValue values)
  | .primitive .booleanImplies [left, right], .boolean => do
    let leftValue ← Term.denote context left .boolean
    let rightValue ← Term.denote context right .boolean
    return fun values ↦
      (Primitive.denote.{0} .booleanImplies).down (leftValue values) (rightValue values)
  | .primitive .booleanExclusiveOr [left, right], .boolean => do
    let leftValue ← Term.denote context left .boolean
    let rightValue ← Term.denote context right .boolean
    return fun values ↦
      (Primitive.denote.{0} .booleanExclusiveOr).down (leftValue values) (rightValue values)
  | .primitive .booleanEquivalent [left, right], .boolean => do
    let leftValue ← Term.denote context left .boolean
    let rightValue ← Term.denote context right .boolean
    return fun values ↦
      (Primitive.denote.{0} .booleanEquivalent).down (leftValue values) (rightValue values)
  | .primitive .booleanDifference [left, right], .boolean => do
    let leftValue ← Term.denote context left .boolean
    let rightValue ← Term.denote context right .boolean
    return fun values ↦
      (Primitive.denote.{0} .booleanDifference).down (leftValue values) (rightValue values)
  | .primitive .rationalLessThan [left, right], .boolean => do
    let leftValue ← Term.denote context left .rational
    let rightValue ← Term.denote context right .rational
    return fun values ↦ @decide
      ((Primitive.denote.{0} .rationalLessThan).down (leftValue values) (rightValue values))
      (Rat.instDecidableLt (leftValue values) (rightValue values))
  | .primitive .rationalLessEqual [left, right], .boolean => do
    let leftValue ← Term.denote context left .rational
    let rightValue ← Term.denote context right .rational
    return fun values ↦ @decide
      ((Primitive.denote.{0} .rationalLessEqual).down (leftValue values) (rightValue values))
      (Rat.instDecidableLe (leftValue values) (rightValue values))
  | .primitive .rationalEquals [left, right], .boolean => do
    let leftValue ← Term.denote context left .rational
    let rightValue ← Term.denote context right .rational
    return fun values ↦ @decide
      ((Primitive.denote.{0} .rationalEquals).down (leftValue values) (rightValue values))
      (instDecidableEqRat (leftValue values) (rightValue values))
  | .primitive .booleanCond [condition, whenTrue, whenFalse], type => do
    let conditionValue ← Term.denote context condition .boolean
    let whenTrueValue ← Term.denote context whenTrue type
    let whenFalseValue ← Term.denote context whenFalse type
    return fun values ↦ Primitive.denote.{0} .booleanCond _ (conditionValue values)
      (whenTrueValue values) (whenFalseValue values)
  | .primitive .naturalLessEqual [left, right], .boolean => do
    let leftValue ← Term.denote context left .natural
    let rightValue ← Term.denote context right .natural
    return fun values ↦ @decide
      ((Primitive.denote.{0} .naturalLessEqual).down (leftValue values) (rightValue values))
      (Nat.decLe (leftValue values) (rightValue values))
  | .primitive .stringCharacters [string], .array .character => do
    let stringValue ← Term.denote context string .string
    return fun values ↦ (Primitive.denote.{0} .stringCharacters).down (stringValue values)
  | .primitive .stringOfCharacters [characters], .string => do
    let charactersValue ← Term.denote context characters (.array .character)
    return fun values ↦ (Primitive.denote.{0} .stringOfCharacters).down (charactersValue values)
  | .primitive .characterToUpper [letter], .character => do
    let letterValue ← Term.denote context letter .character
    return fun values ↦ (Primitive.denote.{0} .characterToUpper).down (letterValue values)
  | .primitive .characterEquals [left, right], .boolean => do
    let leftValue ← Term.denote context left .character
    let rightValue ← Term.denote context right .character
    return fun values ↦
      (Primitive.denote.{0} .characterEquals).down (leftValue values) (rightValue values)
  | .primitive .characterNotEquals [left, right], .boolean => do
    let leftValue ← Term.denote context left .character
    let rightValue ← Term.denote context right .character
    return fun values ↦
      (Primitive.denote.{0} .characterNotEquals).down (leftValue values) (rightValue values)
  | .primitive .arrayLength [list], .natural => do
    let .array item ← Term.type? interpretation context list | none
    let listValue ← Term.denote context list (.array item)
    return fun values ↦ Primitive.denote.{0} .arrayLength _ (listValue values)
  | .primitive .arrayEvery [list, predicate], .boolean => do
    let .array item ← Term.type? interpretation context list | none
    let listValue ← Term.denote context list (.array item)
    let predicateValue ← Term.denote context predicate (.function item .boolean)
    return fun values ↦
      Primitive.denote.{0} .arrayEvery _ (listValue values) (predicateValue values)
  | .primitive .arrayContains [list, value], .boolean => do
    let .array item ← Term.type? interpretation context list | none
    let equality ← item.equality? interpretation.types
    let listValue ← Term.denote context list (.array item)
    let valueValue ← Term.denote context value item
    return fun values ↦ letI := equality
      Primitive.denote.{0} .arrayContains (item.Denotation interpretation.types)
        (listValue values) (valueValue values)
  | .primitive .arrayHead [list], .option item => do
    let listValue ← Term.denote context list (.array item)
    return fun values ↦ Primitive.denote.{0} .arrayHead _ (listValue values)
  | .primitive .arrayLast [list], .option item => do
    let listValue ← Term.denote context list (.array item)
    return fun values ↦ Primitive.denote.{0} .arrayLast _ (listValue values)
  | .primitive .arrayTakeWhile [predicate, list], .array item => do
    let predicateValue ← Term.denote context predicate (.function item .boolean)
    let listValue ← Term.denote context list (.array item)
    return fun values ↦
      Primitive.denote.{0} .arrayTakeWhile _ (predicateValue values) (listValue values)
  | .primitive .arrayMap [function, list], .array codomain => do
    let .array domain ← Term.type? interpretation context list | none
    let functionValue ← Term.denote context function (.function domain codomain)
    let listValue ← Term.denote context list (.array domain)
    return fun values ↦
      Primitive.denote.{0} .arrayMap _ _ (functionValue values) (listValue values)
  | .primitive .streamMap [function, stream], .stream codomain => do
    let .stream domain ← Term.type? interpretation context stream | none
    let functionValue ← Term.denote context function (.function domain codomain)
    let streamValue ← Term.denote context stream (.stream domain)
    return fun values ↦
      Primitive.denote.{0} .streamMap _ _ (functionValue values) (streamValue values)
  | .primitive .streamMapAccum [step, state, inputs], .stream output => do
    let stateType ← Term.type? interpretation context state
    let .stream input ← Term.type? interpretation context inputs | none
    let stepValue ← Term.denote context step
      (.function stateType (.function input (.product none output stateType)))
    let stateValue ← Term.denote context state stateType
    let inputsValue ← Term.denote context inputs (.stream input)
    return fun values ↦ Primitive.denote.{0} .streamMapAccum _ _ _ (stepValue values)
      (stateValue values) (inputsValue values)
  | .primitive .streamScan [step, state, inputs], .stream stateType => do
    let .stream input ← Term.type? interpretation context inputs | none
    let stepValue ← Term.denote context step (.function stateType (.function input stateType))
    let stateValue ← Term.denote context state stateType
    let inputsValue ← Term.denote context inputs (.stream input)
    return fun values ↦ Primitive.denote.{0} .streamScan _ _ (stepValue values)
      (stateValue values) (inputsValue values)
  | .primitive .streamUnfold [step, state], .stream output => do
    let stateType ← Term.type? interpretation context state
    let stepValue ← Term.denote context step (.function stateType (.product none output stateType))
    let stateValue ← Term.denote context state stateType
    return fun values ↦
      Primitive.denote.{0} .streamUnfold _ _ (stepValue values) (stateValue values)
  | .primitive .sequenceUnfold [step, state], .sequence output => do
    let stateType ← Term.type? interpretation context state
    let stepValue ← Term.denote context step
      (.function stateType (.option (.product none output stateType)))
    let stateValue ← Term.denote context state stateType
    return fun values ↦
      Primitive.denote.{0} .sequenceUnfold _ _ (stepValue values) (stateValue values)
  | .primitive .resumptionUnfold [step, state], .resumption output result => do
    let stateType ← Term.type? interpretation context state
    let stepValue ← Term.denote context step
      (.function stateType (.sum result (.product none output stateType)))
    let stateValue ← Term.denote context state stateType
    return fun values ↦
      Primitive.denote.{0} .resumptionUnfold _ _ _ (stepValue values) (stateValue values)
  | .primitive .monadPure [value], .monadic item => do
    let valueValue ← Term.denote context value item
    return fun values ↦ letI := interpretation.monadInstance
      Primitive.denote.{0} .monadPure interpretation.types.monad _ (valueValue values)
  | .primitive .monadMap [function, computation], .monadic codomain => do
    let .monadic domain ← Term.type? interpretation context computation | none
    let functionValue ← Term.denote context function (.function domain codomain)
    let computationValue ← Term.denote context computation (.monadic domain)
    return fun values ↦ letI := interpretation.monadInstance
      Primitive.denote.{0} .monadMap interpretation.types.monad _ _ (functionValue values)
        (computationValue values)
  | .primitive .monadBind [computation, function], .monadic codomain => do
    let .monadic domain ← Term.type? interpretation context computation | none
    let computationValue ← Term.denote context computation (.monadic domain)
    let functionValue ← Term.denote context function (.function domain (.monadic codomain))
    return fun values ↦ letI := interpretation.monadInstance
      Primitive.denote.{0} .monadBind interpretation.types.monad _ _ (computationValue values)
        (functionValue values)
  | .primitive .monadMap₂ [function, first, second], .monadic codomain => do
    let .monadic firstType ← Term.type? interpretation context first | none
    let .monadic secondType ← Term.type? interpretation context second | none
    let functionValue ←
      Term.denote context function (.function firstType (.function secondType codomain))
    let firstValue ← Term.denote context first (.monadic firstType)
    let secondValue ← Term.denote context second (.monadic secondType)
    return fun values ↦ letI := interpretation.monadInstance
      Primitive.denote.{0} .monadMap₂ interpretation.types.monad _ _ _ (functionValue values)
        (firstValue values) (secondValue values)
  | .primitive .monadicStreamUnfold [step, state], .monadicStream output => do
    let stateType ← Term.type? interpretation context state
    let stepValue ← Term.denote context step
      (.function stateType (.monadic (.product none output stateType)))
    let stateValue ← Term.denote context state stateType
    return fun values ↦ letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicStreamUnfold interpretation.types.monad _ _ (stepValue values)
        (stateValue values)
  | .primitive .monadicStreamUnfoldOption [step, state], .monadicStream output => do
    let stateType ← Term.type? interpretation context state
    let stepValue ← Term.denote context step
      (.function stateType (.monadic (.option (.product none output stateType))))
    let stateValue ← Term.denote context state stateType
    return fun values ↦ letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicStreamUnfoldOption interpretation.types.monad _ _
        (stepValue values) (stateValue values)
  | .primitive .monadicStreamMapAccum [step, state, inputs], .monadicStream output => do
    let stateType ← Term.type? interpretation context state
    let .stream input ← Term.type? interpretation context inputs | none
    let stepValue ← Term.denote context step
      (.function stateType (.function input (.monadic (.product none output stateType))))
    let stateValue ← Term.denote context state stateType
    let inputsValue ← Term.denote context inputs (.stream input)
    return fun values ↦ letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicStreamMapAccum interpretation.types.monad _ _ _
        (stepValue values) (stateValue values) (inputsValue values)
  | .primitive .monadicStreamScan [step, state, inputs], .monadicStream stateType => do
    let .stream input ← Term.type? interpretation context inputs | none
    let stepValue ← Term.denote context step
      (.function stateType (.function input (.monadic stateType)))
    let stateValue ← Term.denote context state stateType
    let inputsValue ← Term.denote context inputs (.stream input)
    return fun values ↦ letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicStreamScan interpretation.types.monad _ _ (stepValue values)
        (stateValue values) (inputsValue values)
  | .primitive .monadicStreamMap [function, stream], .monadicStream codomain => do
    let .monadicStream domain ← Term.type? interpretation context stream | none
    let functionValue ← Term.denote context function (.function domain codomain)
    let streamValue ← Term.denote context stream (.monadicStream domain)
    return fun values ↦ letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicStreamMap interpretation.types.monad _ _ (functionValue values)
        (streamValue values)
  | .primitive .monadicResumptionUnfold [step, state], .monadicResumption output result => do
    let stateType ← Term.type? interpretation context state
    let stepValue ← Term.denote context step
      (.function stateType (.monadic (.sum result (.product none output stateType))))
    let stateValue ← Term.denote context state stateType
    return fun values ↦ letI := interpretation.monadInstance
      Primitive.denote.{0} .monadicResumptionUnfold interpretation.types.monad _ _ _
        (stepValue values) (stateValue values)
  | _, _ => none

/-- Gives the list of the values that the elements of a list mean at a semantic type, in order, or
none where one means none. -/
def Term.denoteElements (context : Context) : List Term → (item : SemanticType) →
    Option (context.Denotation interpretation.types → List (item.Denotation interpretation.types))
  | [], _ => some fun _ ↦ []
  | first :: rest, item => do
    let firstValue ← Term.denote context first item
    let restValue ← Term.denoteElements context rest item
    return fun values ↦ firstValue values :: restValue values

/-- Gives the value that a function of a semantic type means applied to arguments, one after
another, at a semantic type, or none where an argument means none at the domain it meets or the
result is of another type. -/
def Term.denoteArguments (context : Context) : List Term → (function type : SemanticType) →
    (context.Denotation interpretation.types → function.Denotation interpretation.types) →
    Option (context.Denotation interpretation.types → type.Denotation interpretation.types)
  | [], function, type, functionValue =>
    if h : function = type then some (h ▸ functionValue) else none
  | argument :: rest, .function domain codomain, type, functionValue
  | argument :: rest, .positional domain codomain, type, functionValue => do
    let argumentValue ← Term.denote context argument domain
    Term.denoteArguments context rest codomain type fun values ↦
      functionValue values (argumentValue values)
  | _, _, _, _ => none

/-- Gives the value that a positional function means called with all of its arguments at once, at a
semantic type, or none where the number of arguments differs from its arity, an argument means none
at its domain, or the result is of another type. -/
def Term.denotePositionalArguments (context : Context) : List Term →
    (function type : SemanticType) →
    (context.Denotation interpretation.types → function.Denotation interpretation.types) →
    Option (context.Denotation interpretation.types → type.Denotation interpretation.types)
  | [argument], .function domain codomain, type, functionValue => do
    let argumentValue ← Term.denote context argument domain
    if h : codomain = type then
      some fun values ↦ h ▸ functionValue values (argumentValue values)
    else none
  | argument :: second :: rest, .positional domain codomain, type, functionValue => do
    let argumentValue ← Term.denote context argument domain
    Term.denotePositionalArguments context (second :: rest) codomain type fun values ↦
      functionValue values (argumentValue values)
  | _, _, _, _ => none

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

/-- Gives the value that the body of a function of the theory means at the semantic type of the
function, the function of its parameters, one after another, that its term means, or none where it
means none. -/
def Body.denote (body : Body) (type : SemanticType) :
    Option (type.Denotation interpretation.types) :=
  (Term.denote interpretation []
    (body.parameters.foldr (fun parameter term ↦ Term.lambda ⟨.name parameter, none⟩ term)
      body.term)
    type).map fun value ↦ value ()

end Translator.Core

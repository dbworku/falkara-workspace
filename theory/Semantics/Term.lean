/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Semantics.Signature

/-!
# Term

The module defines the value of Lean that a term of the core means in a context at a semantic type,
built from the meaning of every primitive, and the value that the body of a function of the theory
means at the type of the function.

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

A structure built at a record means the values of its fields, where the interpretation takes its
declaration as a bundled structure and the names of the fields are those of the bundled structure.

A morphism of the category of types stands for the morphism of Lean, which Lean applies by its
function, {name}`CategoryTheory.ConcreteCategory.hom`, and makes of a function by
{name}`TypeCat.ofHom`, as the theory states the structure of a coalgebra as a morphism. A variable
of a morphism stands for its function where a function is expected, as Lean takes a morphism as its
function there, such as the morphism that the map of a sum or of a computation maps by.

The integer of a rational literal, the term {name}`Translator.Core.Term.natural`, means a value as
the argument of the literal alone, the one place where the reading builds it, and nothing
elsewhere, as Effect writes it as an integer of arbitrary size that only {lit}`Rational.fromBigInt`
takes, while a natural number of the type of the natural numbers is the term
{name}`Translator.Core.Term.number`, which a number of JavaScript represents.
-/

@[expose] public section

namespace Translator.Core

open CategoryTheory

variable (interpretation : Interpretation)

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
  | .numeral .integer n 0, .integer => some fun _ ↦ (n : Int)
  | .numeral .uint8 n 0, .uint8 => some fun _ ↦ n.toUInt8
  | .numeral .uint32 n 0, .uint32 => some fun _ ↦ n.toUInt32
  | .numeral .float m e, .float =>
    some fun _ ↦ (OfScientific.ofScientific m (e < 0) e.natAbs : Float)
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

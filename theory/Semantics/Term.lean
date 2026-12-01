/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Core.Declaration
public import Semantics.Primitive

/-!
# Term

The module defines the meaning of the terms of the core in their simple fragment, the terms whose
types take no type parameter: the simple types, a type of Lean for each, the contexts of the
variables of a term, the interpretation of the declarations of the theory that a term names, and
the value of Lean that a term means in a context at a simple type, built from the meaning of every
primitive, and the value that the body of a function of the theory means at the type of the
function.

## Implementation Notes

The meaning is a function of Lean into the values of Lean that the simple types stand for, rather
than a translation of a term into an expression of Lean or a function into one type of every value,
so a theorem may speak of the meaning of every term, and the meaning of a term is the value itself,
which the definition that a reading reads it from equals by definition.

A term of the core carries no type, as no function names the type of its parameter and no
primitive its type parameters, so a term means a value at a type alone. The meaning checks a term
against a simple type that it is given, a function against a function type and a primitive against
the type of its result, and infers the type of a term only where a type parameter of a primitive
lies in no type it is given, such as the element of a list whose length a term takes, and where a
variable or a declaration of the theory is applied. The meaning is none where a term has no value
at the type, and otherwise a value that Lean computes from the term by definition, so the meaning
of a term that a reading gives closes against the definition it was read from by `rfl`.

A simple type is a type of its own rather than a type of the core, as the meaning compares two
simple types where a variable of one type stands at another, which a type of the core, nested in a
list, decides by no equality that Lean derives. The simple types leave out the type parameters, the
streams, the sequences, the resumptions, the computations, and the functors, so the meaning covers
no term of them, and every type lies in the lowest universe.

Two references are one where their names are one component by component, as the module decides,
since Lean holds the equality of its names opaque to its kernel, which would stop the meaning of a
term that compares two references short of a value.

A declaration of the theory means what an interpretation gives it: a structure a type of Lean with
its fields, the structure of the values of its fields, and the values of the fields of a structure,
and a function or a value its value with its simple type. A structure that the interpretation leaves
out stands for the empty type, as the meaning of a type is total.

A primitive means the value of Lean that its meaning gives at the types of the term, and a
proposition that stands for a boolean, whether a natural number is at most another, means the
boolean that decides it, as the reading decides again every proposition that stands for a boolean.
A list holds a value by the equality of Lean of a rational number, a string, a boolean, a
character, or a natural number alone, as Lean synthesizes another equality for every other type.
-/

@[expose] public section

namespace Translator.Core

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

/-- A simple type of the core, a type that takes no type parameter. -/
inductive SimpleType where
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
  /-- The options of a type. -/
  | option (element : SimpleType)
  /-- The finite arrays of a type. -/
  | array (element : SimpleType)
  /-- The product of two types. -/
  | product (first second : SimpleType)
  /-- The binary sum of two types. -/
  | sum (left right : SimpleType)
  /-- The functions from a type to a type. -/
  | function (domain codomain : SimpleType)
  deriving Repr, DecidableEq

/-- Gives the type of Lean that a simple type stands for, given the type that every structure of
the theory stands for. -/
def SimpleType.Denotation (types : Reference → Type) : SimpleType → Type
  | .rational => Rat
  | .string => String
  | .boolean => Bool
  | .unit => Unit
  | .character => Char
  | .natural => ℕ
  | .named reference => types reference
  | .option element => Option (element.Denotation types)
  | .array element => List (element.Denotation types)
  | .product first second => first.Denotation types × second.Denotation types
  | .sum left right => left.Denotation types ⊕ right.Denotation types
  | .function domain codomain => domain.Denotation types → codomain.Denotation types

/-- Gives the equality of Lean of a rational number, a string, a boolean, a character, or a natural
number, or none for every other simple type. -/
def SimpleType.equality? (types : Reference → Type) :
    (type : SimpleType) → Option (BEq (type.Denotation types))
  | .rational => some (inferInstanceAs (BEq Rat))
  | .string => some (inferInstanceAs (BEq String))
  | .boolean => some (inferInstanceAs (BEq Bool))
  | .character => some (inferInstanceAs (BEq Char))
  | .natural => some (inferInstanceAs (BEq ℕ))
  | _ => none

mutual

/-- Gives the simple type that a type of the core is, or none where it takes a type parameter or a
type outside the simple types: a product of two fields as the product of their types, and a
function without type parameters as the function of its first parameter to the function of the
rest. -/
def TypeTerm.simple? : TypeTerm → Option SimpleType
  | .rational => some .rational
  | .string => some .string
  | .boolean => some .boolean
  | .unit => some .unit
  | .character => some .character
  | .natural => some .natural
  | .named reference [] _ => some (.named reference)
  | .option element => return .option (← element.simple?)
  | .array element => return .array (← element.simple?)
  | .product _ [.mk _ first, .mk _ second] => return .product (← first.simple?) (← second.simple?)
  | .sum left right => return .sum (← left.simple?) (← right.simple?)
  | .function [] parameters result =>
    return (← TypeTerm.simpleParameters? parameters).foldr .function (← result.simple?)
  | _ => none

/-- Gives the simple types of the parameters of a function, in order, or none where one has none. -/
def TypeTerm.simpleParameters? : List NamedType → Option (List SimpleType)
  | [] => some []
  | .mk _ type :: rest => return (← type.simple?) :: (← TypeTerm.simpleParameters? rest)

end

/-- A context, the simple type of every variable by its name, the variable bound last first. -/
abbrev Context := List (String × SimpleType)

/-- Gives the type of the values of the variables of a context, the product of their types in the
order of the context. -/
def Context.Denotation (types : Reference → Type) : Context → Type
  | [] => Unit
  | (_, type) :: context => type.Denotation types × Context.Denotation types context

/-- Gives the simple type of the variable that a context binds last by a name, and its value at the
values of the variables of the context, or none where the context binds no variable by the name. -/
def Context.lookup? (types : Reference → Type) : (context : Context) → String →
    Option ((type : SimpleType) × (context.Denotation types → type.Denotation types))
  | [], _ => none
  | (bound, type) :: context, name =>
    if bound = name then some ⟨type, fun values ↦ values.1⟩
    else (Context.lookup? types context name).map fun found ↦
      ⟨found.1, fun values ↦ found.2 values.2⟩

/-- The interpretation of a structure of the theory by its fields. -/
structure StructureInterpretation (types : Reference → Type) (reference : Reference) where
  /-- The fields by their names and simple types, in the order of their declaration. -/
  fields : Context
  /-- The structure of the values of its fields. -/
  make : fields.Denotation types → types reference
  /-- The values of the fields of a structure. -/
  project : types reference → fields.Denotation types

/-- An interpretation of the declarations of the theory that a term names. -/
structure Interpretation where
  /-- The type of Lean that every structure stands for. -/
  types : Reference → Type
  /-- The interpretation of every structure that the interpretation interprets. -/
  structures : List ((reference : Reference) × StructureInterpretation types reference)
  /-- The simple type and the value of every function and value that the interpretation
  interprets. -/
  globals : List (Reference × (type : SimpleType) × type.Denotation types)

/-- Gives the interpretation of a structure that an interpretation interprets, or none. -/
def Interpretation.structure? (interpretation : Interpretation) (reference : Reference) :
    Option (StructureInterpretation interpretation.types reference) :=
  interpretation.structures.findSome? fun found ↦
    if h : found.1 = reference then some (h ▸ found.2) else none

/-- Gives the context that a pattern binds a value of a simple type in after a context, and the
values of its variables at the value and the values of the context, or none where the pattern does
not take the type apart: a name binds the whole value, the one value of the type of one value binds
none, and a pair binds its first component and then its second. -/
def Pattern.extend? (types : Reference → Type) : Pattern → (type : SimpleType) →
    (context : Context) → Option ((extended : Context) ×
      (type.Denotation types × context.Denotation types → extended.Denotation types))
  | .name bound, type, context => some ⟨(bound, type) :: context, fun values ↦ values⟩
  | .unit, .unit, context => some ⟨context, fun values ↦ values.2⟩
  | .pair _ first second, .product firstType secondType, context => do
    let ⟨inner, bindFirst⟩ ← Pattern.extend? types first firstType context
    let ⟨outer, bindSecond⟩ ← Pattern.extend? types second secondType inner
    return ⟨outer, fun values ↦ bindSecond (values.1.2, bindFirst (values.1.1, values.2))⟩
  | _, _, _ => none

variable (interpretation : Interpretation)

mutual

/-- Gives the simple type of a term in a context where the term determines it, or none: the type of
a variable, a literal, a pair, a field, a structure, the result of an application, of a binding, of
a function whose binder names its type, of a declaration of the theory on its arguments, and of a
primitive whose type parameters its arguments determine. -/
def Term.type? (context : Context) : Term → Option SimpleType
  | .bound name => (context.lookup? interpretation.types name).map (·.1)
  | .natural _ | .number _ => some .natural
  | .character _ => some .character
  | .text _ => some .string
  | .unit => some .unit
  | .element tuple 0 => do
    let .product first _ ← Term.type? context tuple | none
    return first
  | .element tuple 1 => do
    let .product _ second ← Term.type? context tuple | none
    return second
  | .field value name => do
    let .named reference ← Term.type? context value | none
    return (← (← interpretation.structure? reference).fields.lookup? interpretation.types name).1
  | .pair _ first second => do
    return .product (← Term.type? context first) (← Term.type? context second)
  | .apply function _ => do
    let .function _ codomain ← Term.type? context function | none
    return codomain
  | .call function arguments => do
    Term.argumentsType? context (← Term.type? context function) arguments
  | .lambda binder body => do
    let domain ← (← binder.type).simple?
    let ⟨extended, _⟩ ← binder.pattern.extend? interpretation.types domain context
    return .function domain (← Term.type? extended body)
  | .bind name value body => do
    Term.type? ((name, ← Term.type? context value) :: context) body
  | .construct reference none _ => some (.named reference)
  | .global reference arguments => do
    Term.argumentsType? context (← interpretation.globals.lookup reference).1 arguments
  | .primitive .rationalLiteral _ | .primitive .rationalNegate _ | .primitive .rationalAdd _
  | .primitive .rationalSubtract _ | .primitive .rationalMultiply _ => some .rational
  | .primitive .rationalDivide _ => some (.option .rational)
  | .primitive .booleanTrue _ | .primitive .booleanFalse _ | .primitive .booleanAnd _
  | .primitive .booleanNot _ | .primitive .naturalLessEqual _ | .primitive .characterEquals _
  | .primitive .characterNotEquals _ | .primitive .arrayEvery _ | .primitive .arrayContains _
  | .primitive .optionAny _ => some .boolean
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
  | _ => none

/-- Gives the simple type of the result of a function of a simple type applied to arguments, one
after another, or none where it takes fewer. -/
def Term.argumentsType? (context : Context) : SimpleType → List Term → Option SimpleType
  | type, [] => some type
  | .function _ codomain, _ :: rest => Term.argumentsType? context codomain rest
  | _, _ => none

end

mutual

/-- Gives the value that a term means at a simple type, at the values of the variables of a context,
or none where the term has no value at the type: a variable its value, a literal itself, an element
of a pair and a field their projections, a pair, an application, a function of its argument by the
pattern of its binder, a binding the body at the value, a structure of the theory the structure of
the values of its fields, a declaration of the theory its value applied to its arguments, and a
primitive its meaning at the types of the term applied to its arguments. -/
def Term.denote (context : Context) : Term → (type : SimpleType) →
    Option (context.Denotation interpretation.types → type.Denotation interpretation.types)
  | .bound name, type => do
    let ⟨found, value⟩ ← context.lookup? interpretation.types name
    if h : found = type then some (h ▸ value) else none
  | .natural value, .natural | .number value, .natural => some fun _ ↦ value
  | .character value, .character => some fun _ ↦ value
  | .text value, .string => some fun _ ↦ value
  | .unit, .unit => some fun _ ↦ ()
  | .array elements, .array item => Term.denoteElements context elements item
  | .element tuple 0, type => do
    let .product _ second ← Term.type? interpretation context tuple | none
    let value ← Term.denote context tuple (.product type second)
    return fun values ↦ (value values).1
  | .element tuple 1, type => do
    let .product first _ ← Term.type? interpretation context tuple | none
    let value ← Term.denote context tuple (.product first type)
    return fun values ↦ (value values).2
  | .field value name, type => do
    let .named reference ← Term.type? interpretation context value | none
    let interpreted ← interpretation.structure? reference
    let ⟨found, project⟩ ← interpreted.fields.lookup? interpretation.types name
    let whole ← Term.denote context value (.named reference)
    if h : found = type then some fun values ↦ h ▸ project (interpreted.project (whole values))
    else none
  | .pair _ first second, .product firstType secondType => do
    let firstValue ← Term.denote context first firstType
    let secondValue ← Term.denote context second secondType
    return fun values ↦ (firstValue values, secondValue values)
  | .apply function argument, type => do
    let .function domain _ ← Term.type? interpretation context function | none
    let functionValue ← Term.denote context function (.function domain type)
    let argumentValue ← Term.denote context argument domain
    return fun values ↦ functionValue values (argumentValue values)
  | .call function arguments, type => do
    let functionType ← Term.type? interpretation context function
    let functionValue ← Term.denote context function functionType
    Term.denoteArguments context arguments functionType type functionValue
  | .lambda binder body, .function domain codomain => do
    unless binder.type.all (·.simple? == some domain) do none
    let ⟨extended, binding⟩ ← binder.pattern.extend? interpretation.types domain context
    let bodyValue ← Term.denote extended body codomain
    return fun values argument ↦ bodyValue (binding (argument, values))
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
  | .global reference arguments, type => do
    let ⟨globalType, value⟩ ← interpretation.globals.lookup reference
    Term.denoteArguments context arguments globalType type fun _ ↦ value
  | .primitive .rationalLiteral [literal], .rational => do
    let literalValue ← Term.denote context literal .natural
    return fun values ↦ (Primitive.denote.{0} .rationalLiteral).down (literalValue values)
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
  | _, _ => none

/-- Gives the list of the values that the elements of a list mean at a simple type, in order, or
none where one means none. -/
def Term.denoteElements (context : Context) : List Term → (item : SimpleType) →
    Option (context.Denotation interpretation.types → List (item.Denotation interpretation.types))
  | [], _ => some fun _ ↦ []
  | first :: rest, item => do
    let firstValue ← Term.denote context first item
    let restValue ← Term.denoteElements context rest item
    return fun values ↦ firstValue values :: restValue values

/-- Gives the value that a function of a simple type means applied to arguments, one after another,
at a simple type, or none where an argument means none at the domain it meets or the result is of
another type. -/
def Term.denoteArguments (context : Context) : List Term → (function type : SimpleType) →
    (context.Denotation interpretation.types → function.Denotation interpretation.types) →
    Option (context.Denotation interpretation.types → type.Denotation interpretation.types)
  | [], function, type, functionValue =>
    if h : function = type then some (h ▸ functionValue) else none
  | argument :: rest, .function domain codomain, type, functionValue => do
    let argumentValue ← Term.denote context argument domain
    Term.denoteArguments context rest codomain type fun values ↦
      functionValue values (argumentValue values)
  | _, _, _, _ => none

/-- Gives the values of the fields of a structure that terms mean at the simple types of the fields,
each by the name of its field in the order of their declaration, or none where a name differs or a
term means none. -/
def Term.denoteFields (context : Context) : List (String × Term) → (fields : Context) →
    Option (context.Denotation interpretation.types → fields.Denotation interpretation.types)
  | [], [] => some fun _ ↦ ()
  | (name, first) :: rest, (declared, type) :: fields => do
    unless name = declared do none
    let firstValue ← Term.denote context first type
    let restValue ← Term.denoteFields context rest fields
    return fun values ↦ (firstValue values, restValue values)
  | _, _ => none

end

/-- Gives the value that the body of a function of the theory means at the simple type of the
function, the function of its parameters, one after another, that its term means, or none where it
means none. -/
def Body.denote (body : Body) (type : SimpleType) : Option (type.Denotation interpretation.types) :=
  (Term.denote interpretation []
    (body.parameters.foldr (fun parameter term ↦ Term.lambda ⟨.name parameter, none⟩ term)
      body.term)
    type).map fun value ↦ value ()

end Translator.Core

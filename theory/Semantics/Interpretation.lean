/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Semantics.Primitive.Number
public import Semantics.Reading

/-!
# Interpretation

The module defines the contexts of the variables of a term, the interpretation of the type
parameters, of the monad, and of the declarations of the theory that a term names, the contexts that
a pattern and the binders of a function extend a context to, and the semantic type of a term where
the term determines it.

## Implementation Notes

A declaration of the theory means what an interpretation gives it: a structure a type of Lean with
its fields, the structure of the values of its fields, and the values of the fields of a structure,
and a function or a value its value with its semantic type. A structure that the interpretation
leaves out stands for the empty type, as the meaning of a type is total.
-/

@[expose] public section

namespace Translator.Core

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
  /-- The exception instances available at each error type of the interpreted monad. -/
  exceptions : List ((error : SemanticType) × MonadExcept (error.Denotation types) types.monad) :=
    []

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
  | .numeral .integer _ 0 => some .integer
  | .numeral .uint8 _ 0 => some .uint8
  | .numeral .uint32 _ 0 => some .uint32
  | .numeral .float _ _ => some .float
  | .array (first :: _) => .array <$> Term.type? context first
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
  | .primitive .streamZip [left, right] => do
    let .stream a ← Term.type? context left | none
    let .stream b ← Term.type? context right | none
    return .stream (.product none a b)
  | .primitive .arrayGet [_, _, fallback] => Term.type? context fallback
  | .primitive .arrayGetOption [elements, _] => do
    let .array item ← Term.type? context elements | none
    return .option item
  | .primitive .arraySize _ => some .natural
  | .primitive op _ => (op.numericSignature? interpretation.types).map (·.1)
  | _ => none

end Translator.Core

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Semantics.Term

/-!
# Equation

The module states the equations of the meaning of a term, one for every form of a term and of a
list of its subterms, each of which holds by definition.

## Implementation Notes

Lean generates no equations for {name}`Translator.Core.Term.denote`, as it fails to split the
patterns of a structure at a structure and at a record, so the module states them, and a proof
rewrites by them, or simplifies by them, where it would otherwise state what the meaning unfolds to.
-/

@[expose] public section

namespace Translator.Core

open CategoryTheory

variable (interpretation : Interpretation) (context : Context) {name declared : String}
  {number : ℕ} {character : Char} {text : String} {primitive : Primitive}
  {term tuple first second arrow argument function : Term} {elements arguments rest : List Term}
  {fields typeFields : Option (String × String)} {members : List (String × Term)}
  {reference expected : Reference} {carrier result : Option TypeTerm} {binders : List Binder}
  {type item domain codomain firstType secondType record : SemanticType}
  {domains restDomains : SemanticTypes} {declaredFields : Context}

/-- A variable means its value, or the function of the morphism that it holds. -/
@[simp] theorem Term.denote_bound :
    Term.denote interpretation context (.bound name) type = (do
      let ⟨found, value⟩ ← context.lookup? interpretation.types name
      if h : found = type then some (h ▸ value)
      else match found, value with
        | .morphism domain codomain, value =>
          if h : SemanticType.unary domain codomain = type then
            some (h ▸ fun values argument ↦ ConcreteCategory.hom (value values) argument)
          else none
        | _, _ => none) := rfl

/-- A natural number means itself at the natural numbers. -/
@[simp] theorem Term.denote_number :
    Term.denote interpretation context (.number number) .natural = some fun _ ↦ number := rfl

/-- A character means itself at the characters. -/
@[simp] theorem Term.denote_character :
    Term.denote interpretation context (.character character) .character =
      some fun _ ↦ character := rfl

/-- A string means itself at the strings. -/
@[simp] theorem Term.denote_text :
    Term.denote interpretation context (.text text) .string = some fun _ ↦ text := rfl

/-- The one value of the type of one value means itself. -/
@[simp] theorem Term.denote_unit :
    Term.denote interpretation context .unit .unit = some fun _ ↦ () := rfl

/-- A list means the list of the meanings of its elements. -/
@[simp] theorem Term.denote_array :
    Term.denote interpretation context (.array elements) (.array item) =
      Term.denoteElements interpretation context elements item := rfl

/-- The first element of a pair means the first projection of the pair. -/
@[simp] theorem Term.denote_element_zero :
    Term.denote interpretation context (.element tuple 0) type = do
      let .product none _ second ← Term.type? interpretation context tuple | none
      let value ← Term.denote interpretation context tuple (.product none type second)
      return fun values ↦ (value values).1 := rfl

/-- The second element of a pair means the second projection of the pair. -/
@[simp] theorem Term.denote_element_one :
    Term.denote interpretation context (.element tuple 1) type = do
      let .product none first _ ← Term.type? interpretation context tuple | none
      let value ← Term.denote interpretation context tuple (.product none first type)
      return fun values ↦ (value values).2 := rfl

/-- A field means the projection of the whole to the field. -/
@[simp] theorem Term.denote_field :
    Term.denote interpretation context (.field term name) type = (do
      match ← Term.type? interpretation context term with
      | .named reference =>
        let interpreted ← interpretation.structure? reference
        let ⟨found, project⟩ ← interpreted.fields.lookup? interpretation.types name
        let whole ← Term.denote interpretation context term (.named reference)
        if h : found = type then some fun values ↦ h ▸ project (interpreted.project (whole values))
        else none
      | wholeType =>
        let ⟨found, project⟩ ← wholeType.field? interpretation.types name
        let whole ← Term.denote interpretation context term wholeType
        if h : found = type then some fun values ↦ h ▸ project (whole values) else none) := rfl

/-- A pair means the pair of the meanings of its components. -/
@[simp] theorem Term.denote_pair :
    Term.denote interpretation context (.pair fields first second)
      (.product typeFields firstType secondType) = (if fields = typeFields then do
        let firstValue ← Term.denote interpretation context first firstType
        let secondValue ← Term.denote interpretation context second secondType
        return fun values ↦ (firstValue values, secondValue values) else none) := rfl

/-- A morphism applied to an argument means the morphism at the argument. -/
@[simp] theorem Term.denote_applyMorphism :
    Term.denote interpretation context (.applyMorphism arrow argument) type = do
      let .morphism domain _ ← Term.type? interpretation context arrow | none
      let morphismValue ← Term.denote interpretation context arrow (.morphism domain type)
      let argumentValue ← Term.denote interpretation context argument domain
      return fun values ↦ ConcreteCategory.hom (morphismValue values) (argumentValue values) := rfl

/-- A call without arguments means the function itself. -/
@[simp] theorem Term.denote_call_nil :
    Term.denote interpretation context (.call function []) type = (do
      let functionType ← Term.type? interpretation context function
      let functionValue ← Term.denote interpretation context function functionType
      if h : functionType = type then some (h ▸ functionValue) else none) := rfl

/-- A call means the function or the morphism applied to its arguments. -/
@[simp] theorem Term.denote_call_cons :
    Term.denote interpretation context (.call function (first :: rest)) type = (do
      let functionType ← Term.type? interpretation context function
      let functionValue ← Term.denote interpretation context function functionType
      match functionType, functionValue with
      | .function domains codomain, functionValue =>
        if h : codomain = type then
          h ▸ Term.denoteApplied interpretation context (first :: rest) domains codomain
            functionValue
        else none
      | .morphism domain codomain, functionValue =>
        match rest with
        | [] => do
          let argumentValue ← Term.denote interpretation context first domain
          if h : codomain = type then
            some fun values ↦ h ▸ ConcreteCategory.hom (functionValue values) (argumentValue values)
          else none
        | _ :: _ => none
      | _, _ => none) := rfl

/-- A function means the function of its binders that its body means. -/
@[simp] theorem Term.denote_lambda :
    Term.denote interpretation context (.lambda binders term result) (.function domains codomain) =
      denoteBinders interpretation.types
        (fun extended codomain ↦ Term.denote interpretation extended term codomain) context binders
        domains codomain := rfl

/-- The morphism of a function means the morphism of the meaning of the function. -/
@[simp] theorem Term.denote_morphism :
    Term.denote interpretation context (.morphism function) (.morphism domain codomain) = do
      let functionValue ← Term.denote interpretation context function (.unary domain codomain)
      return fun values ↦ TypeCat.ofHom (functionValue values) := rfl

/-- A binding means its body at the meaning of the value it binds. -/
@[simp] theorem Term.denote_bind :
    Term.denote interpretation context (.bind name first second) type = do
      let valueType ← Term.type? interpretation context first
      let valueValue ← Term.denote interpretation context first valueType
      let bodyValue ← Term.denote interpretation ((name, valueType) :: context) second type
      return fun values ↦ bodyValue (valueValue values, values) := rfl

/-- A structure means the structure of the meanings of its fields. -/
@[simp] theorem Term.denote_construct_named :
    Term.denote interpretation context (.construct reference none members) (.named expected) =
      (if reference = expected then do
        let interpreted ← interpretation.structure? expected
        let fieldValues ← Term.denoteFields interpretation context members interpreted.fields
        return fun values ↦ interpreted.make (fieldValues values) else none) := rfl

/-- A bundled structure means the record of the meanings of its fields. -/
@[simp] theorem Term.denote_construct_recordCons :
    Term.denote interpretation context (.construct reference carrier members)
      (.recordCons name type record) = if interpretation.bundles.any fun bundle ↦
        decide (bundle.1 = reference ∧ bundle.2 = members.map (·.1)) then
      Term.denoteRecord interpretation context members (.recordCons name type record) else none :=
  by cases carrier <;> rfl

/-- A declaration of the theory means its value applied to its arguments. -/
@[simp] theorem Term.denote_global :
    Term.denote interpretation context (.global reference arguments) type = (do
      let ⟨globalType, value⟩ ← interpretation.globals.lookup reference
      match arguments with
      | [] => if h : globalType = type then some (h ▸ fun _ ↦ value) else none
      | _ :: _ =>
        match globalType, value with
        | .function domains codomain, value =>
          if h : codomain = type then
            h ▸ Term.denoteApplied interpretation context arguments domains codomain fun _ ↦ value
          else none
        | _, _ => none) := rfl

/-- A primitive means its meaning applied to its arguments. -/
@[simp] theorem Term.denote_primitive :
    Term.denote interpretation context (.primitive primitive arguments) type =
      (if primitive = .rationalLiteral then
        match arguments, type with
        | [.natural number], .rational =>
          some fun _ ↦ (Primitive.denote.{0} .rationalLiteral).down number
        | _, _ => none
      else do
        let inferred ← primitive.inferTypes? interpretation context arguments
        let ⟨domains, operation⟩ ← primitive.signature? interpretation inferred type
        Term.denoteApplied interpretation context arguments domains type fun _ ↦ operation) := rfl

/-- A function applied to no arguments means itself. -/
@[simp] theorem Term.denoteApplied_nil (f) :
    Term.denoteApplied interpretation context [] .nil codomain f = some f := rfl

/-- A function applied to arguments takes the first and then the rest. -/
@[simp] theorem Term.denoteApplied_cons (f) :
    Term.denoteApplied interpretation context (argument :: rest) (.cons domain restDomains)
      codomain f = (do
      let argumentValue ← Term.denote interpretation context argument domain
      Term.denoteApplied interpretation context rest restDomains codomain
        fun values ↦ f values (argumentValue values)) := rfl

/-- No elements mean the empty list. -/
@[simp] theorem Term.denoteElements_nil :
    Term.denoteElements interpretation context [] item = some fun _ ↦ [] := rfl

/-- Elements mean the meaning of the first before those of the rest. -/
@[simp] theorem Term.denoteElements_cons :
    Term.denoteElements interpretation context (first :: rest) item = do
      let firstValue ← Term.denote interpretation context first item
      let restValue ← Term.denoteElements interpretation context rest item
      return fun values ↦ firstValue values :: restValue values := rfl

/-- No fields mean the values of no fields. -/
@[simp] theorem Term.denoteFields_nil :
    Term.denoteFields interpretation context [] [] = some fun _ ↦ () := rfl

/-- Fields mean the meaning of the first, by its name, before those of the rest. -/
@[simp] theorem Term.denoteFields_cons :
    Term.denoteFields interpretation context ((name, first) :: members)
      ((declared, type) :: declaredFields) =
      (if name = declared then do
        let firstValue ← Term.denote interpretation context first type
        let restValue ← Term.denoteFields interpretation context members declaredFields
        return fun values ↦ (firstValue values, restValue values) else none) := rfl

/-- No fields mean the empty record. -/
@[simp] theorem Term.denoteRecord_nil :
    Term.denoteRecord interpretation context [] .recordNil = some fun _ ↦ () := rfl

/-- Fields mean the record of the first, by its name, before those of the rest. -/
@[simp] theorem Term.denoteRecord_cons :
    Term.denoteRecord interpretation context ((name, first) :: members)
      (.recordCons declared type record) = (if name = declared then do
        let firstValue ← Term.denote interpretation context first type
        let restValue ← Term.denoteRecord interpretation context members record
        return fun values ↦ (firstValue values, restValue values) else none) := rfl

/-- No binders mean the meaning of the body. -/
@[simp] theorem denoteBinders_nil (types : Types) (body) :
    denoteBinders types body context [] .nil codomain = body context codomain := rfl

/-- Binders bind the argument of the first by its pattern before the rest. -/
@[simp] theorem denoteBinders_cons (types : Types) (body) (binder : Binder) (rest : List Binder) :
    denoteBinders types body context (binder :: rest) (.cons domain restDomains) codomain =
      if binder.type.all (·.semantic? {} == some domain) then (do
        let ⟨extended, binding⟩ ← binder.pattern.extend? types domain context
        let restValue ← denoteBinders types body extended rest restDomains codomain
        return fun values argument ↦ restValue (binding (argument, values))) else none := rfl

end Translator.Core

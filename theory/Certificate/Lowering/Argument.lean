/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Lowering.Sound

import Batteries.Tactic.SeqFocus
import Certificate.Lowering.Scope

import all Translator.Target.Effect.Declaration
import all Translator.Target.Effect.Term

/-!
# Argument

The module proves that expressions that keep the meanings of the arguments of a term evaluate to
values that represent their meanings: the elements of an array, the arguments of a call of a
function that a value represents, and the properties of an object that hold the fields of a
structure or of a record.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- The expressions of the terms of a list that keep their meanings, given ambient environment
assumptions, keep them in an environment that represents a context. -/
theorem forall₂_keeps_of_forall₂_sound
    {lowering primitives globals names environment context values}
    (env : EnvAssumptions host representation lowering primitives globals names environment) :
    ∀ {terms : List Term} {expressions : List TypeScript.Expression},
    RepresentsContextOn host representation (fun n ↦ Term.mentionsAll n terms = true)
      environment context values →
    List.Forall₂ (Sound host representation lowering) terms expressions →
    Term.primitivesAll terms ⊆ primitives → Term.globalsAll terms ⊆ globals →
    Term.boundNamesAll terms ⊆ names →
    Effect.ownNamesEach (context.map (·.1)) terms →
    List.Forall₂ (Keeps host representation environment context values) terms expressions
  | [], [], _, .nil, _, _, _, _ => .nil
  | _ :: _, _ :: _, represented, .cons sound sounds, primitivesSub, globalsSub, namesSub, own => by
    simp only [Term.primitivesAll, Term.globalsAll, Term.boundNamesAll, List.append_subset]
      at primitivesSub globalsSub namesSub
    simp only [Effect.ownNamesEach, Bool.and_eq_true] at own
    exact .cons (sound _ _ _ _ primitivesSub.1 globalsSub.1 namesSub.1 env _ _
        (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentionsAll, h])
          represented) own.1)
      (forall₂_keeps_of_forall₂_sound env
        (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentionsAll, h])
          represented)
        sounds primitivesSub.2 globalsSub.2 namesSub.2 own.2)

/-- The values of the fields of a structure whose expressions keep their meanings keep them in an
environment that represents a context. -/
theorem forall₂_keeps_of_forall₂_sound_fields
    {lowering primitives globals names environment context values}
    (env : EnvAssumptions host representation lowering primitives globals names environment) :
    ∀ {fields : List (String × Term)} {properties : List TypeScript.Property},
    RepresentsContextOn host representation (fun n ↦ Term.mentionsFields n fields = true)
      environment context values →
    List.Forall₂ (fun field property ↦ ∃ expression, property = .mk none field.1 expression ∧
      Sound host representation lowering field.2 expression) fields properties →
    Term.primitivesFields fields ⊆ primitives → Term.globalsFields fields ⊆ globals →
    Term.boundNamesFields fields ⊆ names →
    Effect.ownNamesFields (context.map (·.1)) fields →
    List.Forall₂ (fun field property ↦ ∃ expression, property = .mk none field.1 expression ∧
      Keeps host representation environment context values field.2 expression) fields properties
  | [], [], _, .nil, _, _, _, _ => .nil
  | _ :: _, _ :: _, represented, .cons ⟨expression, equal, sound⟩ sounds, primitivesSub, globalsSub,
    namesSub, own => by
    simp only [Term.primitivesFields, Term.globalsFields, Term.boundNamesFields,
      List.append_subset] at primitivesSub globalsSub namesSub
    simp only [Effect.ownNamesFields, Bool.and_eq_true] at own
    exact .cons ⟨expression, equal,
        sound _ _ _ _ primitivesSub.1 globalsSub.1 namesSub.1 env _ _
          (representsContextOn_mono host representation
            (fun _ h ↦ by simp [Term.mentionsFields, h]) represented) own.1⟩
      (forall₂_keeps_of_forall₂_sound_fields env
        (representsContextOn_mono host representation
          (fun _ h ↦ by simp [Term.mentionsFields, h]) represented)
        sounds primitivesSub.2 globalsSub.2 namesSub.2
        (ownNamesFields_mono (List.subset_append_right _ _) own.2))

/-- The expressions that keep the meanings of the elements of a list evaluate to the elements of
an array that represents the list of their meanings. -/
theorem evaluatesAll_of_denoteElements {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types} {item : SemanticType} :
    ∀ {terms : List Term} {expressions : List TypeScript.Expression} {meaning},
    List.Forall₂ (Keeps host representation environment context values) terms expressions →
    Term.denoteElements interpretation context terms item = some meaning →
    ∃ elements, EvaluatesAll host environment expressions elements ∧
      List.Forall₂ (Represents host representation item) elements (meaning values)
  | [], [], _, .nil, denoted => by cases denoted; exact ⟨[], .nil, .nil⟩
  | _ :: _, _ :: _, _, .cons keeps keepsRest, denoted => by
    obtain ⟨first, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨rest, restDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    obtain ⟨value, evaluated, represents⟩ := keeps item first firstDenoted
    obtain ⟨elements, evaluatedAll, representsAll⟩ :=
      evaluatesAll_of_denoteElements keepsRest restDenoted
    exact ⟨value :: elements, .cons evaluated evaluatedAll, .cons represents representsAll⟩

/-- Expressions that evaluate to values are as many as the values. -/
theorem length_eq_of_evaluatesAll {environment : Environment} :
    ∀ {expressions : List TypeScript.Expression} {values : List Value},
    EvaluatesAll host environment expressions values → expressions.length = values.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ rest => congrArg (· + 1) (length_eq_of_evaluatesAll rest)

/-- The expressions that keep the meanings of the arguments of a function evaluate to values
with which a function that represents the function, called after arguments it has, gives a value
that represents the value of the function at the meanings of the arguments. -/
theorem calls_of_denoteApplied {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types} {function : Value} {trailing : Bool} :
    ∀ {terms : List Term} {expressions : List TypeScript.Expression}
      {domains : SemanticTypes} {codomain : SemanticType}
      {functionMeaning : context.Denotation interpretation.types →
        domains.Denotation interpretation.types (codomain.Denotation interpretation.types)}
      {meaning} {accumulated : List Value},
    List.Forall₂ (Keeps host representation environment context values) terms expressions →
    Term.denoteApplied interpretation context terms domains codomain functionMeaning =
      some meaning →
    RepresentsFunction host representation domains trailing function accumulated codomain
      (Represents host representation codomain) (functionMeaning values) →
    ∃ arguments, EvaluatesAll host environment expressions arguments ∧ ∀ this,
      ∃ result, Calls host function this (accumulated ++ arguments) result ∧
        Represents host representation codomain result (meaning values)
  | [], [], .nil, _, _, _, _, .nil, denoted, call => by
    cases denoted
    exact ⟨[], .nil, fun this ↦ by simpa using call this [] (.inr rfl)⟩
  | _ :: _, _ :: _, .cons domain restDomains, _, functionMeaning, _, accumulated,
    .cons keeps keepsRest, denoted, call => by
    obtain ⟨argumentMeaning, argumentDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨argument, evaluated, represents⟩ := keeps domain argumentMeaning argumentDenoted
    obtain ⟨arguments, evaluatedAll, calls⟩ :=
      calls_of_denoteApplied keepsRest denoted (call argument _ represents)
    exact ⟨argument :: arguments, .cons evaluated evaluatedAll,
      by simpa [List.append_assoc] using calls⟩
  | [], [], .cons _ _, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .nil, _, _, _, _, _, denoted, _ => by cases denoted

/-- The expressions that keep the meanings of the values of the fields of a structure evaluate to
the properties of an object that represent the values of the fields. -/
theorem evaluatesProperties_of_denoteFields {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types} :
    ∀ {fields : List (String × Term)} {properties : List TypeScript.Property} {declared : Context}
      {meaning},
    List.Forall₂ (fun field property ↦ ∃ expression, property = .mk none field.1 expression ∧
      Keeps host representation environment context values field.2 expression) fields
      properties →
    Term.denoteFields interpretation context fields declared = some meaning →
    ∃ evaluated, EvaluatesProperties host environment properties evaluated ∧
      RepresentsFields host representation evaluated declared (meaning values)
  | [], [], [], _, .nil, denoted => by cases denoted; exact ⟨[], .nil, trivial⟩
  | [], [], _ :: _, _, .nil, denoted => by cases denoted
  | (name, term) :: _, _ :: _, (field, type) :: declared, _,
    .cons ⟨expression, rfl, keeps⟩ keepsRest, denoted => by
    change (if name = field then (do
        let firstMeaning ← Term.denote interpretation context term type
        let restMeaning ← Term.denoteFields interpretation context _ declared
        return fun values ↦ (firstMeaning values, restMeaning values)) else none) =
      some _ at denoted
    split at denoted <;> [skip; cases denoted]
    rename_i same; subst same
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨restMeaning, restDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    obtain ⟨value, evaluated, represents⟩ := keeps type firstMeaning firstDenoted
    obtain ⟨rest, evaluatedRest, representsRest⟩ :=
      evaluatesProperties_of_denoteFields keepsRest restDenoted
    exact ⟨(name, value) :: rest, .cons evaluated evaluatedRest, rfl, represents, representsRest⟩
  | _ :: _, _ :: _, [], _, _, denoted => by cases denoted

/-- A literal object whose properties take distinct names holds every property of the list of its
properties. -/
theorem lookup_of_mem {name : String} {value : Value} :
    ∀ {properties : List (String × Value)}, (properties.map (·.1)).Nodup →
      (name, value) ∈ properties → properties.lookup name = some value
  | (first, firstValue) :: rest, distinct, member => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at distinct
    rcases List.mem_cons.mp member with same | inRest
    · cases same; simp [List.lookup]
    · have differ : name ≠ first := fun same ↦ distinct.1 ⟨(name, value), inRest, same⟩
      simp only [List.lookup, beq_eq_false_iff_ne.mpr differ]
      exact lookup_of_mem distinct.2 inRest

/-- A value that represents a product that names its fields or a record holds, as the property of
the name of a field, a value that represents the field. -/
theorem property_of_field? :
    ∀ {whole : SemanticType} {name : String} {found : SemanticType}
      {project : whole.Denotation interpretation.types → found.Denotation interpretation.types}
      {value : Value} {x : whole.Denotation interpretation.types},
    whole.field? interpretation.types name = some ⟨found, project⟩ →
    Represents host representation whole value x →
    ∃ field, host.Property value name field ∧
      Represents host representation found field (project x) := by
  intro whole name found project value x looked represents
  cases whole with
  | product fields _ _ =>
    cases fields with
    | none => cases looked
    | some names =>
      obtain ⟨_, _⟩ := names
      obtain ⟨_, _, firstHeld, secondHeld, firstRep, secondRep⟩ := represents
      simp only [SemanticType.field?] at looked
      split at looked
      · rename_i same; subst same; cases looked; exact ⟨_, firstHeld, firstRep⟩
      · split at looked <;> [skip; cases looked]
        rename_i same; subst same; cases looked; exact ⟨_, secondHeld, secondRep⟩
  | recordCons _ _ _ =>
    obtain ⟨⟨_, held, fieldRep⟩, restRep⟩ := represents
    simp only [SemanticType.field?] at looked
    split at looked
    · rename_i same; subst same; cases looked; exact ⟨_, held, fieldRep⟩
    · obtain ⟨⟨_, _⟩, innerLooked, equal⟩ := Option.map_eq_some_iff.mp looked
      cases equal; exact property_of_field? innerLooked restRep
  | _ => cases looked

/-- The expressions that keep the meanings of the values of the fields of a bundled structure
evaluate to properties of the names of the fields of its record, in order, such that every value
that holds them as its properties represents the record of their meanings. -/
theorem evaluatesProperties_of_denoteRecord {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types} :
    ∀ {fields : List (String × Term)} {properties : List TypeScript.Property}
      {record : SemanticType} {meaning},
    List.Forall₂ (fun field property ↦ ∃ expression, property = .mk none field.1 expression ∧
      Keeps host representation environment context values field.2 expression) fields
      properties →
    Term.denoteRecord interpretation context fields record = some meaning →
    ∃ evaluated, EvaluatesProperties host environment properties evaluated ∧
      evaluated.map (·.1) = fields.map (·.1) ∧
      ∀ object, (∀ entry ∈ evaluated, host.Property object entry.1 entry.2) →
        Represents host representation record object (meaning values) := by
  intro fields properties record meaning keeps denoted
  cases keeps with
  | nil =>
    cases record <;> cases denoted; exact ⟨[], .nil, rfl, fun _ _ ↦ trivial⟩
  | @cons pair _ _ _ head keepsRest =>
    cases record with
    | recordCons field type restRecord =>
      obtain ⟨expression, rfl, keep⟩ := head
      obtain ⟨name, term⟩ := pair
      change (if name = field then (do
          let firstMeaning ← Term.denote interpretation context term type
          let restMeaning ← Term.denoteRecord interpretation context _ restRecord
          return fun values ↦ (firstMeaning values, restMeaning values)) else none) =
        some _ at denoted
      split at denoted <;> [skip; cases denoted]
      rename_i same; subst same
      obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨restMeaning, restDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      cases denoted
      obtain ⟨value, evaluated, represents⟩ := keep type firstMeaning firstDenoted
      obtain ⟨rest, evaluatedRest, named, representsRest⟩ :=
        evaluatesProperties_of_denoteRecord keepsRest restDenoted
      refine ⟨(name, value) :: rest, .cons evaluated evaluatedRest, by simp [named], ?_⟩
      intro object holds
      exact ⟨⟨value, holds _ List.mem_cons_self, represents⟩,
        representsRest object fun entry member ↦ holds entry (List.mem_cons_of_mem _ member)⟩
    | _ => cases denoted

end Translator.Certificate

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Lowering -- shake: keep

import Certificate.Lowering.Argument

import all Translator.Target.Effect.Declaration

/-!
# Bundle

The module proves that the primitive constructor that the translator writes for a bundled structure
represents the structure: the value that its declaration gives, called on a literal object of a
property for every field of the structure, gives a value that holds every property of the object,
so that a constructor of a bundled structure that evaluates to it meets the representation of the
bundled structure that the lowering takes as a hypothesis.

## Implementation Notes

The primitive constructor reads {lit}`pipe` and the brand from the module of its root, which the
model gives as values of the environment of the module or of the host, so the theorem takes as a
hypothesis that {lit}`pipe` evaluates to a value and the brand to a string that names no field, and
that no field takes the name {lit}`pipe`, as the object that the constructor gives holds
{lit}`pipe` and the brand after the fields. The model gives the function {lit}`pipe` of a root no
value, as it reads {lit}`this` and {lit}`arguments`, so the theorem holds at any value of
{lit}`pipe`.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable (host : Host)

/-- Tells whether a value is the primitive constructor that the translator writes for a bundled
structure of the names of its fields: the closure of the parameter {lit}`fields` over an
environment that gives the object of the fields, of {lit}`pipe`, and of the brand, where, after any
object of the fields, {lit}`pipe` evaluates to a value and the brand to a string, and neither the
string nor {lit}`pipe` names a field. -/
def Primitive (function : Value) (names : List String) : Prop :=
  ∃ environment type pipe brand key,
    function = .closure environment [.mk (.identifier "fields") type]
      (.expression (Effect.bundleObjectOf names pipe brand)) ∧
    "pipe" ∉ names ∧ key ∉ names ∧
    ∀ object, (∃ value, Evaluates host (("fields", object) :: environment) pipe value) ∧
      Evaluates host (("fields", object) :: environment) brand (.string key)

/-- Tells whether the constructor that the lowering calls on the object of the fields of a bundled
structure of the names of its fields evaluates in an environment to the value that the declaration
of its primitive constructor that the translator writes gives in an environment of its module, where
{lit}`pipe` evaluates to a value and the brand to a string that names no field. -/
def DeclaresPrimitive (lowering : Effect.TermContext) (environment : Environment)
    (reference : Reference) (names : List String) : Prop :=
  ∀ constructor, Effect.lowerBody lowering (.construct reference none []) =
      .ok (.expression (.call constructor [.object []])) →
    ∃ (context : Effect.Context) (root : Root) (typeParameters : List (TypeParameter Argument))
      (fields : List (Field TypeTerm)) (declaring : Environment) (function pipe : Value)
      (key : String), fields.map (·.name) = names ∧ key ∉ names ∧
      Evaluates host environment constructor function ∧
      Declares host declaring (Effect.primitiveOf context reference root typeParameters fields)
        function ∧
      Evaluates host declaring (Effect.rootMembersOf context reference root).1 pipe ∧
      Evaluates host declaring (Effect.rootMembersOf context reference root).2 (.string key)

/-- The properties that read every field of an object from the property of its name of the object
of {lit}`fields`, before properties of given values, evaluate to the fields and then those values,
where the object holds every field. -/
private theorem evaluatesProperties_fields {environment : Environment}
    {object : List (String × Value)} (looked : environment.lookup "fields" = some (.object object))
    {rest : List TypeScript.Property} {restValues : List (String × Value)}
    (evaluatedRest : EvaluatesProperties host environment rest restValues) :
    ∀ {values : List (String × Value)}, (∀ entry ∈ values, object.lookup entry.1 = some entry.2) →
      EvaluatesProperties host environment
        ((values.map (·.1)).map (fun name ↦ .mk none name (.member (.identifier "fields") name)) ++
          rest) (values ++ restValues)
  | [], _ => evaluatedRest
  | (_, _) :: _, held =>
    .cons (.member (.identifier looked) (held _ List.mem_cons_self))
      (evaluatesProperties_fields looked evaluatedRest fun entry member ↦
        held entry (List.mem_cons_of_mem _ member))

/-- The primitive constructor that the translator writes for a bundled structure of distinct names
of its fields gives, called on a literal object of a property for every name in order at any value
of {lit}`this`, a value that holds every property of the object. -/
private theorem calls_of_primitive {function : Value} {names : List String}
    (primitive : Primitive host function names) (distinct : names.Nodup)
    {values : List (String × Value)} (named : values.map (·.1) = names) (this : Value) :
    ∃ result, Calls host function this [.object values.reverse] result ∧
      ∀ entry ∈ values, host.Property result entry.1 entry.2 := by
  obtain ⟨environment, type, pipe, brand, key, rfl, pipeAbsent, keyAbsent, evaluated⟩ := primitive
  obtain ⟨⟨pipeValue, pipeEvaluated⟩, brandEvaluated⟩ := evaluated (.object values.reverse)
  have distinctValues : (values.reverse.map (·.1)).Nodup := by
    rw [List.map_reverse, named]; exact List.nodup_reverse.mpr distinct
  have held : ∀ entry ∈ values, values.reverse.lookup entry.1 = some entry.2 :=
    fun entry member ↦ lookup_of_mem distinctValues (List.mem_reverse.mpr member)
  refine ⟨.object (values ++ [("pipe", pipeValue), (key, .string key)]).reverse,
    .closure (bound := [("fields", .object values.reverse)]) (by simp [bindParameters?, bind?])
      (.expression (.object ?_)), fun entry member ↦ ?_⟩
  · rw [← named]
    exact evaluatesProperties_fields host (by simp [List.lookup])
      (.cons pipeEvaluated (.computed brandEvaluated brandEvaluated .nil)) held
  · have named' : entry.1 ∈ names := named ▸ List.mem_map_of_mem member
    have := held entry member
    change List.lookup _ _ = _
    grind [List.lookup]

/-- A name of at least six characters other than {lit}`fields` gives a name other than
{lit}`fields` after any other name. -/
private theorem append_ne_fields {first second : String} (long : 6 ≤ second.length)
    (differ : second ≠ "fields") : first ++ second ≠ "fields" := fun same ↦ by
  have length := congrArg String.length same
  rw [String.length_append, show "fields".length = 6 by decide] at length
  exact differ (by simpa [String.length_eq_zero_iff.mp (by omega : first.length = 0)] using same)

/-- Neither the {lit}`pipe` member nor the brand of a root is named {lit}`fields`. -/
private theorem rootMember_cons_fields {environment : Environment} {object value : Value}
    {expression : TypeScript.Expression}
    (form : (∃ name, name ≠ "fields" ∧ expression = .identifier name) ∨
      ∃ symbol, expression = .symbol symbol)
    (eval : Evaluates host environment expression value) :
    Evaluates host (("fields", object) :: environment) expression value := by
  rcases form with ⟨name, neFields, rfl⟩ | ⟨symbol, rfl⟩ <;> cases eval
  exacts [.identifier (by simp [List.lookup, beq_eq_false_iff_ne.mpr neFields, *]), .symbol]

/-- The declaration of the primitive constructor of a bundled structure that the translator writes
gives the primitive constructor of the names of the fields of the structure, whether the structure
is its own root or applies another root, where {lit}`pipe` evaluates to a value and the brand to a
string that names no field, and {lit}`pipe` names no field. -/
theorem primitive_of_declares {context : Effect.Context} {reference : Reference} {root : Root}
    {typeParameters : List (TypeParameter Argument)} {fields : List (Field TypeTerm)}
    {environment : Environment} {function pipeValue : Value} {key : String}
    (declared : Declares host environment
      (Effect.primitiveOf context reference root typeParameters fields) function)
    (pipeAbsent : "pipe" ∉ fields.map (·.name)) (keyAbsent : key ∉ fields.map (·.name))
    (piped : Evaluates host environment (Effect.rootMembersOf context reference root).1 pipeValue)
    (branded : Evaluates host environment (Effect.rootMembersOf context reference root).2
      (.string key)) :
    Primitive host function (fields.map (·.name)) := by
  have neFields : ∀ r : Reference,
      Effect.pipeNameOf r ≠ "fields" ∧ Effect.typeIdNameOf r ≠ "fields" := fun r ↦ by
    refine ⟨?_, ?_⟩ <;> simp only [Effect.pipeNameOf, Effect.typeIdNameOf] <;>
      split <;> first | decide | exact append_ne_fields (by decide) (by decide)
  have memberForm : ∀ member, member ≠ "fields" → ∀ r : Reference,
      (∃ name, name ≠ "fields" ∧
        Effect.theoryMemberOf context.theory context.mainModule r member = .identifier name) ∨
      ∃ symbol,
        Effect.theoryMemberOf context.theory context.mainModule r member = .symbol symbol := by
    intro member neF r; unfold Effect.theoryMemberOf
    split
    exacts [.inl ⟨member, neF, rfl⟩, .inr ⟨_, rfl⟩]
  unfold Effect.primitiveOf Effect.fieldsArrow at declared
  rcases declared with ⟨⟨⟩⟩
  refine ⟨_, _, _, _, key, rfl, pipeAbsent, keyAbsent, fun object ↦ ?_⟩
  cases root with
  | own _ _ =>
    exact ⟨⟨pipeValue, rootMember_cons_fields host (.inl ⟨_, (neFields reference).1, rfl⟩) piped⟩,
      rootMember_cons_fields host (.inl ⟨_, (neFields reference).2, rfl⟩) branded⟩
  | label label _ =>
    exact ⟨⟨pipeValue, rootMember_cons_fields host (memberForm _ (neFields label).1 label) piped⟩,
      rootMember_cons_fields host (memberForm _ (neFields label).2 label) branded⟩

/-- A bundled structure of names of its fields other than {lit}`pipe` is represented in an
environment where the constructor that the lowering calls on the object of its fields evaluates to
the value that the declaration of its primitive constructor that the translator writes gives. -/
theorem bundle_of_declaresPrimitive {lowering : Effect.TermContext} {environment : Environment}
    {reference : Reference} {names : List String} (pipeAbsent : "pipe" ∉ names)
    (declared : DeclaresPrimitive host lowering environment reference names) :
    Bundle host lowering environment reference names := fun constructor lowered ↦ by
  obtain ⟨_, _, _, _, _, function, _, _, rfl, keyAbsent, evaluated, declares, piped, branded⟩ :=
    declared constructor lowered
  exact ⟨function, evaluated, fun _ named distinct this ↦ calls_of_primitive host
    (primitive_of_declares host declares pipeAbsent keyAbsent piped branded) distinct named this⟩

end Translator.Certificate

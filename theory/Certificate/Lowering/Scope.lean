/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Lowering.Sound

import Batteries.Tactic.SeqFocus

import all Translator.Target.Effect.Declaration
import all Translator.Target.Effect.Term

/-!
# Scope

The module proves how the names that the binders of a term bind of their own grow with a scope, and
how a context that an environment represents and the assumptions held of an environment carry over
to an environment extended by bindings and masked by the constants of a block.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- The same names before a list and before a larger list give a larger list. -/
private theorem append_subset_append {front s₁ s₂ : List String} (sub : s₁ ⊆ s₂) :
    front ++ s₁ ⊆ front ++ s₂ :=
  List.append_subset.mpr
    ⟨List.subset_append_left _ _, List.Subset.trans sub (List.subset_append_right _ _)⟩

mutual

/-- A larger scope imposes a stronger {name}`Effect.ownNames` condition. -/
theorem ownNames_mono : ∀ {term : Term} {s₁ s₂ : List String},
    s₁ ⊆ s₂ → Effect.ownNames s₂ term → Effect.ownNames s₁ term
  | .bound _, _, _, _, _ | .sample _, _, _, _, _ | .natural _, _, _, _, _ | .number _, _, _, _, _
  | .character _, _, _, _, _ | .text _, _, _, _, _ | .unit, _, _, _, _
  | .numeral .., _, _, _, _ => rfl
  | .array ts, _, _, sub, h | .global _ ts, _, _, sub, h => ownNamesAll_mono sub h
  | .primitive _ ts, _, _, sub, h => by
    simp only [Effect.ownNames] at h ⊢
    split at h
    · simpa [*] using ownNamesEach_mono sub h
    · simpa [*] using ownNamesAll_mono sub h
  | .element t _, _, _, sub, h | .field t _, _, _, sub, h | .morphism t, _, _, sub, h
  | .functorMap _ t, _, _, sub, h => ownNames_mono (term := t) sub h
  | .pair _ a b, _, _, sub, h | .applyMorphism a b, _, _, sub, h => by
    simp only [Effect.ownNames, Bool.and_eq_true] at h ⊢
    exact ⟨ownNames_mono sub h.1, ownNames_mono (append_subset_append sub) h.2⟩
  | .call f args, _, _, sub, h => by
    simp only [Effect.ownNames, Bool.and_eq_true] at h ⊢
    exact ⟨ownNames_mono sub h.1, ownNamesAll_mono (append_subset_append sub) h.2⟩
  | .lambda binders body _, _, _, sub, h => by
    simp only [Effect.ownNames, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ownNames_mono (fun x hx ↦ (List.mem_append.mp hx).elim
      (List.mem_append_left _) (fun m ↦ List.mem_append_right _ (sub m))) h.2⟩
  | .bind name value body, _, _, sub, h => by
    simp only [Effect.ownNames, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h ⊢
    exact ⟨⟨fun m ↦ h.1.1 (append_subset_append sub m), ownNames_mono sub h.1.2⟩,
      ownNames_mono (List.cons_subset_cons name (append_subset_append sub)) h.2⟩
  | .construct _ _ fields, _, _, sub, h => ownNamesFields_mono sub h

/-- A larger scope imposes a stronger {name}`Effect.ownNamesAll` condition. -/
theorem ownNamesAll_mono : ∀ {terms : List Term} {s₁ s₂ : List String},
    s₁ ⊆ s₂ → Effect.ownNamesAll s₂ terms → Effect.ownNamesAll s₁ terms
  | [], _, _, _, _ => rfl
  | _ :: _, _, _, sub, h => by
    simp only [Effect.ownNamesAll, Bool.and_eq_true] at h ⊢
    exact ⟨ownNames_mono sub h.1, ownNamesAll_mono (append_subset_append sub) h.2⟩

/-- A larger scope imposes a stronger {name}`Effect.ownNamesEach` condition. -/
theorem ownNamesEach_mono : ∀ {terms : List Term} {s₁ s₂ : List String},
    s₁ ⊆ s₂ → Effect.ownNamesEach s₂ terms → Effect.ownNamesEach s₁ terms
  | [], _, _, _, _ => rfl
  | _ :: _, _, _, sub, h => by
    simp only [Effect.ownNamesEach, Bool.and_eq_true] at h ⊢
    exact ⟨ownNames_mono sub h.1, ownNamesEach_mono sub h.2⟩

/-- A larger scope imposes a stronger {name}`Effect.ownNamesFields` condition. -/
theorem ownNamesFields_mono : ∀ {fields : List (String × Term)} {s₁ s₂ : List String},
    s₁ ⊆ s₂ → Effect.ownNamesFields s₂ fields → Effect.ownNamesFields s₁ fields
  | [], _, _, _, _ => rfl
  | (_, _) :: _, _, _, sub, h => by
    simp only [Effect.ownNamesFields, Bool.and_eq_true] at h ⊢
    exact ⟨ownNames_mono sub h.1, ownNamesFields_mono (append_subset_append sub) h.2⟩
end

/-- Terms that bind names of their own, each apart from those before it, bind names of their own,
each in a block of its own. -/
theorem ownNamesEach_of_ownNamesAll : ∀ {terms : List Term} {scope : List String},
    Effect.ownNamesAll scope terms → Effect.ownNamesEach scope terms
  | [], _, _ => rfl
  | _ :: _, _, h => by
    simp only [Effect.ownNamesAll, Effect.ownNamesEach, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ownNamesEach_of_ownNamesAll (ownNamesAll_mono (List.subset_append_right _ _) h.2)⟩

/-- The arguments of a primitive whose binders bind names of their own bind names of their own,
each in a block of its own. -/
theorem ownNamesEach_of_primitive {scope : List String} {primitive : Primitive}
    {terms : List Term} (own : Effect.ownNames scope (.primitive primitive terms)) :
    Effect.ownNamesEach scope terms := by
  simp only [Effect.ownNames] at own
  split at own
  · exact own
  · exact ownNamesEach_of_ownNamesAll own

/-- A scope imposes no stronger condition than the same scope after names before it. -/
theorem ownNames_append {front scope : List String} {term : Term} :
    Effect.ownNames (front ++ scope) term → Effect.ownNames scope term :=
  ownNames_mono (List.subset_append_right _ _)

/-- An expression that keeps the meaning of a term is a body that keeps it in every place. -/
theorem lowers_expression {lowering : Effect.TermContext} {block : Bool} {term : Term}
    {expression : TypeScript.Expression}
    (sound : Sound host representation lowering term expression) :
    Lowers host representation lowering block term (.expression expression) :=
  ⟨fun _ ↦ ⟨_, rfl⟩, fun _ declared ↦ (nomatch declared), sound⟩

/-- A body that keeps the meaning of a term in the place of an expression is an expression that
keeps it. -/
theorem expression_of_lowers {lowering : Effect.TermContext} {term : Term} {body : TypeScript.Body}
    (lowers : Lowers host representation lowering false term body) :
    ∃ expression, body = .expression expression ∧
      Sound host representation lowering term expression := by
  obtain ⟨shape, -, sound⟩ := lowers
  obtain ⟨expression, rfl⟩ := shape rfl
  exact ⟨expression, rfl, sound⟩

/-- Proves that a subterm of a term applies, names, binds, or mentions no more than the term. -/
macro "subterm" : tactic => `(tactic| (intro _ _; simp_all [Term.primitives, Term.primitivesAll,
  Term.primitivesFields, Term.globals, Term.globalsAll, Term.globalsFields, Term.boundNames,
  Term.boundNamesAll, Term.boundNamesFields, Term.mentions, Term.mentionsAll, Term.mentionsFields]))

/-- An environment that represents the variables of a context that a term mentions represents those
that a subterm of the term mentions. -/
theorem RepresentsContextOn.sub {host : Host} {representation : Representation interpretation}
    {p q : String → Prop} {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types}
    (represented : RepresentsContextOn host representation p environment context values)
    (sub : ∀ name, q name → p name := by subterm) :
    RepresentsContextOn host representation q environment context values :=
  fun name type value needed ↦ represented name type value (sub name needed)

/-- Every environment represents the context without variables. -/
theorem representsContext_nil {environment : Environment} :
    RepresentsContext host representation environment [] () :=
  fun _ _ _ _ looked ↦ by cases looked

/-- An environment that binds a name to a value that represents a value represents the context
that binds the name to the value after a context that the environment represents. -/
theorem representsContext_cons {needed : String → Prop} {environment : Environment}
    {context : Context} {values : context.Denotation interpretation.types} {name : String}
    {type : SemanticType} {value : Value} {x : type.Denotation interpretation.types}
    (represented : RepresentsContextOn host representation needed environment context values)
    (represents : Represents host representation type value x) :
    RepresentsContextOn host representation needed ((name, value) :: environment)
      ((name, type) :: context) (x, values) := by
  intro found foundType get hNeeded looked
  by_cases same : name = found
  · subst same
    simp only [Context.lookup?, ite_true, Option.some.injEq] at looked
    cases looked; exact ⟨value, by simp, represents⟩
  · simp only [Context.lookup?, same, ite_false, Option.map_eq_some_iff] at looked
    obtain ⟨⟨innerType, inner⟩, innerLooked, equal⟩ := looked
    cases equal
    obtain ⟨bound, boundLooked, boundRepresents⟩ :=
      represented found innerType inner hNeeded innerLooked
    exact ⟨bound, by simp [List.lookup, boundLooked, beq_eq_false_iff_ne.mpr (Ne.symm same)],
      boundRepresents⟩

/-- An environment that extends another by names other than a name binds the name as the other
does. -/
theorem lookup_append_of_absent {name : String} {environment : Environment} :
    ∀ {scope : Environment}, (∀ entry ∈ scope, entry.1 ≠ name) →
      (scope ++ environment).lookup name = environment.lookup name
  | [], _ => rfl
  | (key, value) :: _, absent => by
    have differ : key ≠ name := absent (key, value) List.mem_cons_self
    simp only [List.cons_append, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm differ)]
    exact lookup_append_of_absent fun entry member ↦ absent entry (List.mem_cons_of_mem _ member)

/-- Masking no names leaves an environment unchanged. -/
theorem mask_nil (environment : Environment) : mask [] environment = environment := by
  simp [mask]

/-- Masking an appended environment masks both parts. -/
private theorem mask_append (blocked : List String) (first second : Environment) :
    mask blocked (first ++ second) = mask blocked first ++ mask blocked second :=
  List.filter_append first second

/-- Masking twice masks the union of both name lists. -/
private theorem mask_mask (first second : List String) (environment : Environment) :
    mask first (mask second environment) = mask (first ++ second) environment := by
  simp only [mask, List.filter_filter]
  congr 1; funext entry; simp

/-- Looking up a name outside a dead-zone mask agrees with looking it up in the unmasked
environment. -/
theorem lookup_mask_of_absent {blocked : List String} {name : String} (absent : name ∉ blocked) :
    ∀ {environment : Environment}, (mask blocked environment).lookup name = environment.lookup name
  | [] => rfl
  | (key, value) :: rest => by
    simp only [mask, List.filter_cons]
    by_cases h : key ∈ blocked
    · have hne : (name == key) = false := beq_eq_false_iff_ne.mpr fun same ↦ absent (same ▸ h)
      simp only [List.contains_iff_mem.mpr h, Bool.not_true, List.lookup, hne]
      exact lookup_mask_of_absent absent
    · have hc : blocked.contains key = false :=
        Bool.eq_false_iff.mpr fun hm ↦ h (List.contains_iff_mem.mp hm)
      simp only [hc, Bool.not_false, ↓reduceIte, List.lookup]
      split <;> [rfl; exact lookup_mask_of_absent absent]

/-- Masking names absent from a context preserves {name}`RepresentsContextOn`. -/
theorem representsContext_mask {needed : String → Prop} {environment : Environment}
    {context : Context} {values : context.Denotation interpretation.types} {blocked : List String}
    (represented : RepresentsContextOn host representation needed environment context values)
    (disjoint : ∀ name ∈ blocked, name ∉ context.map (·.1)) :
    RepresentsContextOn host representation needed (mask blocked environment) context values := by
  intro name type get hNeeded looked
  have inCtx : name ∈ context.map (·.1) := by
    clear represented disjoint values hNeeded
    induction context with
    | nil => cases looked
    | cons head tail ih =>
      obtain ⟨bound, _⟩ := head
      by_cases same : bound = name
      · subst same; exact List.mem_cons_self
      · simp only [Context.lookup?, same, ite_false, Option.map_eq_some_iff] at looked
        obtain ⟨⟨_, inner⟩, innerLooked, equal⟩ := looked
        cases equal; exact List.mem_cons_of_mem _ (ih inner innerLooked)
  obtain ⟨bound, boundLooked, boundRep⟩ := represented name type get hNeeded looked
  exact ⟨bound, (lookup_mask_of_absent fun h ↦ disjoint name h inCtx).trans boundLooked, boundRep⟩

/-- The assumptions of a term hold of every subterm of the term. -/
theorem EnvAssumptions.sub {host : Host} {representation : Representation interpretation}
    {lowering : Effect.TermContext} {primitives primitives' : List Primitive}
    {globals globals' : List (Reference × Option ℕ)} {names names' : List String}
    {environment : Environment}
    (env : EnvAssumptions host representation lowering primitives globals names environment)
    (primitivesSub : primitives' ⊆ primitives := by subterm)
    (globalsSub : globals' ⊆ globals := by subterm) (namesSub : names' ⊆ names := by subterm) :
    EnvAssumptions host representation lowering primitives' globals' names' environment :=
  ⟨fun primitive member ↦ env.assumed primitive (primitivesSub member),
    fun scope blocked inside hb ↦ (env.declared scope blocked (fun entry member ↦
      namesSub (inside entry member)) fun name member ↦ namesSub (hb name member)).imp
      (fun named global member ↦ named global (globalsSub member)) id⟩

/-- An environment that meets assumptions represents their declarations. -/
theorem EnvAssumptions.declarations {lowering primitives globals names environment}
    (env : EnvAssumptions host representation lowering primitives globals names environment) :
    Declarations host representation lowering globals environment := by
  simpa [mask_nil] using env.declared [] [] (by simp) (by simp)

/-- Extending an environment by bindings of names of a list keeps the assumptions over the list. -/
theorem EnvAssumptions.extend {lowering primitives globals names environment}
    (env : EnvAssumptions host representation lowering primitives globals names environment)
    {extra : Environment} (inNames : ∀ entry ∈ extra, entry.1 ∈ names) :
    EnvAssumptions host representation lowering primitives globals names (extra ++ environment) :=
  ⟨env.assumed, fun scope blocked inside hb ↦ by
    rw [mask_append, ← List.append_assoc]
    exact env.declared _ blocked (fun entry member ↦ (List.mem_append.mp member).elim
      (inside entry) fun hm ↦ inNames entry (List.mem_of_mem_filter hm)) hb⟩

/-- Masking names of a list keeps the assumptions over the list. -/
theorem EnvAssumptions.maskEnv {lowering primitives globals names environment}
    (env : EnvAssumptions host representation lowering primitives globals names environment)
    {blocked : List String} (inNames : ∀ b ∈ blocked, b ∈ names) :
    EnvAssumptions host representation lowering primitives globals names
      (mask blocked environment) :=
  ⟨env.assumed, fun scope b inside hb ↦ by
    simpa [mask_mask] using env.declared scope _ inside fun x mx ↦
      (List.mem_append.mp mx).elim (hb x) (inNames x)⟩

end Translator.Certificate

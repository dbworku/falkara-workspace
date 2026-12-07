/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Lowering.Sound

import Batteries.Tactic.SeqFocus
import Certificate.Lowering.Body
import Certificate.Lowering.Scope

import all Translator.Target.Effect.Declaration
import all Translator.Target.Effect.Term

/-!
# Binder

The module proves that the lowering of the binders of a function binds the values of its arguments
to values that represent them, so that the arrow function that the lowering gives a function of
patterns without names of fields represents the function wherever its body keeps the meaning of
the term of the function.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- A pattern without names of fields binds a value that represents a value to names whose
environment, after one that represents a context, represents the context that the pattern
extends it to, at the values that the pattern binds. -/
theorem bind?_of_extend? {needed : String → Prop} :
    ∀ {pattern : Pattern} {binding : TypeScript.Binding} {type : SemanticType} {context : Context}
      {extended : Context}
      {bindValues : type.Denotation interpretation.types × context.Denotation interpretation.types →
        extended.Denotation interpretation.types}
      {environment : Environment} {value : Value} {x : type.Denotation interpretation.types}
      {values : context.Denotation interpretation.types},
    pattern.covered → Effect.bindingOf pattern = .ok binding →
    pattern.extend? interpretation.types type context = some ⟨extended, bindValues⟩ →
    Represents host representation type value x →
    RepresentsContextOn host representation needed environment context values →
    ∃ bound, bind? binding value = some bound ∧
      (∀ entry ∈ bound, entry.1 ∈ pattern.names) ∧
      RepresentsContextOn host representation needed (bound ++ environment) extended
        (bindValues (x, values))
  | .name name, _, _, _, _, _, _, _, _, _, _, bound, extended, represents, represented => by
    simp only [Effect.bindingOf, pure, Except.pure, Except.ok.injEq] at bound
    subst bound
    simp only [Pattern.extend?, Option.some.injEq] at extended
    cases extended
    exact ⟨[(name, _)], rfl, by simp [Pattern.names],
      representsContext_cons host representation represented represents⟩
  | .unit, _, _, _, _, _, _, _, _, _, _, bound, _, _, _ => by cases bound
  | .pair none first second, _, type, _, _, _, _, _, _, _, covered, bound, extended, represents,
    represented => by
    simp only [Pattern.covered, Bool.and_eq_true] at covered
    simp only [Effect.bindingOf, except_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at bound
    obtain ⟨firstBinding, firstBound, secondBinding, secondBound, rfl⟩ := bound
    cases type with
    | product typeFields firstType secondType =>
      cases typeFields with
      | some _ => simp [Pattern.extend?] at extended
      | none =>
      obtain ⟨⟨inner, bindFirst⟩, firstExtended, extended⟩ := Option.bind_eq_some_iff.mp extended
      obtain ⟨⟨outer, bindSecond⟩, secondExtended, extended⟩ :=
        Option.bind_eq_some_iff.mp extended
      cases extended
      obtain ⟨firstValue, secondValue, rfl, firstRepresents, secondRepresents⟩ := represents
      obtain ⟨firstNames, firstBinds, firstNamed, firstRepresented⟩ :=
        bind?_of_extend? covered.1 firstBound firstExtended firstRepresents represented
      obtain ⟨secondNames, secondBinds, secondNamed, secondRepresented⟩ :=
        bind?_of_extend? covered.2 secondBound secondExtended secondRepresents firstRepresented
      refine ⟨secondNames ++ firstNames, ?_, ?_,
        by simpa [List.append_assoc] using secondRepresented⟩
      · simp [bind?, bindElements?, firstBinds, secondBinds]
      · intro entry member
        simp only [Pattern.names, List.mem_append] at member ⊢
        exact member.elim (fun named ↦ .inr (secondNamed entry named))
          (fun named ↦ .inl (firstNamed entry named))
    | _ => nomatch extended
  | .pair (some _) _ _, _, _, _, _, _, _, _, _, _, covered, _, _, _, _ => by
    simp [Pattern.covered] at covered

/-- The lowering of the binders of a function succeeds only where every pattern lowers to the
binding of its parameter. -/
theorem lowerBinders_eq {typeContext : Effect.Context} :
    ∀ {binders : List Binder} {parameters : List TypeScript.Parameter},
    Effect.lowerBinders typeContext binders = .ok parameters →
    List.Forall₂ (fun binder parameter ↦ ∃ binding type,
      Effect.bindingOf binder.pattern = .ok binding ∧ parameter = .mk binding type) binders
      parameters
  | [], _, lowered => by
    simp only [Effect.lowerBinders, pure, Except.pure, Except.ok.injEq] at lowered
    subst lowered; exact .nil
  | binder :: rest, _, lowered => by
    simp only [Effect.lowerBinders] at lowered
    split at lowered
    · cases lowered
    simp only [except_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at lowered
    obtain ⟨binding, bound, parameters, loweredRest, rfl⟩ := lowered
    exact .cons ⟨binding, _, bound, rfl⟩ (lowerBinders_eq loweredRest)

/-- The lowering of a function without readers lowers its binders (or takes no parameter for a
single binder of the one value of the type of one value) and gives an arrow function whose body
gives what the expression of the lowered body evaluates to. -/
theorem lowerBody_lambda {lowering : Effect.TermContext} (readers : lowering.readers = [])
    {binders : List Binder} {term : Term} {resultType : Option TypeTerm} {result : TypeScript.Body}
    (lowered : Effect.lowerBody lowering (.lambda binders term resultType) = .ok result) :
    ∃ parameters inner arrowBody returnType,
      ((∃ annotation, binders = [⟨.unit, annotation⟩] ∧ parameters = []) ∨
        List.Forall₂ (fun binder parameter ↦ ∃ binding type,
          Effect.bindingOf binder.pattern = .ok binding ∧ parameter = .mk binding type)
          binders parameters) ∧
      Effect.lowerBody lowering term = .ok inner ∧
      result = .expression (.arrow [] parameters .inline returnType arrowBody) ∧
      (∀ environment value, Evaluates host environment (Effect.expressionOf inner) value →
        EvaluatesBody host environment arrowBody value) := by
  simp only [Effect.lowerBody, filter_readers readers] at lowered
  split at lowered
  all_goals simp only [except_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at lowered
  · obtain ⟨_, rfl, inner, loweredTerm, rfl⟩ := lowered
    exact ⟨[], inner, _, _, .inl ⟨_, rfl, rfl⟩, loweredTerm, rfl,
      fun _ _ ↦ evaluatesBody_of_evaluates host⟩
  · obtain ⟨parameters, loweredBinders, inner, loweredTerm, rfl⟩ := lowered
    exact ⟨parameters, inner, _, _, .inr (lowerBinders_eq loweredBinders), loweredTerm, rfl,
      fun _ _ ↦ evaluatesBody_of_evaluates host⟩

/-- Every name bound by {name}`Pattern.extend?` lies in {name}`Pattern.names` or the original
context. -/
private theorem extend?_names_subset {types : Types} :
    ∀ {pattern : Pattern} {type : SemanticType} {context extended : Context} {f},
    pattern.extend? types type context = some ⟨extended, f⟩ →
    ∀ x ∈ extended.map (·.1), x ∈ pattern.names ∨ x ∈ context.map (·.1)
  | .name bound, _, _, _, _, h, x, hx => by
    simp only [Pattern.extend?, Option.some.injEq] at h; cases h
    simpa [Pattern.names] using hx
  | .pair fields first second, type, context, _, _, h, x, hx => by
    cases type with
    | product tf ft st =>
      simp only [Pattern.extend?, bind, Option.bind] at h
      split at h <;> [skip; cases h]
      cases hf : first.extend? types ft context with
      | none => simp [hf] at h
      | some inner =>
        simp only [hf] at h
        cases hs : second.extend? types st inner.1 with
        | none => simp [hs] at h
        | some outer =>
          simp only [hs, pure, Option.some.injEq] at h; cases h
          rcases extend?_names_subset hs x hx with h2 | hi
          · exact .inl (List.mem_append_right _ h2)
          · exact (extend?_names_subset hf x hi).imp (List.mem_append_left _) id
    | _ => cases h
  | .unit, type, _, _, _, h, _, hx => by
    cases type <;> cases h
    exact .inr hx

/-- A closure whose parameters lower from binders of a function represents the denotation of those
binders over a sound body, after any prefix of parameters already bound. -/
theorem representsFunction_of_binders {lowering : Effect.TermContext}
    {primitives : List Primitive} {globals : List (Reference × Option ℕ)} {names : List String}
    {captured : Environment} {allParameters : List TypeScript.Parameter}
    {arrowBody : TypeScript.Body} {term : Term} {inner : TypeScript.Body}
    (sound : Sound host representation lowering term (Effect.expressionOf inner))
    (evaluatesBody : ∀ environment value,
      Evaluates host environment (Effect.expressionOf inner) value →
        EvaluatesBody host environment arrowBody value)
    (primitivesSub : term.primitives ⊆ primitives) (globalsSub : term.globals ⊆ globals)
    (bodyNamesSub : term.boundNames ⊆ names)
    (env : EnvAssumptions host representation lowering primitives globals names captured) :
    ∀ {binders : List Binder} {remainingParameters : List TypeScript.Parameter}
      {prefixArgs : List Value} {prefixBound : Environment}
      {context : Context} {values : context.Denotation interpretation.types}
      {domains : SemanticTypes} {codomain : SemanticType}
      {meaning : context.Denotation interpretation.types →
        domains.Denotation interpretation.types (codomain.Denotation interpretation.types)},
      (∀ trailing, bindParameters? allParameters (prefixArgs ++ trailing) =
        (bindParameters? remainingParameters trailing).map (· ++ prefixBound)) →
      (∀ entry ∈ prefixBound, entry.1 ∈ names) →
      RepresentsContextOn host representation (fun n ↦ term.mentions n = true)
        (prefixBound ++ captured) context values →
      Effect.ownNames ((binders.flatMap fun b ↦ b.pattern.names) ++ context.map (·.1))
        term →
      binders.all (·.pattern.covered) →
      (binders.flatMap fun binder ↦ binder.pattern.names) ⊆ names →
      List.Forall₂ (fun binder parameter ↦ ∃ binding type,
        Effect.bindingOf binder.pattern = .ok binding ∧ parameter = .mk binding type)
        binders remainingParameters →
      denoteBinders interpretation.types
        (fun extended codomain ↦ Term.denote interpretation extended term codomain) context
        binders domains codomain = some meaning →
      RepresentsFunction host representation domains true (.closure captured allParameters
        arrowBody) prefixArgs codomain (Represents host representation codomain) (meaning values)
  | [], [], prefixArgs, prefixBound, context, values, .nil, codomain, meaning, bindsPrefix,
    prefixNamed, represented, own, _, _, .nil, denoted => by
    intro this extra _
    obtain ⟨result, evaluated, represents⟩ := sound _ _ _ _ primitivesSub globalsSub bodyNamesSub
      (env.extend host representation prefixNamed) context values represented
      (by simpa using own) _ _ denoted
    refine ⟨result, .closure ?_ (evaluatesBody _ _ evaluated), represents⟩
    rw [bindsPrefix extra]; simp [bindParameters?]
  | binder :: rest, _ :: restParameters, prefixArgs, prefixBound, context, values,
    .cons domain restDomains, codomain, meaning, bindsPrefix, prefixNamed, represented, own,
    covered, bindersNamesSub, .cons ⟨binding, type, bound, paramEq⟩ restLowered, denoted => by
    subst paramEq
    simp only [List.all_cons, Bool.and_eq_true] at covered
    simp only [List.flatMap_cons, List.append_subset] at bindersNamesSub
    change (if binder.type.all (·.semantic? {} == some domain) then (do
        let ⟨extended, bindValues⟩ ← binder.pattern.extend? interpretation.types domain context
        let restValue ← denoteBinders interpretation.types
          (fun extended codomain ↦ Term.denote interpretation extended term codomain) extended
          rest restDomains codomain
        return fun values argument ↦ restValue (bindValues (argument, values))) else none) =
      some meaning at denoted
    split at denoted <;> [skip; cases denoted]
    obtain ⟨⟨extended, bindValues⟩, extendedFound, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨restMeaning, restDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    intro argument x argumentRepresents
    obtain ⟨boundEnvironment, binds, boundNamed, extendedRepresented⟩ :=
      bind?_of_extend? host representation covered.1 bound extendedFound argumentRepresents
        represented
    have ownNext : Effect.ownNames
        ((rest.flatMap fun b ↦ b.pattern.names) ++ extended.map (·.1)) term :=
      ownNames_mono (fun y hy ↦ by
        simp only [List.flatMap_cons, List.mem_append] at hy ⊢
        rcases hy with hr | he
        · exact .inl (.inr hr)
        · rcases extend?_names_subset extendedFound y he with hb | hc
          · exact .inl (.inl hb)
          · exact .inr hc) own
    refine representsFunction_of_binders sound evaluatesBody primitivesSub globalsSub
      bodyNamesSub env (prefixArgs := prefixArgs ++ [argument])
      (prefixBound := boundEnvironment ++ prefixBound) ?_ ?_
      (by simpa [List.append_assoc] using extendedRepresented) ownNext
      covered.2 bindersNamesSub.2 restLowered restDenoted
    · intro trailing
      rw [List.append_assoc, List.singleton_append, bindsPrefix (argument :: trailing),
        bindParameters?_cons_of_bind? binds]
      cases bindParameters? restParameters trailing <;> simp [List.append_assoc]
    · intro entry member
      exact (List.mem_append.mp member).elim (fun h ↦ bindersNamesSub.1 (boundNamed entry h))
        (prefixNamed entry)
  | [], [], _, _, _, _, .cons _ _, _, _, _, _, _, _, _, _, _, denoted
  | _ :: _, _ :: _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, denoted => by cases denoted
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, shape, _
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, shape, _ => by cases shape

end Translator.Certificate

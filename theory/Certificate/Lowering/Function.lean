/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Lowering.Body
import Batteries.Tactic.SeqFocus
import Semantics.Term.Equation
import all Translator.Target.Effect.Declaration
import all Translator.Target.Effect.Term

/-!
# Function

The module proves that the lowering keeps the meaning of a term that makes, applies, or binds in a
function wherever it keeps the meanings of its subterms: a morphism applied to an argument, the
morphism of a function, a function of binders, and a binding of a value in a term.

## Binder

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
    cases bound
    cases extended
    exact ⟨[(name, _)], rfl, by simp [Pattern.names],
      representsContext_cons host representation represented represents⟩
  | .unit, _, _, _, _, _, _, _, _, _, _, bound, _, _, _ => by cases bound
  | .pair none first second, _, type, _, _, _, _, _, _, _, covered, bound, extended, represents,
    represented => by
    simp only [Pattern.covered, Bool.and_eq_true] at covered
    simp only [Effect.bindingOf, except_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at bound
    obtain ⟨firstBinding, firstBound, secondBinding, secondBound, rfl⟩ := bound
    cases type <;> try cases extended
    rename_i fields _ _ _ _
    cases fields <;> [skip; simp [Pattern.extend?] at extended]
    obtain ⟨⟨inner, bindFirst⟩, firstExtended, extended⟩ := Option.bind_eq_some_iff.mp extended
    obtain ⟨⟨outer, bindSecond⟩, secondExtended, ⟨⟩⟩ := Option.bind_eq_some_iff.mp extended
    obtain ⟨firstValue, secondValue, rfl, firstRepresents, secondRepresents⟩ := represents
    obtain ⟨firstNames, firstBinds, firstNamed, firstRepresented⟩ :=
      bind?_of_extend? covered.1 firstBound firstExtended firstRepresents represented
    obtain ⟨secondNames, secondBinds, secondNamed, secondRepresented⟩ :=
      bind?_of_extend? covered.2 secondBound secondExtended secondRepresents firstRepresented
    refine ⟨secondNames ++ firstNames, ?_, ?_,
      by simpa [List.append_assoc] using secondRepresented⟩
    · simp [bind?, bindElements?, firstBinds, secondBinds]
    · grind [Pattern.names]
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
  | [], _, lowered => Except.ok.inj lowered ▸ .nil
  | binder :: rest, _, lowered => by
    simp only [Effect.lowerBinders] at lowered
    split at lowered <;>
      simp only [except_bind_eq_ok, pure, Except.pure, Except.ok.injEq, reduceCtorEq] at lowered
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
    cases h
    simpa [Pattern.names] using hx
  | .pair fields first second, type, context, _, _, h, x, hx => by
    cases type with
    | product tf ft st =>
      simp only [Pattern.extend?] at h
      split at h <;> [skip; cases h]
      obtain ⟨inner, hf, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨outer, hs, ⟨⟩⟩ := Option.bind_eq_some_iff.mp h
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
    {names : List String} {captured : Environment} {allParameters : List TypeScript.Parameter}
    {arrowBody : TypeScript.Body} {term : Term} {inner : TypeScript.Body}
    (sound : Sound host representation lowering term (Effect.expressionOf inner))
    (evaluatesBody : ∀ environment value,
      Evaluates host environment (Effect.expressionOf inner) value →
        EvaluatesBody host environment arrowBody value)
    (bodyNamesSub : term.boundNames ⊆ names)
    (env : EnvAssumptions host representation lowering term.primitives term.globals names
      captured) :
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
    obtain ⟨result, evaluated, represents⟩ := sound _
      ((env.extend host representation prefixNamed).sub (namesSub := bodyNamesSub)) context values
      represented
      (by simpa using own) _ _ denoted
    refine ⟨result, .closure ?_ (evaluatesBody _ _ evaluated), represents⟩
    rw [bindsPrefix extra]; simp [bindParameters?]
  | binder :: rest, _ :: restParameters, prefixArgs, prefixBound, context, values,
    .cons domain restDomains, codomain, meaning, bindsPrefix, prefixNamed, represented, own,
    covered, bindersNamesSub, .cons ⟨binding, type, bound, paramEq⟩ restLowered, denoted => by
    subst paramEq
    simp only [List.all_cons, Bool.and_eq_true] at covered
    simp only [List.flatMap_cons, List.append_subset] at bindersNamesSub
    rw [denoteBinders_cons] at denoted
    split at denoted <;> [skip; cases denoted]
    obtain ⟨⟨extended, bindValues⟩, extendedFound, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨restMeaning, restDenoted, ⟨⟩⟩ := Option.bind_eq_some_iff.mp denoted
    intro argument x argumentRepresents
    obtain ⟨boundEnvironment, binds, boundNamed, extendedRepresented⟩ :=
      bind?_of_extend? host representation covered.1 bound extendedFound argumentRepresents
        represented
    have ownNext : Effect.ownNames
        ((rest.flatMap fun b ↦ b.pattern.names) ++ extended.map (·.1)) term :=
      ownNames_mono (fun y hy ↦ by grind [extend?_names_subset extendedFound y]) own
    refine representsFunction_of_binders sound evaluatesBody bodyNamesSub env
      (prefixArgs := prefixArgs ++ [argument])
      (prefixBound := boundEnvironment ++ prefixBound) ?_ ?_
      (by simpa [List.append_assoc] using extendedRepresented) ownNext
      covered.2 bindersNamesSub.2 restLowered restDenoted
    · intro trailing
      rw [List.append_assoc, List.singleton_append, bindsPrefix (argument :: trailing),
        bindParameters?_cons_of_bind? binds]
      cases bindParameters? restParameters trailing <;> simp [List.append_assoc]
    · grind
  | [], [], _, _, _, _, .cons _ _, _, _, _, _, _, _, _, _, _, denoted
  | _ :: _, _ :: _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, denoted => by cases denoted
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, shape, _
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, shape, _ => by cases shape

end Translator.Certificate

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- The lowering keeps the meaning of a morphism applied to an argument where it keeps the meanings
of both. -/
theorem soundAt_applyMorphism {lowering : Effect.TermContext} {arrow argument : Term}
    (soundArrow : SoundAt host representation lowering arrow)
    (soundArgument : SoundAt host representation lowering argument) :
    SoundAt host representation lowering (.applyMorphism arrow argument) := by
  intro _ _ covered lowered
  simp only [Term.covered, Bool.and_eq_true] at covered
  simp only [Effect.lowerBody, except_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at lowered
  obtain ⟨arrowBody, loweredArrow, argumentBody, loweredArgument, rfl⟩ := lowered
  obtain ⟨_, rfl, arrowSound⟩ := expression_of_lowers host representation
    (soundArrow false arrowBody covered.1 loweredArrow)
  obtain ⟨_, rfl, argumentSound⟩ := expression_of_lowers host representation
    (soundArgument false argumentBody covered.2 loweredArgument)
  refine lowers_expression host representation ?_
  intro _ env _ _ represented own type meaning denoted
  simp only [Effect.ownNames, Bool.and_eq_true] at own
  obtain ⟨arrowType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  cases arrowType with
  | morphism domain codomain =>
    obtain ⟨_, arrowDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, argumentDenoted, ⟨⟩⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, arrowEvaluated, arrowRepresents⟩ :=
      arrowSound _ env.sub _ _ represented.sub own.1 _ _ arrowDenoted
    obtain ⟨argumentValue, argumentEvaluated, argumentRepresents⟩ :=
      argumentSound _ env.sub _ _ represented.sub (ownNames_append own.2) _ _ argumentDenoted
    exact evaluates_call host arrowEvaluated (.cons argumentEvaluated .nil) fun this ↦ by
      cases domain <;>
        first
        | exact arrowRepresents.1 this argumentValue _ [] argumentRepresents
        | exact arrowRepresents this argumentValue _ [] argumentRepresents
  | _ => cases denoted

/-- The lowering keeps the meaning of the morphism of a function whose meaning it keeps. -/
theorem soundAt_morphism {lowering : Effect.TermContext} {function : Term}
    (soundFunction : SoundAt host representation lowering function) :
    SoundAt host representation lowering (.morphism function) := by
  intro _ body covered lowered
  obtain ⟨_, rfl, sound⟩ := expression_of_lowers host representation
    (soundFunction false body covered lowered)
  refine lowers_expression host representation ?_
  intro _ env _ _ represented own type meaning denoted
  cases type with
  | morphism domain codomain =>
    obtain ⟨_, functionDenoted, ⟨⟩⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨value, evaluated, represents⟩ :=
      sound _ env _ _ represented own _ _ functionDenoted
    refine ⟨value, evaluated, ?_⟩
    cases domain with
    | unit =>
      exact ⟨fun this argument x rest ar ↦ represents.1 argument x ar this rest (.inl rfl),
        represents.2⟩
    | _ =>
      exact fun this argument x rest ar ↦ represents argument x ar this rest (.inl rfl)
  | _ => cases denoted

/-- The lowering without readers keeps the meaning of a function whose body it keeps the meaning
of. -/
theorem soundAt_lambda {lowering : Effect.TermContext} (readers : lowering.readers = [])
    {binders : List Binder} {term : Term} {result : Option TypeTerm}
    (soundTerm : SoundAt host representation lowering term) :
    SoundAt host representation lowering (.lambda binders term result) := by
  intro _ _ covered lowered
  simp only [Term.covered, Bool.and_eq_true] at covered
  obtain ⟨parameters, inner, arrowBody, _, shape, loweredTerm, rfl, evaluatesBody⟩ :=
    lowerBody_lambda host readers lowered
  have sound := (soundTerm true inner covered.2 loweredTerm).2.2
  refine lowers_expression host representation ?_
  intro _ env _ _ represented own type meaning denoted
  simp only [Effect.ownNames, Bool.and_eq_true] at own
  cases type <;> try cases denoted
  rename_i domains codomain
  refine ⟨_, .arrow, ?_⟩
  rcases shape with ⟨annotation, rfl, rfl⟩ | bindersLowered
  · rcases domains with _ | ⟨domain, _ | _⟩
    · cases denoted
    · simp only [Term.denote_lambda, denoteBinders_cons, denoteBinders_nil] at denoted
      split at denoted <;> [skip; cases denoted]
      obtain ⟨⟨_, _⟩, ef, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨_, bd, ⟨⟩⟩ := Option.bind_eq_some_iff.mp denoted
      cases domain <;> cases ef
      obtain ⟨r, e, rep⟩ := sound _ env.sub _ _ represented
        (by simpa [Pattern.names] using own.2) _ _ bd
      exact ⟨fun _ _ _ _ _ _ ↦ ⟨r, .closure rfl (evaluatesBody _ _ e), rep⟩,
        fun _ ↦ ⟨r, .closure rfl (evaluatesBody _ _ e), rep⟩⟩
    · simp only [Term.denote_lambda, denoteBinders_cons] at denoted
      split at denoted <;> [skip; cases denoted]
      obtain ⟨⟨_, _⟩, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨_, rd, _⟩ := Option.bind_eq_some_iff.mp denoted; cases rd
  · have rf := representsFunction_of_binders host representation sound evaluatesBody
      (by subterm) (env.sub (namesSub := List.Subset.refl _)) (allParameters := parameters)
      (prefixArgs := []) (prefixBound := []) (fun _ ↦ by simp) (by simp) represented own.2 covered.1
      (by subterm) bindersLowered denoted
    rcases domains with _ | ⟨⟨⟩, _ | _⟩ <;> try exact rf
    refine ⟨rf, fun this ↦ ?_⟩
    obtain ⟨res, hCall, hRes⟩ := rf .undefined () rfl this [] (.inl rfl)
    rcases bindersLowered with _ | @⟨b, _, _, _, ⟨binding, _, bound, rfl⟩, _ | _⟩
    · cases denoted
    · cases hCall with
      | host nc _ => exact absurd rfl (nc _ _ _)
      | closure hBind hBody =>
        refine ⟨res, .closure ?_ hBody, hRes⟩
        cases binding <;> try simpa [bindParameters?] using hBind
        rcases hp : b.pattern with _ | ⟨_ | _, _, _⟩ | _ <;>
          simp [hp, Effect.bindingOf, except_bind_eq_ok, pure, Except.pure] at bound
    · simp only [Term.denote_lambda, denoteBinders_cons] at denoted
      split at denoted <;> [skip; cases denoted]
      obtain ⟨⟨_, _⟩, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨_, rd, _⟩ := Option.bind_eq_some_iff.mp denoted; cases rd

/-- The lowering without readers keeps the meaning of a binding of a value in a term where it keeps
the meanings of both. -/
theorem soundAt_bind {lowering : Effect.TermContext} (readers : lowering.readers = [])
    {name : String} {value term : Term} (soundValue : SoundAt host representation lowering value)
    (soundTerm : SoundAt host representation lowering term) :
    SoundAt host representation lowering (.bind name value term) := by
  intro _ _ covered lowered
  simp only [Term.covered, Bool.and_eq_true] at covered
  obtain ⟨⟨rfl, valueCovered⟩, termCovered⟩ := covered
  simp only [Effect.lowerBody, filter_readers readers] at lowered
  split at lowered <;> [cases lowered; skip]
  simp only [except_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at lowered
  obtain ⟨rest, loweredTerm, valueBody, loweredValue, rfl⟩ := lowered
  obtain ⟨_, rfl, vs⟩ := expression_of_lowers host representation
    (soundValue false valueBody valueCovered loweredValue)
  obtain ⟨-, declared, ts⟩ := soundTerm _ rest termCovered loweredTerm
  rw [andThen_expression]
  refine ⟨nofun, fun x member ↦ ?_, ?_⟩
  · change x ∈ declaredNames (.constant none false name none _ :: Effect.statementsOf rest)
      at member
    have := declared x
    grind [Term.boundNames, Effect.ownNames, declaredNames]
  intro _ env context _ rep own type meaning denoted
  simp only [Effect.ownNames, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at own
  obtain ⟨_, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  obtain ⟨_, vd, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  obtain ⟨_, td, ⟨⟩⟩ := Option.bind_eq_some_iff.mp denoted
  have hNotDup := fun m ↦ (declared name m).2 _ own.2 List.mem_cons_self
  have hBlockedNames : ∀ b ∈ name :: JavaScript.declaredNames (Effect.statementsOf rest),
      b ∈ (Term.bind name value term).boundNames := by grind [Term.boundNames]
  have hBlockedCtx : ∀ b ∈ name :: JavaScript.declaredNames (Effect.statementsOf rest),
      b ∉ context.map (·.1) := by grind
  obtain ⟨bound, ve, vr⟩ := vs _ (env.maskEnv host representation hBlockedNames).sub _ _
    (representsContext_mask host representation rep.sub hBlockedCtx) own.1.2 _ _ vd
  have extEnv := env.extend host representation (extra := [(name, bound)])
    (fun _ m ↦ by simp only [List.mem_singleton] at m; simp [m, Term.boundNames])
  obtain ⟨res, e, r⟩ := ts _ extEnv.sub _ _ (representsContext_cons host representation rep.sub vr)
    (ownNames_mono (List.cons_subset_cons name (List.subset_append_right _ _)) own.2) _ _ td
  exact ⟨res, .callParenthesized (.call (by simp) (by simp) .arrow .nil (.closure rfl
    (.block (.constant hNotDup ve (evaluatesStatements_of_evaluates host e))))), r⟩

end Translator.Certificate

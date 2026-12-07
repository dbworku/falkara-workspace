/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Lowering.Body

import Batteries.Tactic.SeqFocus
import Certificate.Lowering.Binder
import Certificate.Lowering.Scope

import all Translator.Target.Effect.Declaration
import all Translator.Target.Effect.Term

/-!
# Function

The module proves that the lowering keeps the meaning of a term that makes, applies, or binds in a
function wherever it keeps the meanings of its subterms: a morphism applied to an argument, the
morphism of a function, a function of binders, and a binding of a value in a term.
-/

@[expose] public section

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
  intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
  simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset]
    at primitivesSub globalsSub namesSub
  simp only [Effect.ownNames, Bool.and_eq_true] at own
  obtain ⟨arrowType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  cases arrowType with
  | morphism domain codomain =>
    obtain ⟨_, arrowDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, argumentDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
    obtain ⟨_, arrowEvaluated, arrowRepresents⟩ :=
      arrowSound _ _ _ _ primitivesSub.1 globalsSub.1 namesSub.1 env _ _
        (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h])
          represented) own.1 _ _ arrowDenoted
    obtain ⟨argumentValue, argumentEvaluated, argumentRepresents⟩ :=
      argumentSound _ _ _ _ primitivesSub.2 globalsSub.2 namesSub.2 env _ _
        (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h])
          represented) (ownNames_append own.2) _ _ argumentDenoted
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
  intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
  cases type with
  | morphism domain codomain =>
    obtain ⟨_, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
    obtain ⟨value, evaluated, represents⟩ :=
      sound _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own _ _ functionDenoted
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
  intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
  simp only [Term.boundNames, List.append_subset] at namesSub
  simp only [Effect.ownNames, Bool.and_eq_true] at own
  cases type <;> try cases denoted
  rename_i domains codomain
  refine ⟨_, .arrow, ?_⟩
  rcases shape with ⟨annotation, rfl, rfl⟩ | bindersLowered
  · cases domains with
    | nil => cases denoted
    | cons domain restDomains =>
      cases restDomains with
      | cons head tail =>
        change (if annotation.all (·.semantic? {} == some domain) then (do
            let ⟨extended, bindValues⟩ ← Pattern.unit.extend? interpretation.types domain _
            let restValue ← denoteBinders interpretation.types
              (fun extended codomain ↦ Term.denote interpretation extended term codomain) extended
              [] (.cons head tail) codomain
            return fun values argument ↦ restValue (bindValues (argument, values))) else none) =
          some meaning at denoted
        split at denoted <;> [skip; cases denoted]
        obtain ⟨⟨_, _⟩, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        obtain ⟨_, rd, _⟩ := Option.bind_eq_some_iff.mp denoted; cases rd
      | nil =>
        change (if annotation.all (·.semantic? {} == some domain) then (do
            let ⟨extended, bindValues⟩ ← Pattern.unit.extend? interpretation.types domain _
            let bodyValue ← Term.denote interpretation extended term codomain
            return fun values argument ↦ bodyValue (bindValues (argument, values))) else none) =
          some meaning at denoted
        split at denoted <;> [skip; cases denoted]
        obtain ⟨⟨_, _⟩, ef, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        obtain ⟨_, bd, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
        cases domain <;> cases ef
        obtain ⟨r, e, rep⟩ := sound _ _ _ _ primitivesSub globalsSub namesSub.2 env _ _
          represented (by simpa [Pattern.names] using own.2) _ _ bd
        exact ⟨fun _ _ _ _ _ _ ↦ ⟨r, .closure rfl (evaluatesBody _ _ e), rep⟩,
          fun _ ↦ ⟨r, .closure rfl (evaluatesBody _ _ e), rep⟩⟩
  · have rf := representsFunction_of_binders host representation sound evaluatesBody primitivesSub
      globalsSub namesSub.2 env (allParameters := parameters) (prefixArgs := [])
      (prefixBound := []) (fun _ ↦ by simp)
      (by simp) represented own.2 covered.1 namesSub.1 bindersLowered denoted
    cases domains with
    | nil => exact rf
    | cons domain restDomains =>
      cases domain <;> cases restDomains <;> try exact rf
      refine ⟨rf, fun this ↦ ?_⟩
      obtain ⟨res, hCall, hRes⟩ := rf .undefined () rfl this [] (.inl rfl)
      cases bindersLowered with
      | nil => cases denoted
      | @cons b _ _ _ hFirst hRest =>
        cases hRest with
        | nil =>
          obtain ⟨binding, _, bound, rfl⟩ := hFirst
          cases hCall with
          | host nc _ => exact absurd rfl (nc _ _ _)
          | closure hBind hBody =>
            refine ⟨res, .closure ?_ hBody, hRes⟩
            cases hp : b.pattern with
            | unit => simp [hp, Effect.bindingOf] at bound
            | name _ =>
              simp only [hp, Effect.bindingOf, pure, Except.pure, Except.ok.injEq] at bound
              subst bound; simpa [bindParameters?] using hBind
            | pair fields _ _ =>
              cases fields <;>
              · simp only [hp, Effect.bindingOf, except_bind_eq_ok, pure, Except.pure,
                  Except.ok.injEq] at bound
                obtain ⟨_, _, _, _, rfl⟩ := bound
                simpa [bindParameters?] using hBind
        | @cons b₂ _ l₁ _ _ _ =>
          change (if b.type.all (·.semantic? {} == some .unit) then (do
              let ⟨extended, bindValues⟩ ← b.pattern.extend? interpretation.types .unit _
              let restValue ← denoteBinders interpretation.types
                (fun extended codomain ↦ Term.denote interpretation extended term codomain)
                extended (b₂ :: l₁) .nil codomain
              return fun values argument ↦ restValue (bindValues (argument, values)))
            else none) = some meaning at denoted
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
    simp only [declaredNames, List.mem_cons] at member
    simp only [Effect.ownNames, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not]
    rcases member with rfl | member
    · exact ⟨List.mem_cons_self, fun _ own m ↦ own.1.1 (List.mem_append_right _ m)⟩
    · obtain ⟨bound, absent⟩ := declared x member
      exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ bound),
        fun _ own m ↦ absent _ own.2 (List.mem_cons_of_mem _ (List.mem_append_right _ m))⟩
  intro _ _ _ _ pSub gSub nSub env context _ rep own type meaning denoted
  simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset,
    List.cons_subset] at pSub gSub nSub
  simp only [Effect.ownNames, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at own
  obtain ⟨_, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  obtain ⟨_, vd, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  obtain ⟨_, td, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
  have hNotDup := fun m ↦ (declared name m).2 _ own.2 List.mem_cons_self
  have hBlockedNames : ∀ b ∈ name :: JavaScript.declaredNames (Effect.statementsOf rest), b ∈ _ :=
    List.forall_mem_cons.mpr ⟨nSub.1, fun b hr ↦ nSub.2.2 (declared b hr).1⟩
  have hBlockedCtx : ∀ b ∈ name :: JavaScript.declaredNames (Effect.statementsOf rest),
      b ∉ context.map (·.1) := List.forall_mem_cons.mpr
    ⟨fun m ↦ own.1.1 (List.mem_append_right _ m), fun b hr mc ↦
      (declared b hr).2 _ own.2 (List.mem_cons_of_mem _ (List.mem_append_right _ mc))⟩
  obtain ⟨bound, ve, vr⟩ := vs _ _ _ _ pSub.1 gSub.1 nSub.2.1
    (env.maskEnv host representation hBlockedNames) _ _
    (representsContext_mask host representation
      (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h]) rep)
      hBlockedCtx) own.1.2 _ _ vd
  have extEnv := env.extend host representation (extra := [(name, bound)])
    (fun _ m ↦ by simp only [List.mem_singleton] at m; exact m ▸ nSub.1)
  obtain ⟨res, e, r⟩ := ts _ _ _ _ pSub.2 gSub.2 nSub.2.2 extEnv _ _
    (representsContext_cons host representation
      (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h]) rep)
      vr) (ownNames_mono (List.cons_subset_cons name (List.subset_append_right _ _)) own.2) _ _ td
  exact ⟨res, .callParenthesized (.call (by simp) (by simp) .arrow .nil (.closure rfl
    (.block (.constant hNotDup ve (evaluatesStatements_of_evaluates host e))))), r⟩

end Translator.Certificate

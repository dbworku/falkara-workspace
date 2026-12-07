/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Lowering.Body

import Batteries.Tactic.SeqFocus
import Certificate.Assumption.Template
import Certificate.Lowering.Argument
import Certificate.Lowering.Scope

import all Translator.Target.Effect.Declaration
import all Translator.Target.Effect.Term

/-!
# Application

The module proves that the lowering keeps the meaning of an application wherever it keeps the
meanings of its subterms: the call of a function on its arguments, and a primitive applied to terms,
the choice between two blocks among them.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- The lowering keeps the meaning of a call of a function on arguments where it keeps the meanings
of all. -/
theorem soundAt_call {lowering : Effect.TermContext} {function : Term} {arguments : List Term}
    (soundFunction : SoundAt host representation lowering function)
    (soundArguments : ∀ term ∈ arguments, SoundAt host representation lowering term) :
    SoundAt host representation lowering (.call function arguments) := by
  intro _ _ covered lowered
  cases arguments with
  | nil =>
    obtain ⟨reference, rfl⟩ : ∃ reference, function = .global reference [] := by
      cases function with
      | global ref args =>
        cases args <;> first | exact ⟨ref, rfl⟩ | simp [Term.covered] at covered
      | _ => simp [Term.covered] at covered
    simp only [Effect.lowerBody, Effect.unitAlone, Bool.false_eq_true, ↓reduceIte,
      Effect.lowerTerms, bind, Except.bind, pure, Except.pure, List.isEmpty_nil,
      Effect.combine, Effect.expressionsOf, Except.ok.injEq] at lowered
    subst lowered
    refine lowers_expression host representation ?_
    intro _ _ _ _ _ globalsSub _ env _ _ _ _ type meaning denoted
    simp only [Term.globals, List.cons_subset, List.nil_subset, and_true] at globalsSub
    obtain ⟨functionType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨functionMeaning, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    change (if same : functionType = type then some (same ▸ functionMeaning) else none) =
      some meaning at denoted
    split at denoted <;> [skip; cases denoted]
    rename_i same; subst same; cases denoted
    obtain ⟨⟨globalType, value⟩, looked, functionDenoted⟩ :=
      Option.bind_eq_some_iff.mp functionDenoted
    change (if same : globalType = functionType then some (same ▸ fun _ ↦ value) else none) =
      some functionMeaning at functionDenoted
    split at functionDenoted <;> [skip; cases functionDenoted]
    rename_i same; subst same; cases functionDenoted
    obtain ⟨_, evaluated, calls⟩ :=
      env.named _ globalsSub [] [] (by simp) (by simp) globalType value _ looked
        (lowerBody_global_nil _ _)
    simp only [List.nil_append, mask_nil] at evaluated
    exact evaluates_call host evaluated .nil fun this ↦ by simpa using calls this [] (.inr rfl)
  | cons first rest =>
    simp only [Term.covered, Bool.and_eq_true] at covered
    simp only [Effect.lowerBody] at lowered
    by_cases hUnit : Effect.unitAlone (first :: rest)
    · obtain ⟨rfl, rfl⟩ : first = .unit ∧ rest = [] := by
        have h := eq_unit_of_unitAlone hUnit; exact List.cons.inj h
      simp only [Effect.unitAlone, ↓reduceIte, except_bind_eq_ok, pure, Except.pure,
        Except.ok.injEq] at lowered
      obtain ⟨functionBody, loweredFunction, _, rfl, rfl⟩ := lowered
      obtain ⟨_, rfl, functionSound⟩ := expression_of_lowers host representation
        (soundFunction false functionBody covered.1 loweredFunction)
      refine lowers_expression host representation ?_
      intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
      simp only [Term.primitives, Term.globals, Term.boundNames, Term.primitivesAll,
        Term.globalsAll, Term.boundNamesAll, List.append_nil] at primitivesSub globalsSub namesSub
      simp only [Effect.ownNames, Effect.ownNamesAll, Bool.and_true] at own
      obtain ⟨functionType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨functionMeaning, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨_, functionEvaluated, functionRepresents⟩ :=
        functionSound _ _ _ _ primitivesSub globalsSub namesSub env _ _
          (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h])
            represented) own _ _ functionDenoted
      cases functionType with
      | function domains codomain =>
        dsimp only at denoted; split at denoted <;> [skip; cases denoted]
        rename_i same; subst same
        obtain ⟨rfl, rfl⟩ := denoteApplied_unit_eq denoted
        exact evaluates_call host functionEvaluated .nil functionRepresents.2
      | morphism domain codomain =>
        obtain ⟨_, uDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        cases domain <;> cases uDenoted
        change (if h : codomain = type then some _ else none) = some meaning at denoted
        split at denoted <;> [skip; cases denoted]
        rename_i same; subst same; cases denoted
        exact evaluates_call host functionEvaluated .nil functionRepresents.2
      | _ => cases denoted
    · simp only [hUnit, Bool.false_eq_true, ↓reduceIte, except_bind_eq_ok, pure, Except.pure,
        Except.ok.injEq] at lowered
      obtain ⟨functionBody, loweredFunction, bodies, loweredArguments, rfl⟩ := lowered
      obtain ⟨_, rfl, functionSound⟩ := expression_of_lowers host representation
        (soundFunction false functionBody covered.1 loweredFunction)
      obtain ⟨expressions, rfl, argumentsSound⟩ :=
        forall₂_sound_of_lowerTerms host representation soundArguments bodies covered.2
          loweredArguments
      rw [← List.map_cons, combine_map]; refine lowers_expression host representation ?_
      intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
      simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset]
        at primitivesSub globalsSub namesSub
      simp only [Effect.ownNames, Bool.and_eq_true] at own
      obtain ⟨functionType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨functionMeaning, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨_, functionEvaluated, functionRepresents⟩ :=
        functionSound _ _ _ _ primitivesSub.1 globalsSub.1 namesSub.1 env _ _
          (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h])
            represented) own.1 _ _ functionDenoted
      have keeps := forall₂_keeps_of_forall₂_sound host representation env
        (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h])
          represented)
        argumentsSound primitivesSub.2 globalsSub.2 namesSub.2
          (ownNamesEach_of_ownNamesAll (ownNamesAll_mono (List.subset_append_right _ _) own.2))
      cases functionType with
      | function domains codomain =>
        dsimp only at denoted
        split at denoted <;> [skip; cases denoted]
        rename_i same; subst same
        obtain ⟨_, evaluatedAll, calls⟩ := calls_of_denoteApplied host representation keeps
          denoted (representsFunction_of_represents host representation functionRepresents)
        exact evaluates_call host functionEvaluated evaluatedAll (by simpa using calls)
      | morphism domain codomain =>
        cases keeps with
        | cons firstKeeps restKeeps =>
          cases restKeeps with
          | nil =>
            obtain ⟨argumentMeaning, argumentDenoted, denoted⟩ :=
              Option.bind_eq_some_iff.mp denoted
            change (if h : codomain = type then
                some fun values ↦ h ▸ CategoryTheory.ConcreteCategory.hom
                  (functionMeaning values) (argumentMeaning values) else none) =
              some meaning at denoted
            split at denoted <;> [skip; cases denoted]
            rename_i same; subst same; cases denoted
            obtain ⟨argumentValue, argumentEvaluated, argumentRepresents⟩ :=
              firstKeeps domain argumentMeaning argumentDenoted
            exact evaluates_call host functionEvaluated (.cons argumentEvaluated .nil)
              fun this ↦ by
                cases domain <;>
                  first
                  | exact functionRepresents.1 this argumentValue _ [] argumentRepresents
                  | exact functionRepresents this argumentValue _ [] argumentRepresents
          | cons => cases denoted
      | _ => cases denoted

/-- The lowering keeps the meaning of a primitive applied to terms whose meanings it keeps. -/
theorem soundAt_primitive {lowering : Effect.TermContext} {primitive : Primitive}
    {terms : List Term} (sound : ∀ term ∈ terms, SoundAt host representation lowering term) :
    SoundAt host representation lowering (.primitive primitive terms) := by
  intro block body covered lowered
  simp only [Effect.lowerBody] at lowered
  obtain ⟨bodies, loweredTerms, lowered⟩ := except_bind_eq_ok.mp lowered
  by_cases literal : primitive = .rationalLiteral
  · subst literal
    obtain ⟨n, rfl⟩ : ∃ n, terms = [.natural n] := by
      rcases terms with _ | ⟨term, _ | ⟨_, _⟩⟩
      all_goals try cases term
      all_goals simp [Term.covered] at covered ⊢
    simp only [Effect.lowerTerms, Effect.lowerBody, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at loweredTerms
    subst loweredTerms
    obtain ⟨expression, writes, rfl⟩ := ruleBodyOf_eq ((appliedOf_map _ [_]).symm.trans lowered)
    refine lowers_expression host representation ?_
    intro _ _ _ _ primitivesSub _ _ env _ _ _ _ type meaning denoted
    simp only [Term.primitives, List.cons_subset] at primitivesSub
    cases type <;> cases denoted
    exact env.assumed _ primitivesSub.1 _ n expression writes
  have generic : Term.coveredAll terms →
      Lowers host representation lowering block (.primitive primitive terms) body := by
    intro coveredAll
    obtain ⟨expressions, rfl, sounds⟩ :=
      forall₂_sound_of_lowerTerms host representation sound bodies coveredAll loweredTerms
    obtain ⟨expression, writes, rfl⟩ := ruleBodyOf_eq ((appliedOf_map _ _).symm.trans lowered)
    refine lowers_expression host representation ?_
    intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
    simp only [Term.primitives, List.cons_subset] at primitivesSub
    exact keeps_primitive host representation literal (forall₂_keeps_of_forall₂_sound host
      representation env represented sounds primitivesSub.2 globalsSub namesSub
      (ownNamesEach_of_primitive own)) writes
      (env.assumed primitive primitivesSub.1) type meaning denoted
  by_cases hCond : primitive = .booleanCond
  · subst hCond
    rcases terms with _ | ⟨condition, _ | ⟨whenTrue, _ | ⟨whenFalse, _ | _⟩⟩⟩
    all_goals try exact generic covered
    simp only [Term.covered, Bool.and_eq_true] at covered
    obtain ⟨condBody, _, loweredCond, loweredBranches, rfl⟩ := lowerTerms_cons loweredTerms
    obtain ⟨trueBody, _, loweredTrue, loweredLast, rfl⟩ := lowerTerms_cons loweredBranches
    obtain ⟨falseBody, _, loweredFalse, loweredNone, rfl⟩ := lowerTerms_cons loweredLast
    simp only [Effect.lowerTerms, pure, Except.pure, Except.ok.injEq] at loweredNone
    subst loweredNone
    obtain ⟨condExpression, rfl, condSound⟩ := expression_of_lowers host representation
      (sound condition (by simp) false condBody covered.1.1 loweredCond)
    have trueLowers := sound whenTrue (by simp) _ trueBody covered.1.2 loweredTrue
    have falseLowers := sound whenFalse (by simp) _ falseBody covered.2 loweredFalse
    have sound : ∀ expression, Writes .booleanCond
        [condExpression, Effect.expressionOf trueBody, Effect.expressionOf falseBody] expression →
        Sound host representation lowering
          (.primitive .booleanCond [condition, whenTrue, whenFalse]) expression := by
      intro _ writes _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own
      simp only [Term.primitives, Term.primitivesAll, Term.globals, Term.globalsAll,
        Term.boundNames, Term.boundNamesAll, List.append_nil, List.cons_subset,
        List.append_subset] at primitivesSub globalsSub namesSub
      replace own := ownNamesEach_of_primitive own
      simp only [Effect.ownNamesEach, Bool.and_eq_true, Bool.and_true] at own
      exact keeps_primitive host representation (by decide)
        (.cons (condSound _ _ _ _ primitivesSub.2.1 globalsSub.1 namesSub.1 env _ _
          (representsContextOn_mono host representation
            (fun _ h ↦ by simp [Term.mentions, Term.mentionsAll, h]) represented) own.1)
        (.cons (trueLowers.2.2 _ _ _ _ primitivesSub.2.2.1 globalsSub.2.1 namesSub.2.1 env _ _
          (representsContextOn_mono host representation
            (fun _ h ↦ by simp [Term.mentions, Term.mentionsAll, h]) represented) own.2.1)
        (.cons (falseLowers.2.2 _ _ _ _ primitivesSub.2.2.2 globalsSub.2.2 namesSub.2.2 env _ _
          (representsContextOn_mono host representation
            (fun _ h ↦ by simp [Term.mentions, Term.mentionsAll, h]) represented) own.2.2)
          .nil))) writes (assumption_booleanCond host representation)
    cases trueBody <;> cases falseBody
    · obtain ⟨_, writes, rfl⟩ := ruleBodyOf_eq ((appliedOf_map _ [_, _, _]).symm.trans lowered)
      exact lowers_expression host representation (sound _ writes)
    all_goals
      simp only [Effect.appliedOf, Effect.expressionsOf, Option.map_none, Functor.map, pure,
        Except.pure, Except.ok.injEq] at lowered
      subst lowered
      rw [Effect.choose, andThen_expression]
      refine ⟨fun same ↦ ?_, fun _ declared ↦ (nomatch declared), ?_⟩
      · subst same
        have := And.intro (trueLowers.1 rfl) (falseLowers.1 rfl)
        simp at this
      intro _ _ _ environment primitivesSub globalsSub namesSub env context values represented own
        type meaning denoted
      obtain ⟨v, ev, rep⟩ := sound _ writes_booleanCond _ _ _ environment primitivesSub globalsSub
        namesSub env context values represented own type meaning denoted
      have unmasked : mask (declaredNames []) environment = environment := mask_nil _
      cases ev with
      | conditionalTrue condE branchE | conditionalFalse condE branchE =>
        exact ⟨v, .callParenthesized (.call (by simp) (by simp) .arrow .nil (.closure rfl
          (.block (.ifElse (by simpa only [List.nil_append, unmasked] using condE)
            (by simpa only [List.nil_append, unmasked, cond, Effect.statementsOf] using
              evaluatesStatements_of_evaluates host branchE))))), rep⟩
  · exact generic (by
      cases primitive with
      | booleanCond => exact absurd rfl hCond
      | rationalLiteral => exact absurd rfl literal
      | _ => exact covered)

end Translator.Certificate

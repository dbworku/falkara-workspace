/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Lowering.Body

import Batteries.Tactic.SeqFocus
import Certificate.Lowering.Argument
import Certificate.Lowering.Scope

import all Translator.Target.Effect.Declaration
import all Translator.Target.Effect.Term

/-!
# Data

The module proves that the lowering keeps the meaning of a term that builds or takes apart data
wherever it keeps the meanings of its subterms: an array, an element of a tuple, a field, a pair, a
structure or a record, and a declaration of the theory applied to terms.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- The lowering keeps the meaning of an array whose elements it keeps the meanings of. -/
theorem soundAt_array {lowering : Effect.TermContext} {elements : List Term}
    (sound : ∀ term ∈ elements, SoundAt host representation lowering term) :
    SoundAt host representation lowering (.array elements) := by
  intro _ _ covered lowered
  simp only [Term.covered, Bool.and_eq_true, decide_eq_true_eq] at covered
  simp only [Effect.lowerBody, except_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at lowered
  obtain ⟨bodies, loweredElements, rfl⟩ := lowered
  obtain ⟨expressions, rfl, sounds⟩ :=
    forall₂_sound_of_lowerTerms host representation sound bodies covered.2 loweredElements
  rw [combine_map]; refine lowers_expression host representation ?_
  intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
  cases type <;> try cases denoted
  obtain ⟨evaluated, evaluatedAll, represents⟩ := evaluatesAll_of_denoteElements host
    representation (forall₂_keeps_of_forall₂_sound host representation env represented sounds
      primitivesSub globalsSub namesSub (ownNamesEach_of_ownNamesAll own)) denoted
  have counted : evaluated.length < 2 ^ 32 := by
    rw [← length_eq_of_evaluatesAll host evaluatedAll, ← sounds.length_eq]; exact covered.1
  exact ⟨_, .array evaluatedAll, evaluated, rfl, counted, represents⟩

/-- The lowering keeps the meaning of an element of a tuple whose meaning it keeps. -/
theorem soundAt_element {lowering : Effect.TermContext} {tuple : Term} {index : ℕ}
    (sound : SoundAt host representation lowering tuple) :
    SoundAt host representation lowering (.element tuple index) := by
  intro _ _ covered lowered
  simp only [Term.covered] at covered
  simp only [Effect.lowerBody, except_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at lowered
  obtain ⟨tupleBody, loweredTuple, rfl⟩ := lowered
  obtain ⟨_, rfl, sound⟩ := expression_of_lowers host representation
    (sound false tupleBody covered loweredTuple)
  refine lowers_expression host representation ?_
  intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
  rcases index with _ | _ | index <;> [skip; skip; cases denoted]
  all_goals
    obtain ⟨_, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    split at denoted <;> [skip; cases denoted]
    obtain ⟨_, tupleDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
    obtain ⟨_, evaluated, first, second, rfl, firstRep, secondRep⟩ :=
      sound _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own _ _ tupleDenoted
  · exact ⟨first, .element (position := 0) evaluated .literal, firstRep⟩
  · exact ⟨second, .element (position := 1) evaluated .literal, secondRep⟩

/-- The lowering keeps the meaning of a field of a whole whose meaning it keeps. -/
theorem soundAt_field {lowering : Effect.TermContext} {whole : Term} {name : String}
    (sound : SoundAt host representation lowering whole) :
    SoundAt host representation lowering (.field whole name) := by
  intro _ _ covered lowered
  simp only [Term.covered] at covered
  simp only [Effect.lowerBody, except_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at lowered
  obtain ⟨wb, lw, rfl⟩ := lowered
  obtain ⟨_, rfl, sound⟩ := expression_of_lowers host representation
    (sound false wb covered lw)
  refine lowers_expression host representation ?_
  intro _ _ _ _ pSub gSub nSub env _ _ rep own type meaning denoted
  obtain ⟨wholeType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  cases wholeType <;> try cases denoted
  case product | recordCons =>
    obtain ⟨⟨_, _⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, wd, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    split at denoted <;> [skip; cases denoted]
    rename_i same; subst same; cases denoted
    obtain ⟨_, e, r⟩ := sound _ _ _ _ pSub gSub nSub env _ _ rep own _ _ wd
    obtain ⟨f, h, fr⟩ := property_of_field? host representation looked r
    exact ⟨f, .member e h, fr⟩
  rename_i reference _
  obtain ⟨interp, found, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  obtain ⟨⟨_, _⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  obtain ⟨_, wd, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  split at denoted <;> [skip; cases denoted]
  rename_i same; subst same; cases denoted
  obtain ⟨_, e, r⟩ := sound _ _ _ _ pSub gSub nSub env _ _ rep own _ _ wd
  obtain ⟨fieldsHeld, _⟩ := env.structured reference interp found [] [] (by simp) (by simp)
  obtain ⟨f, h, fr⟩ := fieldsHeld _ _ name _ _ r looked
  exact ⟨f, .member e h, fr⟩

/-- The lowering keeps the meaning of a pair of terms whose meanings it keeps. -/
theorem soundAt_pair {lowering : Effect.TermContext} {fields : Option (String × String)}
    {first second : Term} (soundFirst : SoundAt host representation lowering first)
    (soundSecond : SoundAt host representation lowering second) :
    SoundAt host representation lowering (.pair fields first second) := by
  intro _ _ covered lowered
  have both : first.covered false ∧ second.covered false := by
    rcases fields with _ | ⟨_, _⟩ <;> simp_all [Term.covered]
  rcases fields with _ | ⟨firstName, secondName⟩ <;> simp only [Effect.lowerBody] at lowered
  all_goals
    simp only [except_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at lowered
    obtain ⟨fb, lf, sb, ls, rfl⟩ := lowered
    obtain ⟨_, rfl, fs⟩ := expression_of_lowers host representation
      (soundFirst false fb both.1 lf)
    obtain ⟨_, rfl, ss⟩ := expression_of_lowers host representation
      (soundSecond false sb both.2 ls)
    refine lowers_expression host representation ?_
    intro _ _ _ _ pSub gSub nSub env _ _ rep own type meaning denoted
    simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset]
      at pSub gSub nSub
    simp only [Effect.ownNames, Bool.and_eq_true] at own
    cases type <;> try cases denoted
    rename_i tf ft st
  on_goal 1 => cases tf <;> try cases denoted
  on_goal 2 =>
    change (if some (firstName, secondName) = tf then (do
        let fv ← Term.denote interpretation _ first ft
        let sv ← Term.denote interpretation _ second st
        return fun values ↦ (fv values, sv values)) else none) = some meaning at denoted
    split at denoted <;> [skip; cases denoted]
    rename_i same; subst same
  all_goals
    obtain ⟨_, fd, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, sd, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
    obtain ⟨fv, fe, fr⟩ := fs _ _ _ _ pSub.1 gSub.1 nSub.1 env _ _
      (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h]) rep)
      own.1 _ _ fd
    obtain ⟨sv, se, sr⟩ := ss _ _ _ _ pSub.2 gSub.2 nSub.2 env _ _
      (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h]) rep)
      (ownNames_append own.2) _ _ sd
  · exact ⟨_, .asConst (.array (.cons fe (.cons se .nil))), fv, sv, rfl, fr, sr⟩
  · simp only [Term.covered, Bool.and_eq_true, bne_iff_ne, ne_eq] at covered
    refine ⟨_, .object (.cons fe (.cons se .nil)), fv, sv, ?_, by simp [Host.Property], fr, sr⟩
    simp [Host.Property, List.lookup, beq_eq_false_iff_ne.mpr covered.1.1]

/-- The lowering keeps the meaning of a structure or a record built of fields whose values it keeps
the meanings of. -/
theorem soundAt_construct {lowering : Effect.TermContext} {reference : Reference}
    {carrier : Option TypeTerm} {fields : List (String × Term)}
    (sound : ∀ field ∈ fields, SoundAt host representation lowering field.2) :
    SoundAt host representation lowering (.construct reference carrier fields) := by
  intro _ _ covered lowered
  simp only [Term.covered, Bool.and_eq_true, decide_eq_true_eq] at covered
  obtain ⟨bodies, constructor, loweredFields, emptyLowered, rfl⟩ := lowerBody_construct lowered
  obtain ⟨expressions, rfl, sounds⟩ :=
    forall₂_sound_of_lowerFields host representation sound bodies covered.2 loweredFields
  rw [combine_map]; refine lowers_expression host representation ?_
  intro _ _ _ environment primitivesSub globalsSub namesSub env context values represented own
    type meaning denoted
  have recorded : ∀ name record rest
      (recordMeaning : context.Denotation interpretation.types →
        (SemanticType.recordCons name record rest).Denotation interpretation.types),
      (if interpretation.bundles.any fun bundle ↦
          decide (bundle.1 = reference ∧ bundle.2 = fields.map (·.1)) then
        Term.denoteRecord interpretation context fields (.recordCons name record rest)
        else none) = some recordMeaning →
      Computes host representation environment (.call constructor
        [.object (List.zipWith (TypeScript.Property.mk none) (fields.map (·.1)) expressions)])
        (.recordCons name record rest) (recordMeaning values) := by
    intro name record rest _ recordDenoted
    split at recordDenoted <;> [skip; cases recordDenoted]
    rename_i isBundle
    obtain ⟨bundle, member, same⟩ := List.any_eq_true.mp isBundle
    obtain ⟨rfl, named⟩ := of_decide_eq_true same
    obtain ⟨evaluated, evaluatedProperties, evaluatedNames, representsOf⟩ :=
      evaluatesProperties_of_denoteRecord host representation
        (forall₂_keeps_of_forall₂_sound_fields host representation env represented sounds
          primitivesSub globalsSub namesSub own) recordDenoted
    obtain ⟨_, functionEvaluated, calls⟩ :=
      env.bundled bundle member [] [] (by simp) (by simp) constructor emptyLowered
    simp only [List.nil_append, mask_nil] at functionEvaluated
    refine evaluates_call host functionEvaluated (.cons (.object evaluatedProperties) .nil)
      fun this ↦ ?_
    obtain ⟨result, called, holds⟩ :=
      calls evaluated (evaluatedNames.trans named.symm) (named ▸ covered.1) this
    exact ⟨result, called, representsOf result holds⟩
  cases carrier with
  | some _ =>
    cases type <;> try cases denoted
    exact recorded _ _ _ _ denoted
  | none =>
    cases type <;> try cases denoted
    case recordCons => exact recorded _ _ _ _ denoted
    rename_i expected
    change (if reference = expected then (do
        let interpreted ← interpretation.structure? expected
        let fieldValues ← Term.denoteFields interpretation _ fields interpreted.fields
        return fun values ↦ interpreted.make (fieldValues values)) else none) =
      some meaning at denoted
    split at denoted <;> [skip; cases denoted]
    rename_i same; subst same
    obtain ⟨interpreted, found, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, fieldsDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
    obtain ⟨evaluated, evaluatedProperties, fieldsRepresent⟩ :=
      evaluatesProperties_of_denoteFields host representation
        (forall₂_keeps_of_forall₂_sound_fields host representation env represented sounds
          primitivesSub globalsSub namesSub own) fieldsDenoted
    obtain ⟨_, called⟩ := env.structured reference interpreted found [] [] (by simp) (by simp)
    obtain ⟨_, functionEvaluated, calls⟩ := called constructor emptyLowered
    simp only [List.nil_append, mask_nil] at functionEvaluated
    exact evaluates_call host functionEvaluated (.cons (.object evaluatedProperties) .nil)
      (calls evaluated _ fieldsRepresent)

/-- The lowering keeps the meaning of a declaration of the theory applied to terms whose meanings it
keeps. -/
theorem soundAt_global {lowering : Effect.TermContext} {reference : Reference} {terms : List Term}
    (sound : ∀ term ∈ terms, SoundAt host representation lowering term) :
    SoundAt host representation lowering (.global reference terms) := by
  intro _ _ covered lowered
  simp only [Term.covered] at covered
  obtain ⟨expression, emptyLowered, ⟨rfl, rfl⟩ | ⟨_, bodies, loweredTerms, rfl⟩⟩ :=
    lowerBody_global lowered
  · refine lowers_expression host representation ?_
    intro _ _ _ _ _ globalsSub _ env _ _ _ _ type meaning denoted
    simp only [Term.globals, List.cons_subset] at globalsSub
    obtain ⟨⟨globalType, value⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨function, evaluated, representsFunction⟩ :=
      env.named _ globalsSub.1 [] [] (by simp) (by simp) globalType value expression looked
        emptyLowered
    simp only [List.nil_append, mask_nil] at evaluated
    cases globalType with
    | function domains codomain =>
      dsimp only at denoted; split at denoted <;> [skip; cases denoted]
      rename_i same; subst same
      obtain ⟨rfl, rfl⟩ := denoteApplied_unit_eq denoted
      exact evaluates_call host evaluated .nil representsFunction.2.2
    | _ => cases denoted
  · obtain ⟨expressions, rfl, sounds⟩ :=
      forall₂_sound_of_lowerTerms host representation sound bodies covered loweredTerms
    rw [combine_map]; refine lowers_expression host representation ?_
    intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
    simp only [Term.globals, List.cons_subset] at globalsSub
    obtain ⟨⟨globalType, value⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨function, evaluated, representsFunction⟩ :=
      env.named _ globalsSub.1 [] [] (by simp) (by simp) globalType value expression looked
        emptyLowered
    simp only [List.nil_append, mask_nil] at evaluated
    have keeps := forall₂_keeps_of_forall₂_sound host representation env represented sounds
      primitivesSub globalsSub.2 namesSub (ownNamesEach_of_ownNamesAll own)
    cases keeps with
    | nil =>
      change (if same : globalType = type then some (same ▸ fun _ ↦ value) else none) =
        some meaning at denoted
      split at denoted
      · rename_i same; subst same; cases denoted; exact ⟨function, evaluated, representsFunction⟩
      · cases denoted
    | cons first rest =>
      cases globalType with
      | function domains codomain =>
        dsimp only at denoted
        split at denoted <;> [skip; cases denoted]
        rename_i same; subst same
        obtain ⟨_, representsCall⟩ := representsFunction
        obtain ⟨_, evaluatedAll, calls⟩ := calls_of_denoteApplied host representation
          (.cons first rest) denoted
          (representsFunction_of_represents host representation representsCall)
        exact evaluates_call host evaluated evaluatedAll (by simpa using calls)
      | _ => cases denoted

end Translator.Certificate

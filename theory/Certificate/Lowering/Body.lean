/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Lowering.Sound

import Certificate.Lowering.Scope

import all Translator.Target.Effect.Declaration
import all Translator.Target.Effect.Term

/-!
# Body

The module proves what body the lowering gives a declaration of the theory, a structure, a list of
terms, and the call of a primitive, and states when the lowering keeps the meaning of a term, of
which it derives that the bodies that it gives the terms of a list keep their meanings.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- A context of lowering without readers is itself with its readers filtered. -/
theorem filter_readers {lowering : Effect.TermContext} (readers : lowering.readers = [])
    (keep : String × TypeScript.Expression → Bool) :
    { lowering with readers := lowering.readers.filter keep } = lowering := by
  cases lowering; cases readers; rfl

/-- A list of arguments satisfying {name}`Effect.unitAlone` is {lit}`[.unit]`. -/
theorem eq_unit_of_unitAlone {terms : List Term} (h : Effect.unitAlone terms = true) :
    terms = [.unit] := by
  cases terms with
  | nil => cases h
  | cons t rest =>
    cases rest with
    | cons _ _ => exact absurd h (by simp [Effect.unitAlone])
    | nil => cases t <;> first | rfl | exact absurd h (by simp [Effect.unitAlone])

/-- The lowering of a declaration of the theory without arguments gives the name of its value, the
one at the monad of the lowering where the module writes the function there. -/
theorem lowerBody_global_nil (lowering : Effect.TermContext) (reference : Reference) :
    Effect.lowerBody lowering (.global reference []) = .ok (.expression
      (Effect.memberOf lowering reference (if lowering.functions.contains (reference.module,
          Effect.valueNameOf (Effect.functionReferenceOf lowering.monad reference)) then
        Effect.valueNameOf (Effect.functionReferenceOf lowering.monad reference)
      else Effect.valueNameOf reference))) := by
  simp [Effect.lowerBody, Effect.unitAlone, Effect.lowerTerms, Effect.combine,
    Effect.expressionsOf, bind, Except.bind, pure, Except.pure]

/-- The lowering of a declaration of the theory applied to arguments calls the expression of the
declaration with the expressions of the arguments, where it has arguments, or with none where the
argument is the one value of the type of one value alone. -/
theorem lowerBody_global {lowering : Effect.TermContext} {reference : Reference}
    {terms : List Term} {body : TypeScript.Body}
    (lowered : Effect.lowerBody lowering (.global reference terms) = .ok body) :
    ∃ expression,
      Effect.lowerBody lowering (.global reference []) = .ok (.expression expression) ∧
      ((terms = [.unit] ∧ body = .expression (.call expression [])) ∨
        (terms ≠ [.unit] ∧ ∃ bodies, Effect.lowerTerms lowering terms = .ok bodies ∧
          body = Effect.combine bodies fun expressions ↦
            if bodies.isEmpty then expression else .call expression expressions)) := by
  have empty := lowerBody_global_nil lowering reference
  simp only [Effect.lowerBody] at lowered
  by_cases hUnit : Effect.unitAlone terms
  · obtain rfl := eq_unit_of_unitAlone hUnit
    simp only [Effect.unitAlone, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at lowered
    exact ⟨_, empty, .inl ⟨rfl, lowered.symm⟩⟩
  · simp only [hUnit, Bool.false_eq_true, ↓reduceIte, except_bind_eq_ok, pure, Except.pure,
      Except.ok.injEq] at lowered
    obtain ⟨bodies, loweredTerms, rfl⟩ := lowered
    exact ⟨_, empty, .inr ⟨fun h ↦ hUnit (by simp [h, Effect.unitAlone]), bodies, loweredTerms,
      rfl⟩⟩

/-- The lowering of a structure gives the call of a constructor on the object of the expressions of
its fields, the constructor that the lowering of the structure without fields calls. -/
theorem lowerBody_construct {lowering : Effect.TermContext} {reference : Reference}
    {carrier : Option TypeTerm} {fields : List (String × Term)} {body : TypeScript.Body}
    (lowered : Effect.lowerBody lowering (.construct reference carrier fields) = .ok body) :
    ∃ bodies constructor, Effect.lowerFields lowering fields = .ok bodies ∧
      Effect.lowerBody lowering (.construct reference none []) =
        .ok (.expression (.call constructor [.object []])) ∧
      body = Effect.combine bodies fun expressions ↦
        .call constructor
          [.object (List.zipWith (.mk none) (fields.map (·.1)) expressions)] := by
  simp only [Effect.lowerBody, except_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at lowered
  obtain ⟨bodies, loweredFields, rfl⟩ := lowered
  exact ⟨bodies, _, loweredFields, by
    simp [Effect.lowerBody, Effect.lowerFields, Effect.combine, Effect.expressionsOf, bind,
      Except.bind, pure, Except.pure], rfl⟩

/-- Applying an operation that computes its result to expressions that keep the meanings of its
arguments computes the denoted application. -/
theorem computes_of_denoteApplied {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types} {primitive : Primitive}
    {expression : TypeScript.Expression} :
    ∀ {terms : List Term} {expressions accumulated : List TypeScript.Expression}
      {domains : SemanticTypes} {codomain : SemanticType}
      {f : context.Denotation interpretation.types →
        domains.Denotation interpretation.types (codomain.Denotation interpretation.types)}
      {meaning},
    List.Forall₂ (Keeps host representation environment context values) terms expressions →
    Term.denoteApplied interpretation context terms domains codomain f = some meaning →
    ComputesOp host representation primitive environment domains codomain (f values) accumulated →
    Writes primitive (accumulated ++ expressions) expression →
    Computes host representation environment expression codomain (meaning values)
  | [], [], _, .nil, _, _, _, .nil, denoted, computes, writes => by
    cases denoted; exact computes expression (by simpa using writes)
  | _ :: _, _ :: _, _, .cons domain _, _, _, _, .cons keep restKeeps, denoted, computes,
    writes => by
    obtain ⟨argumentMeaning, argumentDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    exact computes_of_denoteApplied restKeeps denoted
      (computes _ _ (keep domain argumentMeaning argumentDenoted))
      (by simpa [List.append_assoc] using writes)
  | [], [], _, .cons _ _, _, _, _, _, denoted, _, _
  | _ :: _, _ :: _, _, .nil, _, _, _, _, denoted, _, _ => by cases denoted

/-- The expression that the rule of a primitive other than the rational literal writes from
expressions that keep the meanings of the arguments keeps the meaning of the application, given
the assumption of the primitive. -/
theorem keeps_primitive {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types} {primitive : Primitive} {terms : List Term}
    {expressions : List TypeScript.Expression} {expression : TypeScript.Expression}
    (literal : primitive ≠ .rationalLiteral)
    (keeps : List.Forall₂ (Keeps host representation environment context values) terms
      expressions)
    (writes : Writes primitive expressions expression)
    (assumed : Assumption host representation primitive) :
    Keeps host representation environment context values (.primitive primitive terms)
      expression := by
  intro type meaning denoted
  change (if primitive = .rationalLiteral then _ else _) = some meaning at denoted
  simp only [literal, ↓reduceIte] at denoted
  simp only [Assumption, literal, ↓reduceIte] at assumed
  obtain ⟨inferred, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  obtain ⟨⟨domains, operation⟩, signed, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  exact computes_of_denoteApplied host representation keeps denoted
    (assumed inferred type domains operation signed environment) writes

/-- The lowering of a list of terms lowers its first term and then the rest. -/
theorem lowerTerms_cons {lowering : Effect.TermContext} {term : Term} {rest : List Term}
    {bodies : List TypeScript.Body}
    (lowered : Effect.lowerTerms lowering (term :: rest) = .ok bodies) :
    ∃ body others, Effect.lowerBody lowering term = .ok body ∧
      Effect.lowerTerms lowering rest = .ok others ∧ bodies = body :: others := by
  simp only [Effect.lowerTerms, except_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at lowered
  obtain ⟨body, loweredTerm, others, loweredRest, rfl⟩ := lowered
  exact ⟨body, others, loweredTerm, loweredRest, rfl⟩

/-- Applying a function to {name}`Term.unit` alone means it takes {name}`SemanticType.unit` alone
and evaluates to its value at {lit}`()`. -/
theorem denoteApplied_unit_eq {context : Context} {domains : SemanticTypes}
    {codomain : SemanticType}
    {f : context.Denotation interpretation.types →
      domains.Denotation interpretation.types (codomain.Denotation interpretation.types)}
    {meaning : context.Denotation interpretation.types → codomain.Denotation interpretation.types}
    (denoted : Term.denoteApplied interpretation context [.unit] domains codomain f =
      some meaning) :
    ∃ h : domains = .cons .unit .nil,
      meaning = fun values ↦ (h ▸ f values) () := by
  cases domains with
  | nil => cases denoted
  | cons domain rest =>
    cases rest with
    | cons _ _ => obtain ⟨_, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
    | nil =>
      obtain ⟨_, uDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
      cases domain <;> cases uDenoted; exact ⟨rfl, rfl⟩

/-- A reference lowered through {name}`Effect.memberOf` is either an imported symbol or, in a
module, an identifier among the names that may be read in its module. -/
private theorem reads_of_memberOf {lowering : Effect.TermContext} {reference : Reference}
    {member : String} {names : List String}
    (memberIn : ∀ module, lowering.module = some module → member ∈ names) :
    (∃ symbol, Effect.memberOf lowering reference member = .symbol symbol) ∨
      ∃ name ∈ names,
        lowering.module.any (fun written ↦ @decide (reference.module = written) (nameDecEq _ _)) ∧
          Effect.memberOf lowering reference member = .identifier name := by
  cases h : lowering.module with
  | none =>
    simp only [Effect.memberOf, h]
    exact .inl ⟨_, rfl⟩
  | some module =>
    simp only [Effect.memberOf, h, Effect.theoryMemberOf, Option.any_some]
    split
    · rename_i inModule
      exact .inr ⟨member, memberIn module h,
        @decide_eq_true _ (nameDecEq _ _) (beq_iff_eq.mp inModule), rfl⟩
    · exact .inl ⟨_, rfl⟩

/-- The expression that the lowering gives a declaration of the theory is a name that the file
imports, or, in the module of the declaration, a name among those that the expression of the
declaration may read there. -/
theorem reads_of_lowerBody_global {lowering : Effect.TermContext} {reference : Reference}
    {expression : TypeScript.Expression}
    (lowered : Effect.lowerBody lowering (.global reference []) = .ok (.expression expression)) :
    (∃ symbol, expression = .symbol symbol) ∨ ∃ name ∈ reference.valueNames,
      lowering.module.any (fun written ↦ @decide (reference.module = written) (nameDecEq _ _)) ∧
        expression = .identifier name := by
  simp only [Effect.lowerBody, Effect.unitAlone, Bool.false_eq_true, ↓reduceIte, Effect.lowerTerms,
    bind, Except.bind, pure, Except.pure, List.isEmpty_nil, Except.ok.injEq, Effect.combine,
    Effect.expressionsOf, TypeScript.Body.expression.injEq] at lowered
  subst lowered
  exact reads_of_memberOf fun _ _ ↦ by
    split
    · cases lowering.monad with
      | none => simp [Reference.valueNames, Effect.functionReferenceOf]
      | some m => cases m <;> simp [Reference.valueNames, Effect.functionReferenceOf]
    · simp [Reference.valueNames]

/-- The constructor that the lowering calls on the object of the fields of a structure is a name
that the file imports, or, in the module of the structure, a name among those that the expression
of the structure may read there. -/
theorem reads_of_lowerBody_construct {lowering : Effect.TermContext} {reference : Reference}
    {constructor : TypeScript.Expression}
    (lowered : Effect.lowerBody lowering (.construct reference none []) =
      .ok (.expression (.call constructor [.object []]))) :
    (∃ symbol, constructor = .symbol symbol) ∨ ∃ name ∈ reference.constructorNames,
      lowering.module.any (fun written ↦ @decide (reference.module = written) (nameDecEq _ _)) ∧
        constructor = .identifier name := by
  simp only [Effect.lowerBody, Effect.lowerFields, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq, Effect.combine, Effect.expressionsOf, TypeScript.Body.expression.injEq,
    TypeScript.Expression.call.injEq] at lowered
  obtain ⟨rfl, -⟩ := lowered
  exact reads_of_memberOf fun _ h ↦ by simp only [h]; split <;> simp [Reference.constructorNames]

/-- Tells whether the lowering without readers keeps the meaning of a covered term: the body that
it gives the term keeps it, in the place of the body of a function and of an expression alike. -/
def SoundAt (lowering : Effect.TermContext) (term : Term) : Prop :=
  ∀ block body, term.covered block → Effect.lowerBody lowering term = .ok body →
    Lowers host representation lowering block term body

/-- The bodies that the lowering gives covered terms, each of which it keeps the meaning of, are
expressions that keep their meanings. -/
theorem forall₂_sound_of_lowerTerms {lowering : Effect.TermContext} :
    ∀ {terms : List Term}, (∀ term ∈ terms, SoundAt host representation lowering term) →
      ∀ (bodies : List TypeScript.Body), Term.coveredAll terms →
      Effect.lowerTerms lowering terms = .ok bodies →
      ∃ expressions, bodies = expressions.map .expression ∧
        List.Forall₂ (Sound host representation lowering) terms expressions
  | [], _, _, _, lowered => by
    simp only [Effect.lowerTerms, pure, Except.pure, Except.ok.injEq] at lowered
    subst lowered; exact ⟨[], rfl, .nil⟩
  | term :: _, sound, _, covered, lowered => by
    simp only [Term.coveredAll, Bool.and_eq_true] at covered
    obtain ⟨body, bodies, loweredTerm, loweredRest, rfl⟩ := lowerTerms_cons lowered
    obtain ⟨expression, rfl, termSound⟩ := expression_of_lowers host representation
      ((List.forall_mem_cons.mp sound).1 false body covered.1 loweredTerm)
    obtain ⟨expressions, rfl, sounds⟩ := forall₂_sound_of_lowerTerms
      (List.forall_mem_cons.mp sound).2 bodies covered.2 loweredRest
    exact ⟨expression :: expressions, rfl, .cons termSound sounds⟩

/-- The bodies that the lowering gives the covered values of the fields of a structure, each of
which it keeps the meaning of, are expressions whose properties keep their meanings, each by the
name of its field. -/
theorem forall₂_sound_of_lowerFields {lowering : Effect.TermContext} :
    ∀ {fields : List (String × Term)},
      (∀ field ∈ fields, SoundAt host representation lowering field.2) →
      ∀ (bodies : List TypeScript.Body),
      Term.coveredFields fields → Effect.lowerFields lowering fields = .ok bodies →
      ∃ expressions, bodies = expressions.map .expression ∧
        List.Forall₂ (fun field property ↦ ∃ expression, property = .mk none field.1 expression ∧
          Sound host representation lowering field.2 expression) fields
          (List.zipWith (TypeScript.Property.mk none) (fields.map (·.1)) expressions)
  | [], _, _, _, lowered => by
    simp only [Effect.lowerFields, pure, Except.pure, Except.ok.injEq] at lowered
    subst lowered; exact ⟨[], rfl, .nil⟩
  | (_, term) :: _, sound, _, covered, lowered => by
    simp only [Term.coveredFields, Bool.and_eq_true] at covered
    simp only [Effect.lowerFields, except_bind_eq_ok, pure, Except.pure, Except.ok.injEq] at lowered
    obtain ⟨body, loweredTerm, bodies, loweredRest, rfl⟩ := lowered
    obtain ⟨expression, rfl, termSound⟩ := expression_of_lowers host representation
      ((List.forall_mem_cons.mp sound).1 false body covered.1 loweredTerm)
    obtain ⟨expressions, rfl, sounds⟩ := forall₂_sound_of_lowerFields
      (List.forall_mem_cons.mp sound).2 bodies covered.2 loweredRest
    exact ⟨expression :: expressions, rfl, .cons ⟨_, rfl, termSound⟩ sounds⟩

end Translator.Certificate

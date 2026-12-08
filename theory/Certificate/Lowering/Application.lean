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
# Application

The module proves that the lowering keeps the meaning of an application wherever it keeps the
meanings of its subterms: the call of a function on its arguments, and a primitive applied to terms,
the choice between two blocks among them.

## Argument

The module proves that expressions that keep the meanings of the arguments of a term evaluate to
values that represent their meanings: the elements of an array, the arguments of a call of a
function that a value represents, and the properties of an object that hold the fields of a
structure or of a record.

## Data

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

/-- The expressions of the terms of a list that keep their meanings keep them in an environment
that meets the assumptions of the terms and represents a context. -/
theorem forall₂_keeps_of_forall₂_sound {lowering environment context values} :
    ∀ {terms : List Term} {expressions : List TypeScript.Expression},
    EnvAssumptions host representation lowering (Term.primitivesAll terms) (Term.globalsAll terms)
      (Term.boundNamesAll terms) environment →
    RepresentsContextOn host representation (fun n ↦ Term.mentionsAll n terms = true)
      environment context values →
    List.Forall₂ (Sound host representation lowering) terms expressions →
    Effect.ownNamesEach (context.map (·.1)) terms →
    List.Forall₂ (Keeps host representation environment context values) terms expressions
  | [], [], _, _, .nil, _ => .nil
  | _ :: _, _ :: _, env, represented, .cons sound sounds, own => by
    simp only [Effect.ownNamesEach, Bool.and_eq_true] at own
    exact .cons (sound _ env.sub _ _ represented.sub own.1)
      (forall₂_keeps_of_forall₂_sound env.sub represented.sub sounds own.2)

/-- The values of the fields of a structure whose expressions keep their meanings keep them in an
environment that meets the assumptions of the values and represents a context. -/
theorem forall₂_keeps_of_forall₂_sound_fields {lowering environment context values} :
    ∀ {fields : List (String × Term)} {properties : List TypeScript.Property},
    EnvAssumptions host representation lowering (Term.primitivesFields fields)
      (Term.globalsFields fields) (Term.boundNamesFields fields) environment →
    RepresentsContextOn host representation (fun n ↦ Term.mentionsFields n fields = true)
      environment context values →
    List.Forall₂ (fun field property ↦ ∃ expression, property = .mk none field.1 expression ∧
      Sound host representation lowering field.2 expression) fields properties →
    Effect.ownNamesFields (context.map (·.1)) fields →
    List.Forall₂ (fun field property ↦ ∃ expression, property = .mk none field.1 expression ∧
      Keeps host representation environment context values field.2 expression) fields properties
  | [], [], _, _, .nil, _ => .nil
  | _ :: _, _ :: _, env, represented, .cons ⟨expression, equal, sound⟩ sounds, own => by
    simp only [Effect.ownNamesFields, Bool.and_eq_true] at own
    exact .cons ⟨expression, equal, sound _ env.sub _ _ represented.sub own.1⟩
      (forall₂_keeps_of_forall₂_sound_fields env.sub represented.sub sounds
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
    obtain ⟨rest, restDenoted, ⟨⟩⟩ := Option.bind_eq_some_iff.mp denoted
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
    rw [Term.denoteFields_cons] at denoted
    split at denoted <;> [subst_vars; cases denoted]
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨restMeaning, restDenoted, ⟨⟩⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨value, evaluated, represents⟩ := keeps type firstMeaning firstDenoted
    obtain ⟨rest, evaluatedRest, representsRest⟩ :=
      evaluatesProperties_of_denoteFields keepsRest restDenoted
    exact ⟨(_, value) :: rest, .cons evaluated evaluatedRest, rfl, represents, representsRest⟩
  | _ :: _, _ :: _, [], _, _, denoted => by cases denoted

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
      rw [Term.denoteRecord_cons] at denoted
      split at denoted <;> [subst_vars; cases denoted]
      obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨restMeaning, restDenoted, ⟨⟩⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨value, evaluated, represents⟩ := keep type firstMeaning firstDenoted
      obtain ⟨rest, evaluatedRest, named, representsRest⟩ :=
        evaluatesProperties_of_denoteRecord keepsRest restDenoted
      refine ⟨(name, value) :: rest, .cons evaluated evaluatedRest, by simp [named], ?_⟩
      intro object holds
      exact ⟨⟨value, holds _ List.mem_cons_self, represents⟩,
        representsRest object fun entry member ↦ holds entry (List.mem_cons_of_mem _ member)⟩
    | _ => cases denoted

end Translator.Certificate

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
  intro _ env _ _ represented own type meaning denoted
  cases type <;> try cases denoted
  obtain ⟨evaluated, evaluatedAll, represents⟩ := evaluatesAll_of_denoteElements host
    representation (forall₂_keeps_of_forall₂_sound host representation env.sub represented
      sounds (ownNamesEach_of_ownNamesAll own)) denoted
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
  intro _ env _ _ represented own type meaning denoted
  rcases index with _ | _ | index <;> [skip; skip; cases denoted]
  all_goals
    obtain ⟨_, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    split at denoted <;> [skip; cases denoted]
    obtain ⟨_, tupleDenoted, ⟨⟩⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, evaluated, first, second, rfl, firstRep, secondRep⟩ :=
      sound _ env _ _ represented own _ _ tupleDenoted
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
  intro _ env _ _ rep own type meaning denoted
  obtain ⟨wholeType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  cases wholeType <;> try cases denoted
  case product | recordCons =>
    obtain ⟨⟨_, _⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, wd, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    split at denoted <;> [subst_vars; skip] <;> cases denoted
    obtain ⟨_, e, r⟩ := sound _ env _ _ rep own _ _ wd
    obtain ⟨f, h, fr⟩ := property_of_field? host representation looked r
    exact ⟨f, .member e h, fr⟩
  obtain ⟨interp, found, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  obtain ⟨⟨_, _⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  obtain ⟨_, wd, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  split at denoted <;> [subst_vars; skip] <;> cases denoted
  obtain ⟨_, e, r⟩ := sound _ env _ _ rep own _ _ wd
  obtain ⟨fieldsHeld, _⟩ := env.declarations.2.1 _ interp found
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
    intro _ env _ _ rep own type meaning denoted
    simp only [Effect.ownNames, Bool.and_eq_true] at own
    cases type <;> try cases denoted
    rename_i tf ft st
  on_goal 1 => cases tf <;> try cases denoted
  on_goal 2 =>
    rw [Term.denote_pair] at denoted
    split at denoted <;> [subst_vars; cases denoted]
  all_goals
    obtain ⟨_, fd, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, sd, ⟨⟩⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨fv, fe, fr⟩ := fs _ env.sub _ _ rep.sub own.1 _ _ fd
    obtain ⟨sv, se, sr⟩ := ss _ env.sub _ _ rep.sub (ownNames_append own.2) _ _ sd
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
  intro environment env context values represented own type meaning denoted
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
        (forall₂_keeps_of_forall₂_sound_fields host representation env represented sounds own)
        recordDenoted
    obtain ⟨_, functionEvaluated, calls⟩ :=
      env.declarations.2.2 bundle member constructor emptyLowered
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
    rw [Term.denote_construct_named] at denoted
    split at denoted <;> [subst_vars; cases denoted]
    obtain ⟨interpreted, found, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, fieldsDenoted, ⟨⟩⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨evaluated, evaluatedProperties, fieldsRepresent⟩ :=
      evaluatesProperties_of_denoteFields host representation
        (forall₂_keeps_of_forall₂_sound_fields host representation env represented sounds own)
        fieldsDenoted
    obtain ⟨_, called⟩ := env.declarations.2.1 _ interpreted found
    obtain ⟨_, functionEvaluated, calls⟩ := called constructor emptyLowered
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
    intro _ env _ _ _ _ type meaning denoted
    obtain ⟨⟨globalType, value⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨function, evaluated, representsFunction⟩ := env.declarations.1 _ List.mem_cons_self
      globalType value expression looked emptyLowered
    cases globalType with
    | function domains codomain =>
      dsimp only at denoted; split at denoted <;> [subst_vars; cases denoted]
      obtain ⟨rfl, rfl⟩ := denoteApplied_unit_eq denoted
      exact evaluates_call host evaluated .nil representsFunction.2.2
    | _ => cases denoted
  · obtain ⟨expressions, rfl, sounds⟩ :=
      forall₂_sound_of_lowerTerms host representation sound bodies covered loweredTerms
    rw [combine_map]; refine lowers_expression host representation ?_
    intro _ env _ _ represented own type meaning denoted
    obtain ⟨⟨globalType, value⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨function, evaluated, representsFunction⟩ := env.declarations.1 _ List.mem_cons_self
      globalType value expression looked emptyLowered
    have keeps := forall₂_keeps_of_forall₂_sound host representation env.sub represented sounds
      (ownNamesEach_of_ownNamesAll own)
    cases keeps with
    | nil =>
      dsimp only at denoted
      split at denoted
      · rename_i same; subst same; cases denoted; exact ⟨function, evaluated, representsFunction⟩
      · cases denoted
    | cons first rest =>
      cases globalType with
      | function domains codomain =>
        dsimp only at denoted
        split at denoted <;> [subst_vars; cases denoted]
        obtain ⟨_, representsCall⟩ := representsFunction
        obtain ⟨_, evaluatedAll, calls⟩ := calls_of_denoteApplied host representation
          (.cons first rest) denoted
          (representsFunction_of_represents host representation representsCall)
        exact evaluates_call host evaluated evaluatedAll (by simpa using calls)
      | _ => cases denoted

end Translator.Certificate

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
      cases function <;> try simp [Term.covered] at covered
      rename_i args
      cases args <;> simp_all [Term.covered]
    simp only [Effect.lowerBody, Effect.unitAlone, Bool.false_eq_true, ↓reduceIte,
      Effect.lowerTerms, bind, Except.bind, pure, Except.pure, List.isEmpty_nil,
      Effect.combine, Effect.expressionsOf, Except.ok.injEq] at lowered
    subst lowered
    refine lowers_expression host representation ?_
    intro _ env _ _ _ _ type meaning denoted
    obtain ⟨functionType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨functionMeaning, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    split at denoted <;> [subst_vars; skip] <;> cases denoted
    obtain ⟨⟨globalType, value⟩, looked, functionDenoted⟩ :=
      Option.bind_eq_some_iff.mp functionDenoted
    dsimp only at functionDenoted
    split at functionDenoted <;> [subst_vars; skip] <;> cases functionDenoted
    obtain ⟨_, evaluated, calls⟩ :=
      env.declarations.1 _ List.mem_cons_self globalType value _ looked (lowerBody_global_nil _ _)
    exact evaluates_call host evaluated .nil fun this ↦ by simpa using calls this [] (.inr rfl)
  | cons first rest =>
    simp only [Term.covered, Bool.and_eq_true] at covered
    simp only [Effect.lowerBody] at lowered
    by_cases hUnit : Effect.unitAlone (first :: rest)
    · obtain ⟨rfl, rfl⟩ := List.cons.inj (eq_unit_of_unitAlone hUnit)
      simp only [Effect.unitAlone, ↓reduceIte, except_bind_eq_ok, pure, Except.pure,
        Except.ok.injEq] at lowered
      obtain ⟨functionBody, loweredFunction, _, rfl, rfl⟩ := lowered
      obtain ⟨_, rfl, functionSound⟩ := expression_of_lowers host representation
        (soundFunction false functionBody covered.1 loweredFunction)
      refine lowers_expression host representation ?_
      intro _ env _ _ represented own type meaning denoted
      simp only [Effect.ownNames, Effect.ownNamesAll, Bool.and_true] at own
      obtain ⟨functionType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨functionMeaning, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨_, functionEvaluated, functionRepresents⟩ :=
        functionSound _ env.sub _ _ represented.sub own _ _ functionDenoted
      cases functionType with
      | function domains codomain =>
        dsimp only at denoted; split at denoted <;> [subst_vars; cases denoted]
        obtain ⟨rfl, rfl⟩ := denoteApplied_unit_eq denoted
        exact evaluates_call host functionEvaluated .nil functionRepresents.2
      | morphism domain codomain =>
        obtain ⟨_, uDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        cases domain <;> cases uDenoted
        split at denoted <;> [subst_vars; skip] <;> cases denoted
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
      intro _ env _ _ represented own type meaning denoted
      simp only [Effect.ownNames, Bool.and_eq_true] at own
      obtain ⟨functionType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨functionMeaning, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨_, functionEvaluated, functionRepresents⟩ :=
        functionSound _ env.sub _ _ represented.sub own.1 _ _ functionDenoted
      have keeps := forall₂_keeps_of_forall₂_sound host representation env.sub represented.sub
        argumentsSound
          (ownNamesEach_of_ownNamesAll (ownNamesAll_mono (List.subset_append_right _ _) own.2))
      cases functionType with
      | function domains codomain =>
        dsimp only at denoted
        split at denoted <;> [subst_vars; cases denoted]
        obtain ⟨_, evaluatedAll, calls⟩ := calls_of_denoteApplied host representation keeps
          denoted (representsFunction_of_represents host representation functionRepresents)
        exact evaluates_call host functionEvaluated evaluatedAll (by simpa using calls)
      | morphism domain codomain =>
        rcases keeps with _ | ⟨firstKeeps, _ | _⟩ <;> [skip; cases denoted]
        obtain ⟨argumentMeaning, argumentDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        split at denoted <;> [subst_vars; skip] <;> cases denoted
        obtain ⟨argumentValue, argumentEvaluated, argumentRepresents⟩ :=
          firstKeeps domain argumentMeaning argumentDenoted
        exact evaluates_call host functionEvaluated (.cons argumentEvaluated .nil) fun this ↦ by
          cases domain <;>
            first
            | exact functionRepresents.1 this argumentValue _ [] argumentRepresents
            | exact functionRepresents this argumentValue _ [] argumentRepresents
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
      rcases terms with _ | ⟨⟨⟩, _ | _⟩ <;> simp [Term.covered] at covered ⊢
    cases loweredTerms
    obtain ⟨expression, writes, rfl⟩ := ruleBodyOf_eq ((appliedOf_map _ [_]).symm.trans lowered)
    refine lowers_expression host representation ?_
    intro _ env _ _ _ _ type meaning denoted
    cases type <;> cases denoted
    exact env.assumed _ List.mem_cons_self _ n expression writes
  have generic : Term.coveredAll terms →
      Lowers host representation lowering block (.primitive primitive terms) body := by
    intro coveredAll
    obtain ⟨expressions, rfl, sounds⟩ :=
      forall₂_sound_of_lowerTerms host representation sound bodies coveredAll loweredTerms
    obtain ⟨expression, writes, rfl⟩ := ruleBodyOf_eq ((appliedOf_map _ _).symm.trans lowered)
    refine lowers_expression host representation ?_
    intro _ env _ _ represented own type meaning denoted
    exact keeps_primitive host representation literal (forall₂_keeps_of_forall₂_sound host
      representation env.sub represented sounds (ownNamesEach_of_primitive own)) writes
      (env.assumed primitive List.mem_cons_self) type meaning denoted
  by_cases hCond : primitive = .booleanCond
  · subst hCond
    rcases terms with _ | ⟨condition, _ | ⟨whenTrue, _ | ⟨whenFalse, _ | _⟩⟩⟩
    all_goals try exact generic covered
    simp only [Term.covered, Bool.and_eq_true] at covered
    obtain ⟨condBody, _, loweredCond, loweredBranches, rfl⟩ := lowerTerms_cons loweredTerms
    obtain ⟨trueBody, _, loweredTrue, loweredLast, rfl⟩ := lowerTerms_cons loweredBranches
    obtain ⟨falseBody, _, loweredFalse, loweredNone, rfl⟩ := lowerTerms_cons loweredLast
    cases loweredNone
    obtain ⟨condExpression, rfl, condSound⟩ := expression_of_lowers host representation
      (sound condition (by simp) false condBody covered.1.1 loweredCond)
    have trueLowers := sound whenTrue (by simp) _ trueBody covered.1.2 loweredTrue
    have falseLowers := sound whenFalse (by simp) _ falseBody covered.2 loweredFalse
    have sound : ∀ expression, Writes .booleanCond
        [condExpression, Effect.expressionOf trueBody, Effect.expressionOf falseBody] expression →
        Sound host representation lowering
          (.primitive .booleanCond [condition, whenTrue, whenFalse]) expression := by
      intro _ writes _ env _ _ represented own
      replace own := ownNamesEach_of_primitive own
      simp only [Effect.ownNamesEach, Bool.and_eq_true, Bool.and_true] at own
      exact keeps_primitive host representation (by decide)
        (.cons (condSound _ env.sub _ _ represented.sub own.1)
        (.cons (trueLowers.2.2 _ env.sub _ _ represented.sub own.2.1)
        (.cons (falseLowers.2.2 _ env.sub _ _ represented.sub own.2.2) .nil))) writes
        (env.assumed .booleanCond List.mem_cons_self)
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
      intro environment env context values represented own type meaning denoted
      obtain ⟨v, ev, rep⟩ := sound _ writes_booleanCond environment env context values represented
        own type meaning denoted
      have unmasked : mask (declaredNames []) environment = environment := mask_nil _
      cases ev with
      | conditionalTrue condE branchE | conditionalFalse condE branchE =>
        exact ⟨v, .callParenthesized (.call (by simp) (by simp) .arrow .nil (.closure rfl
          (.block (.ifElse (by simpa only [List.nil_append, unmasked] using condE)
            (by simpa only [List.nil_append, unmasked, cond, Effect.statementsOf] using
              evaluatesStatements_of_evaluates host branchE))))), rep⟩
  · exact generic (by cases primitive <;> first | exact covered | contradiction)

end Translator.Certificate

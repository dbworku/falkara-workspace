/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Implementation.Parameter
public import Translator.Target.Effect.Body

import Certificate.Implementation.Shape
import Certificate.Lowering

import all Translator.Target.Effect.Body
import all Translator.Target.Effect.Shape
import all Translator.Target.Effect.Term

/-!
# Curried

The module proves that a value whose call without one argument gives a function that calls another
value with it represents the function that takes that argument alone, and that the declaration of a
function that a stream pipes into gives such a value.

## Implementation Notes

A function whose last parameter is a stream returns, where the stream is {lit}`undefined`, a
function that waits for the stream, and the lowered body otherwise. The theorem of the call with
every argument claims the call with the stream, which a value of the host represents and so is never
{lit}`undefined`, and the theorem of the call without the stream claims the call that gives
{lit}`undefined` for it, the value that represents the one value of the type of one value, or no
argument at all.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- Parameters that bind names in order bind the same names to arguments and to the arguments
followed by {lit}`undefined`. -/
theorem bindParameters?_append_undefined_of_named :
    ∀ {names : List String} {parameters : List TypeScript.Parameter} {arguments : List Value},
      Named names parameters →
      bindParameters? parameters (arguments ++ [.undefined]) = bindParameters? parameters arguments
  | [], [], _, .nil => rfl
  | _ :: _, _ :: _, [], .cons ⟨_, rfl⟩ _ => by simp [bindParameters?]
  | _ :: _, _ :: _, _ :: _, .cons ⟨_, rfl⟩ rest => by
    simp only [List.cons_append, bindParameters?, List.headD_cons, List.tail_cons,
      bindParameters?_append_undefined_of_named rest]

/-- Distinct names bound in order to as many arguments before an environment are each bound to its
argument. -/
theorem lookup_zip_reverse_of_nodup :
    ∀ {names : List String} {arguments : List Value} {environment : Environment},
      names.Nodup → names.length = arguments.length →
      List.Forall₂ (fun name argument ↦
        ((names.zip arguments).reverse ++ environment).lookup name = some argument) names arguments
  | [], [], _, _, _ => .nil
  | _ :: _, [], _, _, length | [], _ :: _, _, _, length => by simp at length
  | name :: names, argument :: arguments, environment, nodup, length => by
    obtain ⟨absent, distinct⟩ := List.nodup_cons.mp nodup
    have shifted : ((name :: names).zip (argument :: arguments)).reverse ++ environment =
        (names.zip arguments).reverse ++ (name, argument) :: environment := by
      simp [List.zip_cons_cons, List.reverse_cons, List.append_assoc]
    rw [shifted]
    refine .cons ?_ (lookup_zip_reverse_of_nodup distinct (by simpa using length))
    rw [lookup_append_of_absent fun entry member same ↦ absent (by
      obtain ⟨key, _⟩ := entry
      exact same ▸ (List.of_mem_zip (List.mem_reverse.mp member)).1)]
    simp [List.lookup]

/-- Names that an environment binds to values evaluate, in order, to the values. -/
theorem evaluatesAll_map_identifier_of_forall₂ {environment : Environment} :
    ∀ {names : List String} {values : List Value},
      List.Forall₂ (fun name value ↦ environment.lookup name = some value) names values →
      EvaluatesAll host environment (names.map .identifier) values
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons looked rest =>
    .cons (.identifier looked) (evaluatesAll_map_identifier_of_forall₂ rest)

/-- A callback that forwards any single argument (with trailing arguments) or a zero-argument
call for {name}`SemanticType.unit` to a represented unary function represents that unary
function. -/
theorem represents_unary_of_forwards {callback : Value} {domain result : SemanticType}
    {g : domain.Denotation interpretation.types → result.Denotation interpretation.types}
    (forwards : ∀ argument x, Represents host representation domain argument x →
      ∀ args, ((∃ extra, args = argument :: extra) ∨ (argument = .undefined ∧ args = [])) →
        ∀ this, ∃ value, Calls host callback this args value ∧
          Represents host representation result value (g x)) :
    Represents host representation (.unary domain result) callback g := by
  have hRf : RepresentsFunction host representation (.cons domain .nil) true callback [] result
      (Represents host representation result) g :=
    fun argument x argumentRepresents this' extra' _ ↦
      forwards argument x argumentRepresents (argument :: extra') (.inl ⟨extra', rfl⟩) this'
  cases domain with
  | unit => exact ⟨hRf, fun this' ↦ forwards .undefined () rfl [] (.inr ⟨rfl, rfl⟩) this'⟩
  | _ => exact hRf

/-- Calling a {lit}`(piped) => name(...exprs)` closure forwards {lit}`argument` (or {lit}`undefined`
on a zero-argument call) to {lit}`self`. -/
theorem calls_piped_callback {captured : Environment} {name : String}
    {exprs : List TypeScript.Expression} {self argument value : Value} {args values : List Value}
    (looked : (("piped", argument) :: captured).lookup name = some self)
    (evals : EvaluatesAll host (("piped", argument) :: captured) exprs values)
    (called : Calls host self .undefined values value)
    (hArgs : (∃ extra, args = argument :: extra) ∨ (argument = .undefined ∧ args = []))
    (this : Value) :
    Calls host (.closure captured [.mk (.identifier "piped") none]
      (.expression (.call (.identifier name) exprs))) this args value :=
  .closure (bound := [("piped", argument)])
    (by rcases hArgs with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [bindParameters?, bind?])
    (.expression (.call (fun _ _ h ↦ nomatch h) (fun _ h ↦ nomatch h) (.identifier looked) evals
      called))

/-- A value whose call with all arguments but the first gives a function that calls another value
with the first argument before them represents the function that takes the first parameter last,
where the other value represents the function. -/
theorem representsFunction_dataLastDenotation {declared self : Value}
    {first result : SemanticType} {count : ℕ}
    (calls : ∀ (given : List Value) this, given.length = count →
      ∃ callback, Calls host declared this given callback ∧
        ∀ argument args value, Calls host self .undefined (argument :: given) value →
          ((∃ extra, args = argument :: extra) ∨ (argument = .undefined ∧ args = [])) →
          ∀ this, Calls host callback this args value) :
    ∀ {rest : List SemanticType} {given : List Value}
      {g : first.Denotation interpretation.types →
        (SemanticTypes.ofList rest).Denotation interpretation.types
          (result.Denotation interpretation.types)},
      given.length + rest.length = count →
      (∀ argument x, Represents host representation first argument x →
        RepresentsFunction host representation (.ofList rest) true self (argument :: given) result
          (Represents host representation result) (g x)) →
      RepresentsFunction host representation (.ofList rest) false declared given
        (.unary first result) (Represents host representation (.unary first result))
        (dataLastDenotation g)
  | [], given, _, length, represents => fun this extra narrow ↦ by
    obtain rfl : extra = [] := narrow.resolve_left Bool.false_ne_true
    obtain ⟨callback, called, forwards⟩ := calls given this (by simpa using length)
    refine ⟨callback, by simpa using called, represents_unary_of_forwards host representation
      fun argument x argumentRepresents args hArgs this' ↦ ?_⟩
    obtain ⟨value, selfCalled, valueRepresents⟩ :=
      represents argument x argumentRepresents .undefined [] (.inl rfl)
    exact ⟨value, forwards argument args value (by simpa using selfCalled) hArgs this',
      valueRepresents⟩
  | _ :: _, given, _, length, represents => fun argument y argumentRepresents ↦
    representsFunction_dataLastDenotation calls (given := given ++ [argument])
      (by simp at length ⊢; omega)
      fun first x firstRepresents ↦ represents first x firstRepresents argument y argumentRepresents

/-- A value whose call with all arguments but the last and then nothing or {lit}`undefined` gives a
function that calls another value with the last argument after them represents the function that
takes the last parameter alone, where the other value represents the function. -/
theorem representsFunction_curriedLastDenotation {declared self : Value}
    {piped result : SemanticType} {count : ℕ}
    (calls : ∀ (given missing : List Value) this, given.length = count →
      (missing = [] ∨ missing = [.undefined]) →
      ∃ callback, Calls host declared this (given ++ missing) callback ∧
        ∀ argument args value, Calls host self .undefined (given ++ [argument]) value →
          ((∃ extra, args = argument :: extra) ∨ (argument = .undefined ∧ args = [])) →
          ∀ this, Calls host callback this args value) :
    ∀ {types : List SemanticType} {given : List Value}
      {g : (SemanticTypes.ofList (types ++ [piped])).Denotation interpretation.types
        (result.Denotation interpretation.types)},
      given.length + types.length = count →
      RepresentsFunction host representation (.ofList (types ++ [piped])) true self given result
        (Represents host representation result) g →
      RepresentsFunction host representation (.ofList types) false declared given
          (.unary piped result) (Represents host representation (.unary piped result))
          (curriedLastDenotation g) ∧
        RepresentsFunction host representation (.ofList (types ++ [.unit])) false declared given
          (.unary piped result) (Represents host representation (.unary piped result))
          (unitLastDenotation (curriedLastDenotation g))
  | [], given, g, length, represents => by
    have waits : ∀ missing, (missing = [] ∨ missing = [.undefined]) → ∀ this,
        ∃ callback, Calls host declared this (given ++ missing) callback ∧
          Represents host representation (.unary piped result) callback g := fun m missed t ↦ by
      obtain ⟨callback, called, forwards⟩ := calls given m t (by simpa using length) missed
      refine ⟨callback, called, represents_unary_of_forwards host representation
        fun argument x argumentRepresents args hArgs this' ↦ ?_⟩
      obtain ⟨value, selfCalled, valueRepresents⟩ :=
        represents argument x argumentRepresents .undefined [] (.inl rfl)
      exact ⟨value, forwards argument args value (by simpa using selfCalled) hArgs this',
        valueRepresents⟩
    refine ⟨fun this extra narrow ↦ ?_, fun unit _ unitRepresents this extra narrow ↦ ?_⟩ <;>
      obtain rfl : extra = [] := narrow.resolve_left Bool.false_ne_true
    · exact waits [] (.inl rfl) this
    · obtain rfl : unit = .undefined := unitRepresents
      obtain ⟨callback, called, rep⟩ := waits [.undefined] (.inr rfl) this
      exact ⟨callback, by simpa using called, rep⟩
  | _ :: _, given, _, length, represents =>
    let ih := fun argument y ar ↦
      representsFunction_curriedLastDenotation calls (given := given ++ [argument])
        (by simp at length ⊢; omega) (represents argument y ar)
    ⟨fun a y ar ↦ (ih a y ar).1, fun a y ar ↦ (ih a y ar).2⟩

/-- The declaration that the translator writes for a function of the theory that a stream pipes
into, where the function of its parameters lies in the covered fragment, declares a value that,
called at any value of {lit}`this` with values for every parameter but the last and then nothing or
{lit}`undefined`, gives a function that, called with a value for the last parameter and any
arguments after it, gives a value that represents the function applied to the values that the
arguments represent, given that the environment of the module binds the name of the declaration to
a value that represents the function. -/
theorem representsFunction_curriedLastDenotation_of_implementationOf {context : Effect.Context}
    {bundles : List Reference} {functions : List (Lean.Name × String)} {reference : Reference}
    {documentation : Documentation} {typeParameters : List String}
    {monad : Option FunctionMonad} {signature : TypeTerm} {body : Body}
    {statement : TypeScript.Statement}
    (implemented : Effect.implementationOf context bundles functions reference documentation
      typeParameters monad signature body = .ok statement)
    (covered : body.lambda.covered true)
    (pipeable : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 =
      .pipeable)
    {environment : Environment} {self : Value}
    (bound : environment.lookup (Effect.valueNameOf (Effect.functionReferenceOf monad reference)) =
      some self)
    {types : List SemanticType} {piped result : SemanticType}
    (typed : types.length + 1 = body.parameters.length)
    {f : (SemanticTypes.ofList (types ++ [piped])).Denotation interpretation.types
      (result.Denotation interpretation.types)}
    (represents : RepresentsFunction host representation (.ofList (types ++ [piped])) true self []
      result (Represents host representation result) f)
    {value : Value} (declared : Declares host environment statement value) :
    RepresentsFunction host representation (.ofList types) false value [] (.unary piped result)
        (Represents host representation (.unary piped result)) (curriedLastDenotation f) ∧
      RepresentsFunction host representation (.ofList (types ++ [.unit])) false value []
        (.unary piped result) (Represents host representation (.unary piped result))
        (unitLastDenotation (curriedLastDenotation f)) := by
  obtain ⟨_, nodup, _, inner, lowered, shape⟩ := implementationOf_eq implemented
  cases shape with
  | plain _ empty _ _ => simp [empty pipeable] at typed
  | unit hUnit _ _ _ =>
    cases (isUnitParameters_eq_false_of_formOf_ne_plain (by rw [pipeable]; decide)).symm.trans hUnit
  | dual isDual _ _ _ _ _ _ => exact absurd (pipeable.symm.trans isDual) (by decide)
  | pipeable _ last written parameters lastNamed kept ownKept eq =>
    subst eq; cases declared
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or] at kept
    obtain ⟨⟨pipedName, pipedAbsent⟩, nameAbsent, -⟩ := kept
    obtain ⟨initial, split⟩ := List.getLast?_eq_some_iff.mp lastNamed
    have initialNodup : initial.Nodup := (split ▸ nodup).sublist (List.sublist_append_left _ _)
    have lastAbsent : last ∉ initial :=
      fun member ↦ (List.nodup_append.mp (split ▸ nodup)).2.2 _ member last
        (List.mem_singleton_self last) rfl
    have initialLength : initial.length = types.length := by simpa [split] using typed.symm
    let declared := Effect.statementsOf inner
    have absent :
        ∀ k ∈ ["piped", Effect.valueNameOf (Effect.functionReferenceOf monad reference)] ++
          body.parameters, k ∉ declaredNames declared := fun _ member declaredMember ↦
      (declaredNames_of_lowerBody host representation rfl (covered_term covered) lowered _
        declaredMember).2 _ ownKept member
    refine representsFunction_curriedLastDenotation host representation (count := types.length)
      (fun given missing this length missed ↦ ?_) (by simp) represents
    have zipped : (body.parameters.zip (given ++ [.undefined])).reverse =
        (last, .undefined) :: (initial.zip given).reverse := by
      rw [split, List.zip_append (by omega)]; simp
    let captured := mask (declaredNames declared)
      ((body.parameters.zip (given ++ [.undefined])).reverse ++ environment)
    refine ⟨.closure captured [.mk (.identifier "piped") none]
      (.expression (.call
        (.identifier (Effect.valueNameOf (Effect.functionReferenceOf monad reference)))
        (body.parameters.dropLast.map .identifier ++ [.identifier "piped"]))), ?_,
      fun argument args value called hArgs this ↦
        calls_piped_callback host ?_ ?_ called hArgs this⟩
    · have bound : bindParameters? written (given ++ missing) =
          some (body.parameters.zip (given ++ [.undefined])).reverse := by
        rcases missed with rfl | rfl
        · rw [List.append_nil, ← bindParameters?_append_undefined_of_named parameters]
          simpa using bindParameters?_of_named (extra := []) parameters (by simp [split]; omega)
        · simpa using bindParameters?_of_named (extra := []) parameters (by simp [split]; omega)
      refine .closure bound (.block (.returnWhenTrue
        (.compare (leftValue := .undefined) (.identifier ?_) .literal rfl) .arrow))
      rw [lookup_mask_of_absent (absent _ (by simp [split])), zipped]; simp
    · rw [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm pipedName),
        lookup_mask_of_absent (absent _ (by simp)),
        lookup_append_of_absent fun entry member same ↦ nameAbsent (by
          obtain ⟨key, _⟩ := entry
          exact same ▸ (List.of_mem_zip (List.mem_reverse.mp member)).1)]
      simpa using bound
    · have initialLooked : List.Forall₂ (fun parameter element ↦
          (("piped", argument) :: captured).lookup parameter = some element) initial given := by
        refine ((List.forall₂_and_left _ _).mpr ⟨fun _ member ↦ member,
          lookup_zip_reverse_of_nodup (environment := environment) initialNodup
            (by omega)⟩).imp fun parameter _ ⟨member, looked⟩ ↦ ?_
        have inParameters : parameter ∈ body.parameters := by simp [split, member]
        have differ : parameter ≠ "piped" := fun same ↦ pipedAbsent (same ▸ inParameters)
        have notLast : parameter ≠ last := fun same ↦ lastAbsent (same ▸ member)
        rw [List.lookup, beq_eq_false_iff_ne.mpr differ,
          lookup_mask_of_absent (absent parameter (by simp [inParameters])), zipped]
        simpa [List.lookup, beq_eq_false_iff_ne.mpr notLast] using looked
      have evaluated := evaluatesAll_map_identifier_of_forall₂ host
        (environment := ("piped", argument) :: captured) (names := initial ++ ["piped"])
        (values := given ++ [argument]) (List.rel_append initialLooked (.cons (by simp) .nil))
      rw [split, List.dropLast_concat]; simpa using evaluated

end Translator.Certificate

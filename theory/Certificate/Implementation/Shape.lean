/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Implementation.Parameter
public import Translator.Target.Effect.Body

import Batteries.Tactic.SeqFocus
import Certificate.Lowering.Scope

import all Translator.Target.Effect.Body
import all Translator.Target.Effect.Shape
import all Translator.Target.Effect.Term

/-!
# Shape

The module takes apart the declaration that the translator writes for a function of the theory with
a body into the shapes it may take, with the invariants of its parameters and the lowered body.

## Implementation Notes

The implementation is an arrow function of all the parameters of the function at once, whose body
gives the lowered body of the function, an overloaded dual function unpacking a rest array
{lit}`...args` when all arguments are given, or a function whose last parameter is a stream, which
gives the lowered body where the stream is given.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- The four declaration shapes emitted by {name}`Effect.implementationOf`: a plain arrow function,
a zero-parameter arrow function for a single {name}`SemanticType.unit` parameter, an overloaded
dual function unpacking {lit}`...args`, or a pipeable function returning a curried wrapper when its
last parameter is {lit}`undefined`. -/
inductive ImplementedShape (signature : TypeTerm) (reference : Reference)
    (monad : Option FunctionMonad) (body : Body) (inner : TypeScript.Body)
    (statement : TypeScript.Statement) : Prop where
  /-- An arrow function of all the parameters at once. -/
  | plain
      (notDual : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 ≠
        .dual)
      (pipeEmpty : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 =
        .pipeable → body.parameters = [])
      {written documentation exported name type typeParameters result}
      (named : Named body.parameters written)
      (eq : statement = .constant documentation exported name type
        (.arrow typeParameters written .lines result inner))
  /-- An arrow function without parameters, for a function of the one value of the type of one
  value alone. -/
  | unit (isUnit : Effect.isUnitParameters signature.parametersAndResult.1 = true)
      (param : String) {documentation exported name type typeParameters result}
      (params : body.parameters = [param])
      (eq : statement = .constant documentation exported name type
        (.arrow typeParameters [] .lines result
          (Effect.unitBodyOf param (body.term.mentions param) inner)))
  /-- A dual function that unpacks its arguments from the rest array {lit}`args`. -/
  | dual
      (isDual : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 =
        .dual)
      (ge2 : 2 ≤ body.parameters.length) (written : List TypeScript.Parameter)
      {documentation exported overloads typeParameters argsType result}
      (named : Named body.parameters written)
      (kept : (["args", "piped", Effect.valueNameOf (Effect.functionReferenceOf monad reference)] ++
        body.parameters).Nodup)
      (ownKept : Effect.ownNames
        (["args", "piped", Effect.valueNameOf (Effect.functionReferenceOf monad reference)] ++
          body.parameters) body.term)
      (eq : statement = .function documentation exported
        (Effect.valueNameOf (Effect.functionReferenceOf monad reference)) overloads typeParameters
        [.mk (.rest "args") argsType] false result
        (Effect.dualBodyOf (Effect.valueNameOf (Effect.functionReferenceOf monad reference))
          body.parameters inner))
  /-- A function that waits for the stream that a pipe gives where its last argument is
  {lit}`undefined`. -/
  | pipeable
      (isPipeable : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 =
        .pipeable)
      (last : String) (written : List TypeScript.Parameter)
      {documentation exported overloads typeParameters optional result}
      (named : Named body.parameters written)
      (lastNamed : body.parameters.getLast? = some last)
      (kept : (["piped", Effect.valueNameOf (Effect.functionReferenceOf monad reference)] ++
        body.parameters).Nodup)
      (ownKept : Effect.ownNames
        (["piped", Effect.valueNameOf (Effect.functionReferenceOf monad reference)] ++
          body.parameters) body.term)
      (eq : statement = .function documentation exported
        (Effect.valueNameOf (Effect.functionReferenceOf monad reference)) overloads typeParameters
        written optional result
        (Effect.pipeableBodyOf (Effect.valueNameOf (Effect.functionReferenceOf monad reference))
          body.parameters last inner))

/-- Decomposes a successful {name}`Effect.implementationOf` call into parameter invariants, the
lowered body, and one of the four {name}`ImplementedShape` forms. -/
theorem implementationOf_eq {context : Effect.Context} {bundles : List Reference}
    {functions : List (Lean.Name × String)} {reference : Reference}
    {documentation : Documentation} {typeParameters : List String}
    {monad : Option FunctionMonad} {signature : TypeTerm} {body : Body}
    {statement : TypeScript.Statement}
    (implemented : Effect.implementationOf context bundles functions reference documentation
      typeParameters monad signature body = .ok statement) :
    (∀ p ∈ body.parameters, TypeScript.isForbiddenBinder p = false) ∧
      body.parameters.Nodup ∧ Effect.ownNames body.parameters body.term ∧
      ∃ inner, Effect.lowerBody (context.termContext bundles functions monad) body.term =
          .ok inner ∧ ImplementedShape signature reference monad body inner statement := by
  unfold Effect.implementationOf at implemented
  simp only [bind, Except.bind] at implemented
  by_cases length : (signature.parametersAndResult.1.length == body.parameters.length) = true
  · simp only [length, ↓reduceIte] at implemented
    split at implemented <;> [cases implemented; skip]
    rename_i validParams
    have allValid : ∀ p ∈ body.parameters, TypeScript.isForbiddenBinder p = false := fun p m ↦
      Bool.eq_false_iff.mpr fun h ↦
        validParams (by simp only [Bool.or_eq_true, List.any_eq_true]; exact .inr ⟨p, m, h⟩)
    split at implemented <;> [cases implemented; skip]
    split at implemented <;> [skip; cases implemented]
    rename_i ownAndNodup
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ownAndNodup
    obtain ⟨ownKept, nodupKept⟩ := ownAndNodup
    split at implemented <;> [cases implemented; skip]
    rename_i inner lowered
    refine ⟨allValid, nodupKept.of_append_right,
      ownNames_mono (List.subset_append_right _ _) ownKept, inner, lowered, ?_⟩
    have namedOf : Effect.isUnitParameters signature.parametersAndResult.1 = false →
        Named body.parameters ((body.parameters.zip
          (Effect.signatureOf context typeParameters monad signature).parameters).map
            fun (name, .mk _ type) ↦ TypeScript.Parameter.mk (.identifier name) type) :=
      fun hNotUnit ↦ named_zip_map
        (f := fun (name, .mk _ type) ↦ TypeScript.Parameter.mk (.identifier name) type)
        (fun _ parameter ↦ by cases parameter; exact ⟨_, rfl⟩)
        (by rw [signatureOf_parameters_length hNotUnit]; exact (beq_iff_eq.mp length).ge)
    split at implemented
    · rename_i _ _ _ last _ isPipeable lastNamed _
      simp only [pure, Except.pure, Except.ok.injEq] at implemented; subst implemented
      simp only [isPipeable, Effect.keptNamesOf] at nodupKept ownKept
      exact .pipeable isPipeable last _
        (namedOf (isUnitParameters_eq_false_of_formOf_ne_plain (by rw [isPipeable]; decide)))
        lastNamed nodupKept ownKept rfl
    · rename_i _ _ _ _ _ isDual
      simp only [pure, Except.pure, Except.ok.injEq] at implemented; subst implemented
      simp only [isDual, Effect.keptNamesOf] at nodupKept ownKept
      have ge2 : 2 ≤ body.parameters.length := by
        rw [← beq_iff_eq.mp length]
        rcases h : signature.parametersAndResult.1 with _ | ⟨_, _ | _⟩
        · simp [Effect.formOf, h] at isDual
        · rw [h] at isDual; dsimp only [Effect.formOf] at isDual; split at isDual <;> simp at isDual
        · simp
      exact .dual isDual ge2 _
        (namedOf (isUnitParameters_eq_false_of_formOf_ne_plain (by rw [isDual]; decide)))
        nodupKept ownKept rfl
    · rename_i notDual notPipeable
      simp only [pure, Except.pure, Except.ok.injEq] at implemented; subst implemented
      cases hUnit : Effect.isUnitParameters signature.parametersAndResult.1 with
      | true =>
        rcases hs : signature.parametersAndResult.1 with _ | ⟨⟨_, t⟩, _ | _⟩
        · simp [Effect.isUnitParameters, hs] at hUnit
        · cases t with
          | unit =>
            rcases bp : body.parameters with _ | ⟨param, _ | _⟩
            · simp [hs, bp] at length
            · simp only [↓reduceIte, Effect.signatureOf, hs, Effect.isUnitParameters,
                List.zip_nil_right, List.map_nil]
              exact .unit hUnit param bp rfl
            · simp [hs, bp] at length
          | _ => simp [Effect.isUnitParameters, hs] at hUnit
        · simp [Effect.isUnitParameters, hs] at hUnit
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine .plain notDual (fun isPipeable ↦ ?_) (namedOf hUnit) rfl
        cases lastNamed : body.parameters.getLast? with
        | none => exact List.getLast?_eq_none_iff.mp lastNamed
        | some last =>
          refine (notPipeable last _ isPipeable lastNamed
            (List.getLast?_eq_some_getLast fun empty ↦ ?_)).elim
          have zero := congrArg List.length empty
          simp only [List.length_map, List.length_zip, List.length_nil,
            signatureOf_parameters_length hUnit, beq_iff_eq.mp length] at zero
          have : 0 < body.parameters.length :=
            List.length_pos_iff.mpr fun h ↦ by simp [h] at lastNamed
          omega
  · simp only [length] at implemented; cases implemented

/-- The last of names bound in order to as many arguments is bound to the last argument. -/
theorem lookup_zip_reverse {names : List String} {arguments : List Value} {last : String}
    {argument : Value} {environment : Environment} (lastNamed : names.getLast? = some last)
    (lastArgument : arguments.getLast? = some argument) (length : names.length = arguments.length) :
    ((names.zip arguments).reverse ++ environment).lookup last = some argument := by
  obtain ⟨_, rfl⟩ := List.getLast?_eq_some_iff.mp lastNamed
  obtain ⟨_, rfl⟩ := List.getLast?_eq_some_iff.mp lastArgument
  rw [List.zip_append (by simpa using length)]; simp

/-- Arguments that represent values of types the last of which is a stream or a sequence end in a
value of the host. -/
theorem host_of_forall₂ {types : List SemanticType} {arguments : List Value}
    (represented : List.Forall₂ (fun type argument ↦
      ∃ x, Represents host representation type argument x) types arguments)
    (streamed : ∃ item, types.getLast? = some (.stream item) ∨
      types.getLast? = some (.sequence item)) :
    ∃ argument, arguments.getLast? = some argument ∧ ∃ identity, argument = .host identity := by
  obtain ⟨_, lt | lt⟩ := streamed <;>
  · obtain ⟨_, rfl⟩ := List.getLast?_eq_some_iff.mp lt
    have rev := List.forall₂_reverse_iff.mpr represented
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at rev
    cases ra : arguments.reverse with
    | nil => rw [ra] at rev; cases rev
    | cons lastArg _ =>
      rw [ra] at rev; rcases rev with _ | ⟨⟨_, rep⟩, _⟩
      exact ⟨lastArg, by rw [← List.head?_reverse, ra]; rfl, rep.1⟩

end Translator.Certificate

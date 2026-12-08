/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Implementation.Parameter
public import Certificate.Lowering.Sound
public import Translator.Target.Effect.Body

import Certificate.Implementation.Shape
import Certificate.Lowering

import all Translator.Target.Effect.Body
import all Translator.Target.Effect.Shape
import all Translator.Target.Effect.Term

/-!
# Declaration

The module proves that the declaration that the translator writes for a function of the theory with
a body declares a value that, called with a value for every parameter and any arguments after them,
gives a value that represents the function applied to the values that the arguments represent.

## Implementation Notes

The theorem reads the function of its parameters that the body is, which
{name}`Translator.Certificate.computes_of_lowerBody` covers, so its trust is that of the lowering,
and its body is the body of the implementation, evaluated in the environment that binds every
parameter to its argument.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

private theorem tailStatements_names (stmts : List TypeScript.Statement) :
    declaredNames (Effect.tailStatements stmts) = declaredNames stmts := by
  fun_induction Effect.tailStatements stmts <;> simp_all [declaredNames]

private theorem tailStatements_sound {env : Environment} {v : Value}
    (stmts : List TypeScript.Statement)
    (evaluated : EvaluatesStatements host env stmts v) :
    EvaluatesStatements host env (Effect.tailStatements stmts) v := by
  fun_induction Effect.tailStatements stmts generalizing env with
  | case1 body =>
    cases evaluated with
    | «return» h =>
      apply EvaluatesStatements.scope
      apply evaluatesStatements_of_evaluates host (body := .block body)
      exact h
  | case2 doc name ty value rest ih =>
    cases evaluated with
    | constant unique init later =>
      exact .constant (by simpa only [tailStatements_names] using unique)
        (by simpa only [tailStatements_names] using init) (ih later)
  | case3 => exact evaluated

/-- The declaration that the translator writes for a function of the theory with a body declares a
value that represents the function: where the implementation of the function is a declaration, and
the function of its parameters that its body is lies in the covered fragment, is free of capture,
and means a function of Lean, the declaration gives, in an environment of the module, a value that,
called with a value for every parameter and any arguments after them at any value of {lit}`this`,
gives a value that represents the function applied to the values that the arguments represent, given
the model of JavaScript, the assumption of the rule of every primitive that the body applies, the
representation in the environment of every declaration of the theory that the body names, of every
structure of the theory, and of every bundled structure, the absence of {lit}`args` from the names
read by a dual body, and a semantic type of the last parameter that is a stream or a sequence where
the function takes a stream last. -/
theorem represents_of_implementationOf {context : Effect.Context} {bundles : List Reference}
    {functions : List (Lean.Name × String)} {reference : Reference}
    {documentation : Documentation} {typeParameters : List String}
    {monad : Option FunctionMonad} {signature : TypeTerm} {body : Body}
    {statement : TypeScript.Statement}
    (implemented : Effect.implementationOf context bundles functions reference documentation
      typeParameters monad signature body = .ok statement)
    (covered : body.lambda.covered true)
    (free : body.lambda.captureFree interpretation (some context.mainModule))
    {environment : Environment}
    (assumed : ∀ primitive ∈ body.lambda.primitives, Assumption host representation primitive)
    (named : ∀ global ∈ body.lambda.globals, Global host representation
      (context.termContext bundles functions monad) environment global)
    (structured : ∀ reference interpreted,
      interpretation.structure? reference = some interpreted →
        Structure host representation
          (context.termContext bundles functions monad) environment reference interpreted)
    (bundled : ∀ bundle ∈ interpretation.bundles, Bundle host
      (context.termContext bundles functions monad) environment bundle.1 bundle.2)
    (dualFree : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 =
        .dual →
      "args" ∉ body.lambda.readNames interpretation (some context.mainModule))
    {types : List SemanticType} {result : SemanticType}
    (streamed : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 =
        .pipeable →
      ∃ item, types.getLast? = some (.stream item) ∨ types.getLast? = some (.sequence item))
    (unitParam : Effect.isUnitParameters signature.parametersAndResult.1 = true → types = [.unit])
    (typed : types.length = body.parameters.length)
    {meaning : Context.Denotation interpretation.types [] →
      (SemanticType.ofParameters types result).Denotation interpretation.types}
    (denoted : Term.denote interpretation [] body.lambda (SemanticType.ofParameters types result) =
      some meaning) :
    ∃ value, Declares host environment statement value ∧
      Represents host representation (.function (.ofList types) result) value
        (ofParametersDenotation (meaning ())) := by
  obtain ⟨allValid, nodup, ownParams, inner, lowered, shape⟩ := implementationOf_eq implemented
  have declared :=
    declaredNames_of_lowerBody host representation rfl (covered_term covered) lowered
  let ctx := context.termContext bundles functions monad
  have closureAt : ∀ (baseEnv : Environment) (written : List TypeScript.Parameter),
      Named body.parameters written →
      Declarations host representation ctx body.lambda.globals baseEnv →
      ∀ (final : TypeScript.Body),
        (∀ arguments, List.Forall₂ (fun t a ↦ ∃ x, Represents host representation t a x)
            types arguments → ∀ value,
          EvaluatesBody host ((body.parameters.zip arguments).reverse ++ baseEnv) inner value →
          EvaluatesBody host ((body.parameters.zip arguments).reverse ++ baseEnv) final value) →
        RepresentsFunction host representation (.ofList types) true
          (.closure baseEnv written final) [] result (Represents host representation result)
          (ofParametersDenotation (meaning ())) := by
    intro baseEnv written parameters bEnv final finished
    cases bodyParams : body.parameters with
    | nil =>
      obtain rfl : types = [] := by simpa [bodyParams] using typed
      have lambdaTerm : body.lambda = body.term := by simp [Body.lambda, bodyParams]
      rw [lambdaTerm] at covered free assumed bEnv denoted
      obtain ⟨value, evaluated, represents⟩ := computes_of_lowerBody host representation rfl
        covered free lowered assumed bEnv.1 bEnv.2.1 bEnv.2.2
        (representsContext_nil host representation) (by simpa [bodyParams] using ownParams) denoted
      rw [bodyParams] at parameters finished
      cases parameters
      exact fun _ _ _ ↦ ⟨value, .closure (bound := []) rfl
        (finished [] .nil value (by simpa using evaluated)), represents⟩
    | cons first rest =>
      obtain ⟨_, _, rfl⟩ := List.exists_cons_of_length_eq_add_one (bodyParams ▸ typed)
      have loweredLambda : Effect.lowerBody ctx body.lambda =
          .ok (.expression (.arrow []
            (body.parameters.map fun parameter ↦ .mk (.identifier parameter) none) .inline none
            inner)) := by
        have binders := lowerBinders_names (typeContext :=
          { theory := context.theory, mainModule := Lean.Name.anonymous, channels := false })
          (bodyParams ▸ allValid)
        simp only [List.map_cons] at binders
        rw [Body.lambda, bodyParams]
        simp [ctx, Effect.lowerBody, binders, lowered, bind, Except.bind, pure, Except.pure]
      have ownLambda : Effect.ownNames [] body.lambda := by
        rw [Body.lambda, bodyParams]
        simp_all [Effect.ownNames, Pattern.names, List.flatMap_map]
      obtain ⟨_, evaluated, represents⟩ := computes_of_lowerBody host representation rfl
        covered free loweredLambda assumed bEnv.1 bEnv.2.1 bEnv.2.2
        (representsContext_nil host representation) ownLambda denoted
      rcases evaluated with ⟨⟨⟩⟩
      exact representsFunction_of_closure host representation
        (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ ↦ ⟨none, rfl⟩))
        parameters typed finished
        (representsFunction_of_represents host representation represents)
  have mkRep : ∀ {types : List SemanticType} {value : Value}
      {f : (SemanticTypes.ofList types).Denotation interpretation.types
        (result.Denotation interpretation.types)},
      RepresentsFunction host representation (.ofList types) true value [] result
        (Represents host representation result) f →
      (match types, f with
        | [.unit], f => ∀ this,
            ∃ res, Calls host value this [] res ∧ Represents host representation result res (f ())
        | _, _ => True) →
      Represents host representation (.function (.ofList types) result) value f := by
    intro ts _ _ rf hNil
    rcases ts with _ | ⟨⟨⟩, _ | _⟩ <;> first | exact ⟨rf, hNil⟩ | exact rf
  have baseEnv : Declarations host representation ctx body.lambda.globals environment :=
    ⟨named, structured, bundled⟩
  have tailSound {scope : Environment} {b : TypeScript.Body} {v : Value}
      (h : EvaluatesBody host scope b v) :
      EvaluatesBody host scope (Effect.tailBody body.parameters b) v := by
    unfold Effect.tailBody
    split
    · split <;> try exact h
      cases h with
      | expression e => exact evaluatesBody_of_evaluates host e
    · cases h with
      | block e => exact .block (tailStatements_sound host _ e)
    · exact h
  cases shape with
  | plain _ _ parameters eq =>
    subst eq; have rf := closureAt environment _ parameters baseEnv _ fun _ _ _ e ↦ tailSound e
    refine ⟨_, .constant .arrow, mkRep rf ?_⟩
    rcases types with _ | ⟨⟨⟩, _ | _⟩ <;> try trivial
    intro this
    obtain ⟨res, hCall, hRes⟩ := rf .undefined () rfl this [] (.inl rfl)
    rcases bp : body.parameters with _ | ⟨p, _ | _⟩ <;> simp [bp] at typed
    rw [bp] at parameters
    rcases parameters with _ | ⟨⟨_, rfl⟩, _ | _⟩
    cases hCall with
    | host nc _ => exact absurd rfl (nc _ _ _)
    | closure hBind hBody =>
      exact ⟨res, .closure (by simpa [bindParameters?, bind?] using hBind)
        (by simpa only [bp] using hBody), hRes⟩
  | unit hUnit param bp eq =>
    subst eq; obtain rfl := unitParam hUnit
    have hLam : body.lambda = .lambda [⟨.name param, none⟩] body.term := by simp [Body.lambda, bp]
    rw [hLam] at covered free assumed baseEnv denoted
    simp only [Term.covered, Bool.and_eq_true] at covered
    have freeTerm : body.term.captureFree interpretation (some context.mainModule) := by
      simp only [Term.captureFree, Term.boundNames, Term.readNames, Term.globals, List.all_eq_true]
        at free ⊢
      exact fun b hb ↦ free b (List.mem_append_right _ hb)
    obtain ⟨bodyMeaning, bodyDenoted, ⟨⟩⟩ := Option.bind_eq_some_iff.mp denoted
    have ownTerm : Effect.ownNames [param] body.term := by rwa [← bp]
    refine ⟨_, .constant .arrow, ?_⟩
    suffices ∃ v, EvaluatesBody host environment
        (if body.term.mentions param then
          .block (.constant none false param none (.literal .undefined) ::
            Effect.statementsOf inner)
        else inner) v ∧ Represents host representation result v (bodyMeaning ((), ())) by
      obtain ⟨v, hBody, rep⟩ := this
      exact ⟨fun _ _ _ _ _ _ ↦ ⟨v, .closure (bound := []) (by simp [bindParameters?]) hBody, rep⟩,
        fun _ ↦ ⟨v, .closure (bound := []) (by simp [bindParameters?]) hBody, rep⟩⟩
    by_cases hMentions : body.term.mentions param
    · simp only [hMentions, ↓reduceIte]
      have extEnv : Declarations host representation ctx
          (Term.lambda [⟨.name param, none⟩] body.term).globals
          ((param, .undefined) :: environment) := by
        simpa [mask_nil] using extend_environment host representation
          (scope := [(param, .undefined)]) (blocked := [])
          (fun _ m r ↦ by
            simp only [List.mem_singleton] at m; subst m
            exact absent_of_captureFree free r (by simp [Term.boundNames, Pattern.names]) rfl)
          (fun _ h ↦ nomatch h) baseEnv
      obtain ⟨v, ev, rep⟩ := computes_of_lowerBody host representation rfl covered.2 freeTerm
        lowered assumed extEnv.1 extEnv.2.1 extEnv.2.2
        (representsContext_cons host representation (representsContext_nil host representation)
          (type := .unit) (x := ()) rfl) ownTerm bodyDenoted
      exact ⟨v, .block (.constant (fun hm ↦
          (declaredNames_of_lowerBody host representation rfl covered.2 lowered _ hm).2 _ ownTerm
            List.mem_cons_self)
        .literal (evaluatesStatements_of_evaluatesBody host ev)), rep⟩
    · simp only [hMentions, Bool.false_eq_true, ↓reduceIte]
      have repOn : RepresentsContextOn host representation (fun n ↦ body.term.mentions n = true)
          environment [(param, .unit)] ((), ()) := fun name _ _ used looked ↦ by
        grind [Context.lookup?]
      exact computes_of_lowerBody host representation rfl covered.2 freeTerm
        lowered assumed baseEnv.1 baseEnv.2.1 baseEnv.2.2 repOn ownTerm bodyDenoted (fun _ h ↦ h)
  | dual isDual ge2 written parameters kept ownKept eq =>
    subst eq; have args : "args" ∉ body.parameters ++ declaredNames (Effect.statementsOf inner) :=
      List.not_mem_append (fun h ↦ (List.nodup_cons.mp kept).1 (by simp [h])) fun hm ↦
        (declared _ hm).2 _ ownKept (by simp)
    have paramsDisjoint : ∀ n ∈ body.parameters, n ∉ declaredNames (Effect.statementsOf inner) :=
      fun n mn hm ↦ (declared _ hm).2 _ ownParams mn
    refine ⟨_, .function (by simp), mkRep (representsFunction_map host representation
      (source := fun args extra ↦
        .closure (("args", .array (args ++ extra)) :: environment) written inner)
      (consumed := []) ?_ .nil ?_)
      (by rcases types with _ | ⟨⟨⟩, _ | _⟩ <;> first | trivial | grind)⟩
    · intro allArgs rep _ extra res called
      have lenEq : allArgs.length = body.parameters.length := rep.length_eq.symm.trans typed
      cases called with
      | host nc _ _ => exact absurd rfl (nc _ _ _)
      | closure bound evalBody =>
        rw [bindParameters?_of_named parameters lenEq, Option.some.injEq] at bound; subst bound
        refine .closure (bound := [("args", .array (allArgs ++ extra))])
          (by simp [bindParameters?]) (.block (.returnWhenFalse ?_ ?_))
        · refine .compare (.member (whole := .array (allArgs ++ extra))
            (value := .number (allArgs ++ extra).length) (.identifier ?_) rfl) .literal ?_
          · rw [lookup_mask_of_absent
              (by simpa only [List.append_eq, declaredNames_unpack] using args)]
            simp
          change some ((allArgs ++ extra).length == body.parameters.length - 1) = some false
          congr 1; rw [List.length_append, lenEq, beq_eq_false_iff_ne]; omega
        · have zipped : body.parameters.zip (allArgs ++ extra) = body.parameters.zip allArgs := by
            simpa using List.zip_append (r₁ := []) (r₂ := extra) lenEq.symm
          exact evaluatesStatements_unpack host (values := allArgs ++ extra) body.parameters 0
            (("args", .array (allArgs ++ extra)) :: environment) (by simp) args nodup
            paramsDisjoint (by simp; omega)
            (by simpa [List.drop_zero, zipped] using
              evaluatesStatements_of_evaluatesBody host evalBody)
    · intro allArgs extra _
      have extEnv : Declarations host representation ctx body.lambda.globals
          (("args", .array (allArgs ++ extra)) :: environment) := by
        simpa [mask_nil] using extend_environment host representation
          (scope := [("args", .array (allArgs ++ extra))]) (blocked := [])
          (fun _ m ↦ by simp only [List.mem_singleton] at m; subst m; exact dualFree isDual)
          (fun _ h ↦ nomatch h) baseEnv
      exact closureAt _ _ parameters extEnv _ fun _ _ _ e ↦ e
  | pipeable isPipeable last _ parameters lastNamed _ _ eq =>
    subst eq; refine ⟨_, .function (ne_this_of_named parameters allValid),
      mkRep (closureAt environment _ parameters baseEnv _
      fun arguments represented value evaluated ↦ ?_) (by
        rcases types with _ | ⟨⟨⟩, _ | _⟩ <;> first | trivial | grind)⟩
    obtain ⟨argument, lastArgument, _, rfl⟩ :=
      host_of_forall₂ host representation represented (streamed isPipeable)
    have lastInner : last ∉ declaredNames (Effect.statementsOf inner) :=
      fun hm ↦ (declared _ hm).2 _ ownParams (List.mem_of_getLast? lastNamed)
    exact .block (.returnWhenFalse (.compare
      (.identifier ((lookup_mask_of_absent lastInner).trans
        (lookup_zip_reverse lastNamed lastArgument (typed.symm.trans represented.length_eq))))
      .literal rfl)
      (evaluatesStatements_of_evaluatesBody host evaluated))

end Translator.Certificate

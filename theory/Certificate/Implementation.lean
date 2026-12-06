/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Lowering
public import Translator.Target.Effect.Body
public import Translator.Target.Effect.Shape

import Batteries.Tactic.SeqFocus
import all Translator.Target.Effect.Body
import all Translator.Target.Effect.Shape
import all Translator.Target.Effect.Term

/-!
# Implementation

The module proves that the declaration that the translator writes for a function of the theory
declares a value that represents the function: wherever the implementation of a function with a
body is a declaration and the function of its parameters that the body is means a value of Lean,
the declaration gives its name, in every environment of the module that represents the declarations
of the theory and binds no name {lit}`undefined`, a value that, called with a value for every
parameter, gives a value that represents the function of Lean applied to the values that the
arguments represent.

## Implementation Notes

The implementation is an arrow function of all the parameters of the function at once, whose body
gives the lowered body of the function, an overloaded dual function unpacking a rest array
{lit}`...args` when all arguments are given, or a function whose last parameter is a stream, which
gives the lowered body where the stream is given. The theorem reads the function of its parameters
that the body is, which {name}`Translator.Certificate.computes_of_lowerBody` covers, so its trust
is that of the lowering, and its body is the body of the implementation, evaluated in the
environment that binds every parameter to its argument.

A dual operation on a type checks {lit}`args.length === n - 1` and returns a data-last callback
when called with one fewer argument, and unpacks {lit}`args[0]`, ..., {lit}`args[n - 1]` into the
lowered body when called with all arguments. The theorem proves the full-arity call directly from
the JavaScript model without any host assumption for {lit}`Function.dual`.

A function whose last parameter is a stream returns, where the stream is {lit}`undefined`, a
function that waits for the stream and calls the function by its own name, and the lowered body
otherwise. The theorem claims the call with the stream, which a value of the host represents and so
is never {lit}`undefined`, and leaves out the call without the stream, as the function that it
returns reads the function by its name in the environment of the module, which the model is given.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- Gives the denotation of a function of parameters over their list of semantic types. -/
def ofParametersDenotation {t : Types} :
    ∀ {types : List SemanticType} {result : SemanticType},
      (SemanticType.ofParameters types result).Denotation t →
      (SemanticTypes.ofList types).Denotation t (result.Denotation t)
  | [], _, value => value
  | _ :: _, _, value => value

/-- The lowering of parameter binders without forbidden names gives identifier parameters in
order. -/
theorem lowerBinders_names {typeContext : Effect.Context} :
    ∀ {parameters : List String}, (∀ p ∈ parameters, TypeScript.isForbiddenBinder p = false) →
      Effect.lowerBinders typeContext (parameters.map fun parameter ↦ ⟨.name parameter, none⟩) =
        .ok (parameters.map fun parameter ↦ .mk (.identifier parameter) none)
  | [], _ => rfl
  | parameter :: rest, valid => by
    have pValid := valid parameter (List.mem_cons_self ..)
    have rValid : ∀ p ∈ rest, TypeScript.isForbiddenBinder p = false :=
      fun p m ↦ valid p (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, Effect.lowerBinders, Effect.boundOf, List.any_cons, List.any_nil,
      Bool.or_false, pValid, Bool.false_eq_true, ↓reduceIte, Effect.bindingOf, Option.map_none,
      lowerBinders_names rValid, bind, Except.bind, pure, Except.pure]

/-- The patterns of parameters that bind names in order. -/
def Named (names : List String) (parameters : List TypeScript.Parameter) : Prop :=
  List.Forall₂ (fun name parameter ↦ ∃ type, parameter = .mk (.identifier name) type) names
    parameters

/-- The parameters that bind names, each with the type of a parameter of a list at least as long,
bind the names in order. -/
theorem named_zip_map {f : String × TypeScript.Parameter → TypeScript.Parameter}
    (named : ∀ name parameter, ∃ type, f (name, parameter) = .mk (.identifier name) type) :
    ∀ {names : List String} {parameters : List TypeScript.Parameter},
      names.length ≤ parameters.length → Named names ((names.zip parameters).map f)
  | [], _, _ => .nil
  | _ :: _, [], length => by simp at length
  | name :: _, parameter :: _, length => by
    obtain ⟨type, same⟩ := named name parameter
    exact .cons ⟨type, same⟩ (named_zip_map named (by simpa using length))

/-- Parameters that bind names in order bind them to as many leading arguments, ignoring any
trailing arguments, the name bound last first. -/
theorem bindParameters?_of_named {extra : List Value} :
    ∀ {names : List String} {parameters : List TypeScript.Parameter} {arguments : List Value},
      Named names parameters → arguments.length = names.length →
      bindParameters? parameters (arguments ++ extra) = some (names.zip arguments).reverse
  | [], [], [], .nil, _ => rfl
  | _ :: _, _ :: _, [], _, length => by simp at length
  | name :: _, _ :: _, argument :: _, .cons ⟨_, rfl⟩ rest, length => by
    simp only [List.cons_append, bindParameters?, bind?, List.headD_cons, List.tail_cons,
      bindParameters?_of_named rest (by simpa using length), Option.bind_eq_bind, Option.bind_some,
      List.zip_cons_cons, List.reverse_cons]
    rfl

/-- The statements of a block that gives what a body gives return what the body gives. -/
theorem evaluatesStatements_of_evaluatesBody {environment : Environment} {value : Value} :
    ∀ {body : TypeScript.Body}, EvaluatesBody host environment body value →
      EvaluatesStatements host environment (Effect.statementsOf body) value
  | .expression _, .expression evaluated => .return evaluated
  | .block _, .block evaluated => evaluated

/-- A value whose calls transfer from a family of source functions indexed by all represented
arguments represents every function call that the source family represents. -/
private theorem representsFunction_map {source : List Value → Value} {target : Value}
    {codomain : SemanticType} {sourceTrailing targetTrailing : Bool} :
    ∀ {types consumed : List SemanticType} {arguments : List Value}
      {f : (SemanticTypes.ofList types).Denotation interpretation.types
        (codomain.Denotation interpretation.types)},
      (∀ allArgs, List.Forall₂ (fun t a ↦ ∃ x, Represents host representation t a x)
          (consumed ++ types) allArgs →
        ∀ this extra, (targetTrailing = true ∨ extra = []) →
          (sourceTrailing = true ∨ extra = []) ∧
            ∀ result, Calls host (source allArgs) this (allArgs ++ extra) result →
              Calls host target this (allArgs ++ extra) result) →
      List.Forall₂ (fun t a ↦ ∃ x, Represents host representation t a x) consumed arguments →
      (∀ allArgs, List.Forall₂ (fun t a ↦ ∃ x, Represents host representation t a x)
          (consumed ++ types) allArgs →
        RepresentsFunction host representation (SemanticTypes.ofList types) sourceTrailing
          (source allArgs) arguments codomain (Represents host representation codomain) f) →
      RepresentsFunction host representation (SemanticTypes.ofList types) targetTrailing target
        arguments codomain (Represents host representation codomain) f
  | [], consumed, arguments, _, transfer, represented, represents => fun this extra narrow ↦ by
    have rep : List.Forall₂ (fun t a ↦ ∃ x, Represents host representation t a x)
        (consumed ++ []) arguments := by simpa using represented
    obtain ⟨sourceNarrow, mapCall⟩ := transfer arguments rep this extra narrow
    obtain ⟨result, called, resultRep⟩ := represents arguments rep this extra sourceNarrow
    exact ⟨result, mapCall result called, resultRep⟩
  | type :: _, consumed, arguments, _, transfer, represented, represents =>
    fun argument x argRep ↦ representsFunction_map (consumed := consumed ++ [type])
      (arguments := arguments ++ [argument]) (by simpa [List.append_assoc] using transfer)
      (List.rel_append represented (.cons ⟨x, argRep⟩ .nil))
      (fun all rep ↦ represents all (by simpa [List.append_assoc] using rep) argument x argRep)

/-- A closure over parameters naming the same names as another closure, whose body evaluates
whenever the inner body does at represented arguments, represents every call of the first. -/
theorem representsFunction_of_closure {environment : Environment} {names : List String}
    {source written : List TypeScript.Parameter} {inner final : TypeScript.Body}
    {codomain : SemanticType} {trailing : Bool} {types : List SemanticType}
    {f : (SemanticTypes.ofList types).Denotation interpretation.types
      (codomain.Denotation interpretation.types)}
    (sourceNamed : Named names source) (writtenNamed : Named names written)
    (length : types.length = names.length)
    (finished : ∀ arguments, List.Forall₂ (fun type argument ↦
        ∃ x, Represents host representation type argument x) types arguments →
      ∀ value, EvaluatesBody host ((names.zip arguments).reverse ++ environment) inner value →
        EvaluatesBody host ((names.zip arguments).reverse ++ environment) final value)
    (represents : RepresentsFunction host representation (SemanticTypes.ofList types) true
      (.closure environment source inner) [] codomain
      (Represents host representation codomain) f) :
    RepresentsFunction host representation (SemanticTypes.ofList types) trailing
      (.closure environment written final) [] codomain
      (Represents host representation codomain) f :=
  representsFunction_map host representation (source := fun _ ↦ .closure environment source inner)
    (consumed := []) (fun arguments represented _ _ _ ↦ ⟨.inl rfl, fun result called ↦ by
      have argsLength : arguments.length = names.length :=
        represented.length_eq.symm.trans length
      cases called with
      | closure bound evaluated =>
        rw [bindParameters?_of_named sourceNamed argsLength, Option.some.injEq] at bound
        subst bound
        exact .closure (bindParameters?_of_named writtenNamed argsLength)
          (finished arguments represented result evaluated)
      | host notClosure _ => exact absurd rfl (notClosure _ _ _)⟩) .nil (fun _ _ ↦ represents)

/-- The block constants declared by unpacking rest-array elements before a tail of statements are
the unpacked parameter names followed by the constants declared by the tail. -/
private theorem declaredNames_unpack {argsName : String} {rest : List TypeScript.Statement} :
    ∀ (names : List String) (k : ℕ),
      declaredNames ((names.zipIdx k).map (fun (param, i) ↦
        TypeScript.Statement.constant none false param none
          (.element (.identifier argsName) (.literal (.number i)))) ++ rest) =
        names ++ declaredNames rest
  | [], _ => rfl
  | _ :: tail, k => by
    simp only [List.zipIdx_cons, List.map_cons, List.cons_append, declaredNames,
      declaredNames_unpack tail (k + 1)]

/-- Unpacking elements of a rest array bound to {lit}`argsName` into sequential {lit}`const`
declarations binds the parameter names to the corresponding elements in order. -/
private theorem evaluatesStatements_unpack {argsName : String} {values : List Value}
    {rest : List TypeScript.Statement} {result : Value} :
    ∀ (names : List String) (k : ℕ) (env : Environment),
      env.lookup argsName = some (.array values) → argsName ∉ names → names.Nodup →
      (∀ n ∈ names, n ∉ declaredNames rest) → (∀ n ∈ names, n ≠ "undefined") →
      argsName ∉ declaredNames rest → "undefined" ∉ declaredNames rest →
      k + names.length ≤ values.length →
      EvaluatesStatements host ((names.zip (values.drop k)).reverse ++ env) rest result →
      EvaluatesStatements host env
        ((names.zipIdx k).map (fun (param, i) ↦ TypeScript.Statement.constant none false param
          none (.element (.identifier argsName) (.literal (.number i)))) ++ rest) result
  | [], _, _, _, _, _, _, _, _, _, _, evaluated => by simpa using evaluated
  | name :: tail, k, env, looked, absent, nodup, disjoint, unnamed, argsRest, undefRest, bounds,
      evaluated => by
    simp only [List.mem_cons, not_or] at absent
    obtain ⟨notTail, tailNodup⟩ := List.nodup_cons.mp nodup
    have hlt : k < values.length := by simp at bounds; omega
    have hdrop : values.drop k = values[k] :: values.drop (k + 1) :=
      (List.cons_getElem_drop_succ (h := hlt)).symm
    have hget : values.getD k .undefined = values[k] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    have hdn := declaredNames_unpack (argsName := argsName) (rest := rest) tail (k + 1)
    have hName : name ∉ declaredNames ((tail.zipIdx (k + 1)).map (fun (param, i) ↦
        TypeScript.Statement.constant none false param none
          (.element (.identifier argsName) (.literal (.number i)))) ++ rest) := by
      rw [hdn]; intro hm
      exact (List.mem_append.mp hm).elim notTail (disjoint name (List.mem_cons_self ..))
    have hUndef : "undefined" ∉ name :: declaredNames ((tail.zipIdx (k + 1)).map (fun (param, i) ↦
        TypeScript.Statement.constant none false param none
          (.element (.identifier argsName) (.literal (.number i)))) ++ rest) := by
      rw [hdn]; intro hm
      simp only [List.mem_cons, List.mem_append] at hm
      rcases hm with h | h | h
      · exact unnamed name (List.mem_cons_self ..) h.symm
      · exact unnamed _ (List.mem_cons_of_mem _ h) rfl
      · exact undefRest h
    have hArgs : argsName ∉ name :: declaredNames ((tail.zipIdx (k + 1)).map (fun (param, i) ↦
        TypeScript.Statement.constant none false param none
          (.element (.identifier argsName) (.literal (.number i)))) ++ rest) := by
      rw [hdn]; intro hm
      simp only [List.mem_cons, List.mem_append] at hm
      rcases hm with h | h | h
      · exact absent.1 h
      · exact absent.2 h
      · exact argsRest h
    simp only [List.zipIdx_cons, List.map_cons, List.cons_append]
    refine .constant hName hUndef (hget ▸ Evaluates.element
        (.identifier ((lookup_mask_of_absent hArgs).trans looked)) .literal)
      (evaluatesStatements_unpack (values := values) tail (k + 1) ((name, values[k]) :: env)
        (by simp [List.lookup, beq_eq_false_iff_ne.mpr absent.1, looked]) absent.2 tailNodup
        (fun n mn ↦ disjoint n (List.mem_cons_of_mem _ mn))
        (fun n mn ↦ unnamed n (List.mem_cons_of_mem _ mn)) argsRest undefRest
        (by simp at bounds; omega) ?_)
    rwa [hdrop, List.zip_cons_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      at evaluated

/-- The signature of a function takes a parameter of TypeScript for every parameter. -/
theorem signatureOf_parameters_length {context : Effect.Context} {typeParameters : List String}
    {monad : Option FunctionMonad} {signature : TypeTerm} :
    (Effect.signatureOf context typeParameters monad signature).parameters.length =
      signature.parametersAndResult.1.length := by
  simp [Effect.signatureOf]

/-- The implementation of a function with a body binds no forbidden or duplicate parameter names,
and is an arrow function of its parameters around the lowered body, an overloaded dual function
unpacking {lit}`...args`, or a pipeable function returning a curried wrapper when its last parameter
is {lit}`undefined`. -/
theorem implementationOf_eq {context : Effect.Context} {bundles : List Reference}
    {functions : List (Lean.Name × String)} {reference : Reference}
    {documentation : Documentation} {typeParameters : List String}
    {monad : Option FunctionMonad} {signature : TypeTerm} {body : Body}
    {statement : TypeScript.Statement}
    (implemented : Effect.implementationOf context bundles functions reference documentation
      typeParameters monad signature body = .ok statement) :
    (∀ p ∈ body.parameters, TypeScript.isForbiddenBinder p = false) ∧
      body.parameters.Nodup ∧ Effect.ownNames body.parameters body.term ∧
      ∃ inner written,
        Effect.lowerBody (context.termContext bundles functions monad) body.term = .ok inner ∧
          Named body.parameters written ∧
        ((∃ documentation exported name type typeParameters result,
            statement = .constant documentation exported name type
              (.arrow typeParameters written .lines result inner)) ∨
          (Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 = .dual ∧
            "args" ∉ body.parameters ∧ 2 ≤ body.parameters.length ∧
            Effect.ownNames ("args" :: body.parameters) body.term ∧
            ∃ documentation exported name overloads typeParameters argsType result piped,
              statement = .function documentation exported name overloads typeParameters
                [.mk (.rest "args") argsType] false result
                (.returnWhen (.binary .strictEquals (.member (.identifier "args") "length")
                  (.literal (.number (body.parameters.length - 1)))) piped ::
                    ((body.parameters.zipIdx 0).map fun (param, i) ↦
                      TypeScript.Statement.constant none false param none
                        (.element (.identifier "args") (.literal (.number i)))) ++
                    Effect.statementsOf inner)) ∨
          (Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 =
              .pipeable ∧
            ∃ last documentation exported name overloads typeParameters optional result piped,
              body.parameters.getLast? = some last ∧
              statement = .function documentation exported name overloads typeParameters written
                optional result (.returnWhen (.binary .strictEquals (.identifier last)
                  (.identifier "undefined")) piped ::
                    Effect.statementsOf inner))) := by
  unfold Effect.implementationOf at implemented
  simp only [bind, Except.bind] at implemented
  split at implemented <;> [skip; cases implemented]
  rename_i length
  split at implemented <;> [cases implemented; skip]
  rename_i validParams
  have allValid : ∀ p ∈ body.parameters, TypeScript.isForbiddenBinder p = false := fun p m ↦
    Bool.eq_false_iff.mpr fun h ↦ validParams (List.any_eq_true.mpr ⟨p, m, h⟩)
  split at implemented <;> [cases implemented; skip]
  rename_i reservedOk
  split at implemented <;> [skip; cases implemented]
  rename_i ownAndNodup
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ownAndNodup
  obtain ⟨ownKept, nodup⟩ := ownAndNodup
  have ownParams : Effect.ownNames body.parameters body.term :=
    ownNames_mono (List.subset_append_right _ _) ownKept
  split at implemented <;> [cases implemented; skip]
  rename_i inner lowered
  have named := named_zip_map (names := body.parameters)
    (parameters := (Effect.signatureOf context typeParameters monad signature).parameters)
    (f := fun (name, .mk _ type) ↦ TypeScript.Parameter.mk (.identifier name) type)
    (fun _ parameter ↦ by cases parameter; exact ⟨_, rfl⟩)
    (by rw [signatureOf_parameters_length]; simp only [beq_iff_eq] at length; exact length.ge)
  refine ⟨allValid, nodup, ownParams, inner, _, lowered, named, ?_⟩
  split at implemented
  · rename_i _ _ _ last _ isPipeable lastNamed _
    simp only [pure, Except.pure, Except.ok.injEq] at implemented; subst implemented
    exact .inr (.inr ⟨isPipeable, last, _, _, _, _, _, _, _, _, lastNamed, rfl⟩)
  · rename_i _ _ _ _ _ isDual
    simp only [pure, Except.pure, Except.ok.injEq] at implemented; subst implemented
    have ge2 : 2 ≤ body.parameters.length := by
      simp only [beq_iff_eq] at length; rw [← length]
      rcases h : signature.parametersAndResult.1 with _ | ⟨_, _ | _⟩
      · simp [Effect.formOf, h] at isDual
      · rw [h] at isDual; dsimp only [Effect.formOf] at isDual; split at isDual <;> simp at isDual
      · simp
    have argsAbsent : "args" ∉ body.parameters := fun hMem ↦ by
      have hNone := List.find?_eq_none.mp
        (Option.eq_none_iff_forall_ne_some.mpr reservedOk) "args"
          (by simp [isDual, Effect.keptNamesOf])
      exact (by simpa using hNone : _ ∧ "args" ∉ body.parameters).2 hMem
    have ownDual : Effect.ownNames ("args" :: body.parameters) body.term :=
      ownNames_mono (fun x hx ↦ (List.mem_cons.mp hx).elim
        (fun h ↦ List.mem_append_left _ (by subst h; simp [isDual, Effect.keptNamesOf]))
        (List.mem_append_right _)) ownKept
    exact .inr (.inl ⟨isDual, argsAbsent, ge2, ownDual, _, _, _, _, _, _, _, _, rfl⟩)
  · simp only [pure, Except.pure, Except.ok.injEq] at implemented; subst implemented
    exact .inl ⟨_, _, _, _, _, _, rfl⟩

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
      rw [ra] at rev
      rcases rev with _ | ⟨⟨_, rep⟩, _⟩
      exact ⟨lastArg, by rw [← List.head?_reverse, ra]; rfl, rep.1⟩

/-- The declaration that the translator writes for a function of the theory with a body declares a
value that represents the function: where the implementation of the function is a declaration, and
the function of its parameters that its body is lies in the covered fragment, is free of capture,
and means a function of Lean, the declaration gives, in an environment of the module that binds no
name {lit}`undefined`, a value that, called with a value for every parameter at any value of
{lit}`this`, gives a value that represents the function applied to the values that the arguments
represent, given the model of JavaScript, the assumption of the rule of every primitive that the
body applies, the representation in the environment of every declaration of the theory that the
body names, of every structure of the theory, and of every bundled structure, the absence of
{lit}`args` from the names read by a dual body, and a semantic type of the last parameter that is
a stream or a sequence where the function takes a stream last. -/
theorem represents_of_implementationOf {context : Effect.Context} {bundles : List Reference}
    {functions : List (Lean.Name × String)} {reference : Reference}
    {documentation : Documentation} {typeParameters : List String}
    {monad : Option FunctionMonad} {signature : TypeTerm} {body : Body}
    {statement : TypeScript.Statement}
    (implemented : Effect.implementationOf context bundles functions reference documentation
      typeParameters monad signature body = .ok statement)
    (covered : body.lambda.covered)
    (free : body.lambda.captureFree interpretation (some context.mainModule))
    {environment : Environment}
    (assumed : ∀ primitive ∈ body.lambda.primitives, Assumption host representation primitive)
    (named : ∀ global ∈ body.lambda.globals, Global host representation
      (context.termContext bundles functions monad) environment global)
    (structured : ∀ reference interpreted,
      interpretation.structure? reference = some interpreted →
        Structure host representation
          (context.termContext bundles functions monad) environment reference interpreted)
    (bundled : ∀ reference ∈ interpretation.bundles, Bundle host
      (context.termContext bundles functions monad) environment reference)
    (unbound : environment.lookup "undefined" = none)
    (dualFree : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 =
        .dual →
      "args" ∉ body.lambda.readNames interpretation (some context.mainModule))
    {types : List SemanticType} {result : SemanticType}
    (streamed : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 =
        .pipeable →
      ∃ item, types.getLast? = some (.stream item) ∨ types.getLast? = some (.sequence item))
    (typed : types.length = body.parameters.length)
    {meaning : Context.Denotation interpretation.types [] →
      (SemanticType.ofParameters types result).Denotation interpretation.types}
    (denoted : Term.denote interpretation [] body.lambda (SemanticType.ofParameters types result) =
      some meaning) :
    ∃ value, Declares host environment statement value ∧
      RepresentsCall host representation value (.ofList types) result
        (ofParametersDenotation (meaning ())) := by
  obtain ⟨allValid, nodup, ownParams, inner, written, lowered, parameters, shape⟩ :=
    implementationOf_eq implemented
  have unnamed : "undefined" ∉ body.parameters := fun h ↦ by
    have := allValid "undefined" h; simp [TypeScript.isForbiddenBinder] at this
  have undefInner : "undefined" ∉ declaredNames (Effect.statementsOf inner) :=
    fun hm ↦ (declaredNames_of_lowerBody lowered _ hm).2 rfl
  let ctx := context.termContext bundles functions monad
  have closureAt : ∀ (baseEnv : Environment),
      TermEnvironment host representation ctx body.lambda baseEnv →
      baseEnv.lookup "undefined" = none →
      ∀ (trailing : Bool) (final : TypeScript.Body),
        (∀ arguments, List.Forall₂ (fun t a ↦ ∃ x, Represents host representation t a x)
            types arguments → ∀ value,
          EvaluatesBody host ((body.parameters.zip arguments).reverse ++ baseEnv) inner value →
          EvaluatesBody host ((body.parameters.zip arguments).reverse ++ baseEnv) final value) →
        RepresentsFunction host representation (.ofList types) trailing
          (.closure baseEnv written final) [] result (Represents host representation result)
          (ofParametersDenotation (meaning ())) := by
    intro baseEnv bEnv bUnbound trailing final finished
    cases bodyParams : body.parameters with
    | nil =>
      cases types with
      | cons => simp [bodyParams] at typed
      | nil =>
        have bodyLambdaEq : body.lambda = body.term := by simp [Body.lambda, bodyParams]
        rw [bodyLambdaEq] at covered free assumed bEnv denoted
        obtain ⟨value, evaluated, represents⟩ := computes_of_lowerBody host representation rfl
          covered free lowered assumed bEnv.1 bEnv.2.1 bEnv.2.2
          (representsContext_nil host representation) bUnbound
          (by simpa [bodyParams] using ownParams) denoted
        intro _ _ _
        have writtenNil : written = [] := by rw [bodyParams] at parameters; cases parameters; rfl
        have eb : EvaluatesBody host ((body.parameters.zip []).reverse ++ baseEnv) inner value := by
          simpa [bodyParams] using evaluatesBody_of_evaluates host evaluated
        exact ⟨value, .closure (bound := []) (by simp [writtenNil, bindParameters?])
          (by simpa [bodyParams] using finished [] .nil value eb), represents⟩
    | cons first rest =>
      cases types with
      | nil => simp [bodyParams] at typed
      | cons firstType restTypes =>
        have loweredLambda : Effect.lowerBody ctx body.lambda =
            .ok (.expression (.arrow []
              (body.parameters.map fun parameter ↦ .mk (.identifier parameter) none) .inline none
              inner)) := by
          have binders := lowerBinders_names (typeContext :=
            { theory := context.theory, mainModule := Lean.Name.anonymous, channels := false })
            (bodyParams ▸ allValid)
          have hFlat : List.flatMap (fun b : Binder ↦ Effect.boundOf b.pattern)
              (.mk (.name first) none :: rest.map (fun p : String ↦ Binder.mk (.name p) none)) =
              first :: rest := by simp [List.flatMap_map, Effect.boundOf]
          simp only [List.map_cons] at binders
          rw [Body.lambda, bodyParams]
          simp only [ctx, List.map_cons, Effect.lowerBody, List.filter_nil, Option.filter_none,
            Option.map_none, binders, lowered, bind, Except.bind, pure, Except.pure]
        have ownLambda : Effect.ownNames [] body.lambda := by
          rw [Body.lambda, bodyParams]
          have hFlat : List.flatMap (fun a : String ↦ [a]) rest = rest := by simp
          simp only [Effect.ownNames, List.map_cons, List.flatMap_cons, List.flatMap_map,
            Effect.boundOf, hFlat, List.cons_append, List.nil_append, List.append_nil,
            Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by rwa [← bodyParams], by rwa [← bodyParams]⟩
        obtain ⟨_, evaluated, represents⟩ := computes_of_lowerBody host representation rfl
          covered free loweredLambda assumed bEnv.1 bEnv.2.1 bEnv.2.2
          (representsContext_nil host representation) bUnbound ownLambda denoted
        cases evaluated
        exact representsFunction_of_closure host representation
          (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ ↦ ⟨none, rfl⟩))
          parameters typed finished represents
  have baseEnv : TermEnvironment host representation ctx body.lambda environment :=
    ⟨named, structured, bundled⟩
  rcases shape with ⟨_, _, _, _, _, _, rfl⟩ |
    ⟨isDual, argsAbsent, ge2, ownDual, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨isPipeable, last, _, _, _, _, _, _, _, _, lastNamed, rfl⟩
  · exact ⟨_, .constant .arrow, closureAt environment baseEnv unbound false _ fun _ _ _ e ↦ e⟩
  · have argsInner : "args" ∉ declaredNames (Effect.statementsOf inner) :=
      fun hm ↦ declaredNames_disjoint_of_ownNames lowered ownDual _ hm (List.mem_cons_self ..)
    have paramsDisjoint : ∀ n ∈ body.parameters, n ∉ declaredNames (Effect.statementsOf inner) :=
      fun n mn hm ↦ declaredNames_disjoint_of_ownNames lowered ownParams _ hm mn
    refine ⟨_, .function, representsFunction_map host representation (sourceTrailing := true)
      (source := fun args ↦ .closure (("args", .array args) :: environment) written inner)
      (consumed := []) ?_ .nil ?_⟩
    · intro allArgs rep _ extra narrow
      rcases narrow with h | rfl
      · cases h
      refine ⟨.inl rfl, fun res called ↦ ?_⟩
      have lenEq : allArgs.length = body.parameters.length := rep.length_eq.symm.trans typed
      cases called with
      | host nc _ => exact absurd rfl (nc _ _ _)
      | closure bound evalBody =>
        rw [bindParameters?_of_named (extra := []) parameters lenEq, Option.some.injEq] at bound
        subst bound
        have hdnUnpack := declaredNames_unpack (argsName := "args")
          (rest := Effect.statementsOf inner) body.parameters 0
        have hUndefUnpack : "undefined" ∉ declaredNames (((body.parameters.zipIdx 0).map
            fun (param, i) ↦ TypeScript.Statement.constant none false param none
              (.element (.identifier "args") (.literal (.number i)))) ++
            Effect.statementsOf inner) := by
          rw [hdnUnpack]; intro hm
          exact (List.mem_append.mp hm).elim unnamed undefInner
        have hArgsUnpack : "args" ∉ declaredNames (((body.parameters.zipIdx 0).map
            fun (param, i) ↦ TypeScript.Statement.constant none false param none
              (.element (.identifier "args") (.literal (.number i)))) ++
            Effect.statementsOf inner) := by
          rw [hdnUnpack]; intro hm
          exact (List.mem_append.mp hm).elim argsAbsent argsInner
        refine .closure (bound := [("args", .array allArgs)]) (by simp [bindParameters?])
          (.block (.returnWhenFalse hUndefUnpack ?_ ?_))
        · refine .compare (.member (whole := .array allArgs) (value := .number allArgs.length)
            (.identifier ((lookup_mask_of_absent hArgsUnpack).trans (by simp))) rfl) .literal ?_
          change some (allArgs.length == body.parameters.length - 1) = some false
          congr 1; rw [lenEq, beq_eq_false_iff_ne]; omega
        · exact evaluatesStatements_unpack host (values := allArgs) body.parameters 0
            (("args", .array allArgs) :: environment) (by simp) argsAbsent nodup paramsDisjoint
            (fun n mn h ↦ unnamed (h ▸ mn)) argsInner undefInner (by omega)
            (by simpa [List.drop_zero] using evaluatesStatements_of_evaluatesBody host evalBody)
    · intro allArgs _
      have extEnv : TermEnvironment host representation ctx body.lambda
          (("args", .array allArgs) :: environment) := by
        simpa [mask_nil] using extend_environment host representation
          (scope := [("args", .array allArgs)]) (blocked := [])
          (fun _ m ↦ by simp only [List.mem_singleton] at m; subst m; exact dualFree isDual)
          (fun _ h ↦ nomatch h) baseEnv
      exact closureAt _ extEnv (by simp [List.lookup, unbound]) true _ fun _ _ _ e ↦ e
  · refine ⟨_, .function, closureAt environment baseEnv unbound false _
      fun arguments represented value evaluated ↦ ?_⟩
    obtain ⟨argument, lastArgument, identity, rfl⟩ :=
      host_of_forall₂ host representation represented (streamed isPipeable)
    have length : body.parameters.length = arguments.length :=
      typed.symm.trans represented.length_eq
    have lastInner : last ∉ declaredNames (Effect.statementsOf inner) :=
      fun hm ↦ declaredNames_disjoint_of_ownNames lowered ownParams _ hm
        (List.mem_of_getLast? lastNamed)
    refine .block (.returnWhenFalse undefInner (.compare
      (.identifier ((lookup_mask_of_absent lastInner).trans
        (lookup_zip_reverse lastNamed lastArgument length)))
      (.undefined ((lookup_mask_of_absent undefInner).trans ?_)) rfl)
      (evaluatesStatements_of_evaluatesBody host evaluated))
    rw [lookup_append_of_absent]
    · exact unbound
    · intro entry member same
      exact unnamed (same ▸ (List.of_mem_zip (List.mem_reverse.mp member)).1)

end Translator.Certificate

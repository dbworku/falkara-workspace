/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Bundle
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
declares a value that represents the function: wherever the implementation of a function with a body
is a declaration and the function of its parameters that the body is means a value of Lean, the
declaration gives its name, in every environment of the module that represents the declarations of
the theory, a value that, called with a value for every parameter and any arguments after them,
gives a value that represents the function of Lean applied to the values that the arguments
represent. The declaration of a dual function or of a function that a stream pipes into gives as
well a value that, called with a value for every parameter but the one that a pipe gives, the first
of a dual function and the stream of the other, gives a function that, called with a value for that
parameter, gives a value that represents the function applied to the values that the arguments
represent, where the environment binds the name of the declaration to a value that represents the
function.

## Implementation Notes

The implementation is an arrow function of all the parameters of the function at once, whose body
gives the lowered body of the function, an overloaded dual function unpacking a rest array
{lit}`...args` when all arguments are given, or a function whose last parameter is a stream, which
gives the lowered body where the stream is given. The theorem reads the function of its parameters
that the body is, which {name}`Translator.Certificate.computes_of_lowerBody` covers, so its trust
is that of the lowering, and its body is the body of the implementation, evaluated in the
environment that binds every parameter to its argument.

A dual operation on a type checks {lit}`args.length === n - 1` and returns a data-last callback
when called with one fewer argument, and otherwise unpacks {lit}`args[0]`, ..., {lit}`args[n - 1]`
into the lowered body, in the other block. The theorems prove both calls from the model of
JavaScript alone, with no assumption of the host for {lit}`Function.dual`.

A function whose last parameter is a stream returns, where the stream is {lit}`undefined`, a
function that waits for the stream, and the lowered body otherwise. The theorem of the call with
every argument claims the call with the stream, which a value of the host represents and so is never
{lit}`undefined`, and the theorem of the call without the stream claims the call that gives
{lit}`undefined` for it, the value that represents the one value of the type of one value, or no
argument at all.

The function that waits for the argument that a pipe gives calls the function by its own name, which
it reads in the environment of the module, which the model is given. So the theorems of the calls
without that argument take a value that the environment binds the name to and that represents the
function, as the theorem of the call with every argument proves of the value that the declaration
gives, and the statements compose without a circle.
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

/-- Gives the denotation of a function of parameters that takes its first parameter after the
others, alone. -/
def dataLastDenotation {t : Types} {first : SemanticType} {codomain : Type} :
    ∀ {rest : List SemanticType},
      (first.Denotation t → (SemanticTypes.ofList rest).Denotation t codomain) →
      (SemanticTypes.ofList rest).Denotation t (first.Denotation t → codomain)
  | [], g => g
  | _ :: _, g => fun y ↦ dataLastDenotation fun x ↦ g x y

/-- Gives the denotation of a function of parameters that takes its last parameter after the
others, alone. -/
def curriedLastDenotation {t : Types} {last : SemanticType} {codomain : Type} :
    ∀ {init : List SemanticType},
      (SemanticTypes.ofList (init ++ [last])).Denotation t codomain →
      (SemanticTypes.ofList init).Denotation t (last.Denotation t → codomain)
  | [], g => g
  | _ :: _, g => fun y ↦ curriedLastDenotation (g y)

/-- Gives the denotation of a function of parameters that takes the one value of the type of one
value after them and ignores it. -/
def unitLastDenotation {t : Types} {codomain : Type} :
    ∀ {init : List SemanticType}, (SemanticTypes.ofList init).Denotation t codomain →
      (SemanticTypes.ofList (init ++ [.unit])).Denotation t codomain
  | [], g => fun _ ↦ g
  | _ :: _, g => fun y ↦ unitLastDenotation (g y)

/-- The lowering of parameter binders without forbidden names gives identifier parameters in
order. -/
private theorem lowerBinders_names {typeContext : Effect.Context} :
    ∀ {parameters : List String}, (∀ p ∈ parameters, TypeScript.isForbiddenBinder p = false) →
      Effect.lowerBinders typeContext (parameters.map fun parameter ↦ ⟨.name parameter, none⟩) =
        .ok (parameters.map fun parameter ↦ .mk (.identifier parameter) none)
  | [], _ => rfl
  | parameter :: rest, valid => by
    have pValid := valid parameter (List.mem_cons_self ..)
    have rValid : ∀ p ∈ rest, TypeScript.isForbiddenBinder p = false :=
      fun p m ↦ valid p (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, Effect.lowerBinders, Pattern.names, List.any_cons, List.any_nil,
      Bool.or_false, pValid, Bool.false_eq_true, ↓reduceIte, Effect.bindingOf, Option.map_none,
      lowerBinders_names rValid, bind, Except.bind, pure, Except.pure]

/-- The patterns of parameters that bind names in order. -/
private def Named (names : List String) (parameters : List TypeScript.Parameter) : Prop :=
  List.Forall₂ (fun name parameter ↦ ∃ type, parameter = .mk (.identifier name) type) names
    parameters

/-- The parameters that bind names, each with the type of a parameter of a list at least as long,
bind the names in order. -/
private theorem named_zip_map {f : String × TypeScript.Parameter → TypeScript.Parameter}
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
private theorem bindParameters?_of_named {extra : List Value} :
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

/-- The term of a body is covered in the place of the body of a function where the function of its
parameters is. -/
private theorem covered_term {body : Body} (covered : body.lambda.covered true) :
    body.term.covered true := by
  unfold Body.lambda at covered; split at covered <;> simp_all [Term.covered]

/-- The statements of a block that gives what a body gives return what the body gives. -/
private theorem evaluatesStatements_of_evaluatesBody {environment : Environment} {value : Value} :
    ∀ {body : TypeScript.Body}, EvaluatesBody host environment body value →
      EvaluatesStatements host environment (Effect.statementsOf body) value
  | .expression _, .expression evaluated => .return evaluated
  | .block _, .block evaluated => evaluated

/-- A value whose calls transfer from a family of source functions indexed by all represented
arguments and the trailing arguments of the call represents every function call that the source
family represents. -/
private theorem representsFunction_map {source : List Value → List Value → Value} {target : Value}
    {codomain : SemanticType} :
    ∀ {types consumed : List SemanticType} {arguments : List Value}
      {f : (SemanticTypes.ofList types).Denotation interpretation.types
        (codomain.Denotation interpretation.types)},
      (∀ allArgs, List.Forall₂ (fun t a ↦ ∃ x, Represents host representation t a x)
          (consumed ++ types) allArgs →
        ∀ this extra result, Calls host (source allArgs extra) this (allArgs ++ extra) result →
          Calls host target this (allArgs ++ extra) result) →
      List.Forall₂ (fun t a ↦ ∃ x, Represents host representation t a x) consumed arguments →
      (∀ allArgs extra, List.Forall₂ (fun t a ↦ ∃ x, Represents host representation t a x)
          (consumed ++ types) allArgs →
        RepresentsFunction host representation (SemanticTypes.ofList types) true
          (source allArgs extra) arguments codomain (Represents host representation codomain) f) →
      RepresentsFunction host representation (SemanticTypes.ofList types) true target
        arguments codomain (Represents host representation codomain) f
  | [], consumed, arguments, _, transfer, represented, represents => fun this extra _ ↦ by
    have rep : List.Forall₂ (fun t a ↦ ∃ x, Represents host representation t a x)
        (consumed ++ []) arguments := by simpa using represented
    obtain ⟨result, called, resultRep⟩ := represents arguments extra rep this extra (.inl rfl)
    exact ⟨result, transfer arguments rep this extra result called, resultRep⟩
  | type :: rest, consumed, arguments, _, transfer, represented, represents =>
    fun argument x argRep ↦
      representsFunction_map (consumed := consumed ++ [type])
        (arguments := arguments ++ [argument]) (by simpa [List.append_assoc] using transfer)
        (List.rel_append represented (.cons ⟨x, argRep⟩ .nil))
        fun all extra rep ↦ represents all extra (by simpa [List.append_assoc] using rep) argument x
          argRep

/-- A closure over parameters naming the same names as another closure, whose body evaluates
whenever the inner body does at represented arguments, represents every call of the first. -/
private theorem representsFunction_of_closure {environment : Environment} {names : List String}
    {source written : List TypeScript.Parameter} {inner final : TypeScript.Body}
    {codomain : SemanticType} {types : List SemanticType}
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
    RepresentsFunction host representation (SemanticTypes.ofList types) true
      (.closure environment written final) [] codomain
      (Represents host representation codomain) f :=
  representsFunction_map host representation (source := fun _ _ ↦ .closure environment source inner)
    (consumed := []) (fun arguments represented _ _ result called ↦ by
      have argsLength : arguments.length = names.length :=
        represented.length_eq.symm.trans length
      cases called with
      | closure bound evaluated =>
        rw [bindParameters?_of_named sourceNamed argsLength, Option.some.injEq] at bound
        subst bound
        exact .closure (bindParameters?_of_named writtenNamed argsLength)
          (finished arguments represented result evaluated)
      | host notClosure _ _ => exact absurd rfl (notClosure _ _ _))
    .nil (fun _ _ _ ↦ represents)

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
      env.lookup argsName = some (.array values) → argsName ∉ names ++ declaredNames rest →
      names.Nodup →
      (∀ n ∈ names, n ∉ declaredNames rest) → k + names.length ≤ values.length →
      EvaluatesStatements host ((names.zip (values.drop k)).reverse ++ env) rest result →
      EvaluatesStatements host env
        ((names.zipIdx k).map (fun (param, i) ↦ TypeScript.Statement.constant none false param
          none (.element (.identifier argsName) (.literal (.number i)))) ++ rest) result
  | [], _, _, _, _, _, _, _, evaluated => by simpa using evaluated
  | name :: tail, k, env, looked, absent, nodup, disjoint, bounds, evaluated => by
    obtain ⟨notTail, tailNodup⟩ := List.nodup_cons.mp nodup
    have hlt : k < values.length := by simp at bounds; omega
    have hdrop : values.drop k = values[k] :: values.drop (k + 1) :=
      (List.cons_getElem_drop_succ (h := hlt)).symm
    have hget : values.getD k .undefined = values[k] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    simp only [List.zipIdx_cons, List.map_cons, List.cons_append]
    refine .constant
      (by rw [declaredNames_unpack]; exact List.not_mem_append notTail (disjoint name (.head _)))
      (hget ▸ Evaluates.element (.identifier ((lookup_mask_of_absent
        (by rw [declaredNames_unpack]; exact absent)).trans looked)) .literal)
      (evaluatesStatements_unpack (values := values) tail (k + 1) ((name, values[k]) :: env)
        (by simp [List.lookup, beq_eq_false_iff_ne.mpr (List.ne_of_not_mem_cons absent), looked])
        (absent <| List.mem_cons_of_mem _ ·) tailNodup
        (fun n mn ↦ disjoint n (List.mem_cons_of_mem _ mn)) (by simp at bounds; omega) ?_)
    rwa [hdrop, List.zip_cons_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      at evaluated

/-- Parameters that bind names that strict-mode JavaScript takes for bindings in order declare no
type of {lit}`this` by the first of them. -/
private theorem ne_this_of_named {names : List String} {parameters : List TypeScript.Parameter}
    (named : Named names parameters)
    (valid : ∀ name ∈ names, TypeScript.isForbiddenBinder name = false) :
    ∀ type rest, parameters ≠ .mk (.identifier "this") type :: rest := by
  intro type rest same; subst same
  cases named with
  | cons head _ =>
    obtain ⟨_, same⟩ := head; cases same
    exact absurd (valid _ List.mem_cons_self) (by decide)

private theorem isUnitParameters_eq_false_of_formOf_ne_plain {parameters : List NamedType}
    {result : TypeTerm} (h : Effect.formOf parameters result ≠ .plain) :
    Effect.isUnitParameters parameters = false := by
  rcases parameters with _ | ⟨⟨_, t⟩, _ | _⟩
  · rfl
  · cases t with | unit => exact absurd rfl h | _ => rfl
  · simp [Effect.isUnitParameters]

/-- The signature of a function takes a parameter of TypeScript for every parameter, except for a
function of the one value of the type of one value alone, which takes none. -/
private theorem signatureOf_parameters_length {context : Effect.Context}
    {typeParameters : List String} {monad : Option FunctionMonad} {signature : TypeTerm}
    (notUnit : Effect.isUnitParameters signature.parametersAndResult.1 = false) :
    (Effect.signatureOf context typeParameters monad signature).parameters.length =
      signature.parametersAndResult.1.length := by
  simp [Effect.signatureOf, notUnit]

/-- The four declaration shapes emitted by {name}`Effect.implementationOf`: a plain arrow function,
a zero-parameter arrow function for a single {name}`SemanticType.unit` parameter, an overloaded
dual function unpacking {lit}`...args`, or a pipeable function returning a curried wrapper when its
last parameter is {lit}`undefined`. -/
private inductive ImplementedShape (signature : TypeTerm) (reference : Reference)
    (monad : Option FunctionMonad) (body : Body) (inner : TypeScript.Body)
    (statement : TypeScript.Statement) : Prop where
  | plain
      (notDual : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 ≠
        .dual)
      (pipeEmpty : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 =
        .pipeable → body.parameters = [])
      {written documentation exported name type typeParameters result}
      (named : Named body.parameters written)
      (eq : statement = .constant documentation exported name type
        (.arrow typeParameters written .lines result inner))
  | unit (isUnit : Effect.isUnitParameters signature.parametersAndResult.1 = true)
      (param : String) {documentation exported name type typeParameters result}
      (params : body.parameters = [param])
      (eq : statement = .constant documentation exported name type
        (.arrow typeParameters [] .lines result
          (Effect.unitBodyOf param (body.term.mentions param) inner)))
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
private theorem implementationOf_eq {context : Effect.Context} {bundles : List Reference}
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
private theorem lookup_zip_reverse {names : List String} {arguments : List Value} {last : String}
    {argument : Value} {environment : Environment} (lastNamed : names.getLast? = some last)
    (lastArgument : arguments.getLast? = some argument) (length : names.length = arguments.length) :
    ((names.zip arguments).reverse ++ environment).lookup last = some argument := by
  obtain ⟨_, rfl⟩ := List.getLast?_eq_some_iff.mp lastNamed
  obtain ⟨_, rfl⟩ := List.getLast?_eq_some_iff.mp lastArgument
  rw [List.zip_append (by simpa using length)]; simp

/-- Arguments that represent values of types the last of which is a stream or a sequence end in a
value of the host. -/
private theorem host_of_forall₂ {types : List SemanticType} {arguments : List Value}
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
      TermEnvironment host representation ctx body.lambda baseEnv →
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
      cases types with
      | cons => simp [bodyParams] at typed
      | nil =>
        have bodyLambdaEq : body.lambda = body.term := by simp [Body.lambda, bodyParams]
        rw [bodyLambdaEq] at covered free assumed bEnv denoted
        obtain ⟨value, evaluated, represents⟩ := computes_of_lowerBody host representation rfl
          covered free lowered assumed bEnv.1 bEnv.2.1 bEnv.2.2
          (representsContext_nil host representation)
          (by simpa [bodyParams] using ownParams) denoted
        intro _ _ _
        have writtenNil : written = [] := by rw [bodyParams] at parameters; cases parameters; rfl
        have eb : EvaluatesBody host ((body.parameters.zip []).reverse ++ baseEnv) inner value := by
          simpa [bodyParams] using evaluated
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
          simp only [List.map_cons] at binders
          rw [Body.lambda, bodyParams]
          simp only [ctx, List.map_cons, Effect.lowerBody, List.filter_nil, Option.filter_none,
            Option.map_none, binders, lowered, bind, Except.bind, pure, Except.pure]
        have ownLambda : Effect.ownNames [] body.lambda := by
          rw [Body.lambda, bodyParams]
          have hFlat : List.flatMap (fun a : String ↦ [a]) rest = rest := by simp
          simp only [Effect.ownNames, List.map_cons, List.flatMap_cons, List.flatMap_map,
            Pattern.names, hFlat, List.cons_append, List.nil_append, List.append_nil,
            Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by rwa [← bodyParams], by rwa [← bodyParams]⟩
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
    cases ts with
    | nil => exact rf
    | cons d rest => cases d <;> cases rest <;> first | exact ⟨rf, hNil⟩ | exact rf
  have baseEnv : TermEnvironment host representation ctx body.lambda environment :=
    ⟨named, structured, bundled⟩
  cases shape with
  | plain _ _ parameters eq =>
    subst eq
    have rf := closureAt environment _ parameters baseEnv _ fun _ _ _ e ↦ e
    refine ⟨_, .constant .arrow, mkRep rf ?_⟩
    rcases types with _ | ⟨d, _ | _⟩
    · trivial
    · cases d <;> try trivial
      intro this
      obtain ⟨res, hCall, hRes⟩ := rf .undefined () rfl this [] (.inl rfl)
      rcases bp : body.parameters with _ | ⟨p, _ | _⟩
      · simp [bp] at typed
      · rw [bp] at parameters
        rcases parameters with _ | ⟨⟨_, rfl⟩, _ | _⟩
        cases hCall with
        | host nc _ => exact absurd rfl (nc _ _ _)
        | closure hBind hBody =>
          exact ⟨res, .closure (by simpa [bindParameters?, bind?] using hBind) hBody, hRes⟩
      · simp [bp] at typed
    · cases d <;> trivial
  | unit hUnit param bp eq =>
    subst eq; obtain rfl := unitParam hUnit
    have hLam : body.lambda = .lambda [⟨.name param, none⟩] body.term := by simp [Body.lambda, bp]
    rw [hLam] at covered free assumed baseEnv denoted
    simp only [Term.covered, Bool.and_eq_true] at covered
    have freeTerm : body.term.captureFree interpretation (some context.mainModule) := by
      simp only [Term.captureFree, Term.boundNames, Term.readNames, Term.globals, List.all_eq_true]
        at free ⊢
      exact fun b hb ↦ free b (List.mem_append_right _ hb)
    obtain ⟨bodyMeaning, bodyDenoted, hEq⟩ := Option.bind_eq_some_iff.mp (show (do
      let bodyValue ← Term.denote interpretation [(param, .unit)] body.term result
      return fun values argument ↦ bodyValue (argument, values)) = some meaning from denoted)
    cases hEq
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
      have extEnv : TermEnvironment host representation ctx
          (.lambda [⟨.name param, none⟩] body.term) ((param, .undefined) :: environment) := by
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
        simp only [Context.lookup?] at looked; split at looked <;> [skip; cases looked]
        rename_i same; subst same; exact absurd used hMentions
      obtain ⟨v, ev, rep⟩ := computes_of_lowerBody host representation rfl covered.2 freeTerm
        lowered assumed baseEnv.1 baseEnv.2.1 baseEnv.2.2 repOn ownTerm bodyDenoted (fun _ h ↦ h)
      exact ⟨v, ev, rep⟩
  | dual isDual ge2 written parameters kept ownKept eq =>
    subst eq
    have args : "args" ∉ body.parameters ++ declaredNames (Effect.statementsOf inner) :=
      List.not_mem_append (fun h ↦ (List.nodup_cons.mp kept).1 (by simp [h])) fun hm ↦
        (declared _ hm).2 _ ownKept (by simp)
    have paramsDisjoint : ∀ n ∈ body.parameters, n ∉ declaredNames (Effect.statementsOf inner) :=
      fun n mn hm ↦ (declared _ hm).2 _ ownParams mn
    refine ⟨_, .function (by simp), mkRep (representsFunction_map host representation
      (source := fun args extra ↦
        .closure (("args", .array (args ++ extra)) :: environment) written inner)
      (consumed := []) ?_ .nil ?_) (by
        rcases types with _ | ⟨d, _ | _⟩
        · trivial
        · cases d <;> (simp at typed; omega)
        · cases d <;> trivial)⟩
    · intro allArgs rep _ extra res called
      have lenEq : allArgs.length = body.parameters.length := rep.length_eq.symm.trans typed
      cases called with
      | host nc _ _ => exact absurd rfl (nc _ _ _)
      | closure bound evalBody =>
        rw [bindParameters?_of_named parameters lenEq, Option.some.injEq] at bound; subst bound
        refine .closure (bound := [("args", .array (allArgs ++ extra))])
          (by simp [bindParameters?]) (.block (.ifElse (choice := false) ?_ ?_)) <;>
          simp only [declaredNames, mask_nil]
        · refine .compare (.member (whole := .array (allArgs ++ extra))
            (value := .number (allArgs ++ extra).length) (.identifier (by simp)) rfl) .literal ?_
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
      have extEnv : TermEnvironment host representation ctx body.lambda
          (("args", .array (allArgs ++ extra)) :: environment) := by
        simpa [mask_nil] using extend_environment host representation
          (scope := [("args", .array (allArgs ++ extra))]) (blocked := [])
          (fun _ m ↦ by simp only [List.mem_singleton] at m; subst m; exact dualFree isDual)
          (fun _ h ↦ nomatch h) baseEnv
      exact closureAt _ _ parameters extEnv _ fun _ _ _ e ↦ e
  | pipeable isPipeable last _ parameters lastNamed _ _ eq =>
    subst eq
    refine ⟨_, .function (ne_this_of_named parameters allValid),
      mkRep (closureAt environment _ parameters baseEnv _
      fun arguments represented value evaluated ↦ ?_) (by
        rcases types with _ | ⟨d, _ | _⟩
        · trivial
        · cases d <;> try trivial
          obtain ⟨_, h | h⟩ := streamed isPipeable <;> cases h
        · cases d <;> trivial)⟩
    obtain ⟨argument, lastArgument, _, rfl⟩ :=
      host_of_forall₂ host representation represented (streamed isPipeable)
    have lastInner : last ∉ declaredNames (Effect.statementsOf inner) :=
      fun hm ↦ (declared _ hm).2 _ ownParams (List.mem_of_getLast? lastNamed)
    exact .block (.returnWhenFalse (.compare
      (.identifier ((lookup_mask_of_absent lastInner).trans
        (lookup_zip_reverse lastNamed lastArgument (typed.symm.trans represented.length_eq))))
      .literal rfl)
      (evaluatesStatements_of_evaluatesBody host evaluated))

/-- Parameters that bind names in order bind the same names to arguments and to the arguments
followed by {lit}`undefined`. -/
private theorem bindParameters?_append_undefined_of_named :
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
private theorem lookup_zip_reverse_of_nodup :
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
private theorem evaluatesAll_map_identifier_of_forall₂ {environment : Environment} :
    ∀ {names : List String} {values : List Value},
      List.Forall₂ (fun name value ↦ environment.lookup name = some value) names values →
      EvaluatesAll host environment (names.map .identifier) values
  | [], [], .nil => .nil
  | _ :: _, _ :: _, .cons looked rest =>
    .cons (.identifier looked) (evaluatesAll_map_identifier_of_forall₂ rest)

/-- A callback that forwards any single argument (with trailing arguments) or a zero-argument
call for {name}`SemanticType.unit` to a represented unary function represents that unary
function. -/
private theorem represents_unary_of_forwards {callback : Value} {domain result : SemanticType}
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
private theorem calls_piped_callback {captured : Environment} {name : String}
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
private theorem representsFunction_dataLastDenotation {declared self : Value}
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
private theorem representsFunction_curriedLastDenotation {declared self : Value}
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
    refine ⟨fun this extra narrow ↦ ?_, fun unit _ unitRepresents this extra narrow ↦ ?_⟩
    · obtain rfl : extra = [] := narrow.resolve_left Bool.false_ne_true
      exact waits [] (.inl rfl) this
    · obtain rfl : extra = [] := narrow.resolve_left Bool.false_ne_true
      obtain rfl : unit = .undefined := unitRepresents
      obtain ⟨callback, called, rep⟩ := waits [.undefined] (.inr rfl) this
      exact ⟨callback, by simpa using called, rep⟩
  | _ :: _, given, _, length, represents =>
    let ih := fun argument y ar ↦
      representsFunction_curriedLastDenotation calls (given := given ++ [argument])
        (by simp at length ⊢; omega) (represents argument y ar)
    ⟨fun a y ar ↦ (ih a y ar).1, fun a y ar ↦ (ih a y ar).2⟩

/-- The declaration that the translator writes for a dual function of the theory declares a value
that, called with values for every parameter but the first at any value of {lit}`this`, gives a
function that, called with a value for the first parameter and any arguments after it, gives a
value that represents the function applied to the values that the arguments represent, given that
the environment of the module binds the name of the declaration to a value that represents the
function. -/
theorem representsFunction_dataLastDenotation_of_implementationOf {context : Effect.Context}
    {bundles : List Reference} {functions : List (Lean.Name × String)} {reference : Reference}
    {documentation : Documentation} {typeParameters : List String}
    {monad : Option FunctionMonad} {signature : TypeTerm} {body : Body}
    {statement : TypeScript.Statement}
    (implemented : Effect.implementationOf context bundles functions reference documentation
      typeParameters monad signature body = .ok statement)
    (dual : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 = .dual)
    {environment : Environment} {self : Value}
    (bound : environment.lookup (Effect.valueNameOf (Effect.functionReferenceOf monad reference)) =
      some self)
    {first : SemanticType} {types : List SemanticType} {result : SemanticType}
    (typed : types.length + 1 = body.parameters.length)
    {f : (SemanticTypes.ofList (first :: types)).Denotation interpretation.types
      (result.Denotation interpretation.types)}
    (represents : RepresentsFunction host representation (.ofList (first :: types)) true self []
      result (Represents host representation result) f)
    {value : Value} (declared : Declares host environment statement value) :
    RepresentsFunction host representation (.ofList types) false value [] (.unary first result)
      (Represents host representation (.unary first result)) (dataLastDenotation f) := by
  obtain ⟨_, nodup, _, inner, _, shape⟩ := implementationOf_eq implemented
  cases shape with
  | plain notDual _ _ _ => exact absurd dual notDual
  | unit hUnit _ _ _ =>
    rw [isUnitParameters_eq_false_of_formOf_ne_plain (by rw [dual]; decide)] at hUnit; cases hUnit
  | pipeable isPipeable _ _ _ _ _ _ _ => exact absurd (dual.symm.trans isPipeable) (by decide)
  | dual _ _ _ _ kept _ eq =>
    subst eq; cases declared
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or] at kept
    obtain ⟨⟨_, argsName, argsAbsent⟩, ⟨pipedName, pipedAbsent⟩, nameAbsent, -⟩ := kept
    have tailNodup : body.parameters.tail.Nodup := nodup.sublist (List.tail_sublist _)
    refine representsFunction_dataLastDenotation host representation
      (count := body.parameters.length - 1) (fun given this length ↦ ?_) (by simp; omega)
      fun argument x argumentRepresents ↦ represents argument x argumentRepresents
    refine ⟨.closure ((body.parameters.tail.zip given).reverse ++
        ("args", .array given) :: environment) [.mk (.identifier "piped") none]
      (.expression (.call
        (.identifier (Effect.valueNameOf (Effect.functionReferenceOf monad reference)))
        (.identifier "piped" :: body.parameters.tail.map .identifier))), ?_,
      fun argument args value called hArgs this ↦
        calls_piped_callback host ?_ ?_ called hArgs this⟩
    · refine .closure (bound := [("args", .array given)]) (by simp [bindParameters?])
        (.block (.ifElse (choice := true) ?_ ?_)) <;> simp only [declaredNames, mask_nil]
      · refine .compare (.member (whole := .array given) (value := .number given.length)
          (.identifier (by simp)) rfl) .literal ?_
        change some (given.length == body.parameters.length - 1) = some true; simp [length]
      · refine evaluatesStatements_unpack host (values := given) body.parameters.tail 0
          (("args", .array given) :: environment) (by simp) ?_ tailNodup (by simp [declaredNames])
          (by simp [length]) (by rw [List.drop_zero]; exact .return .arrow)
        simpa [declaredNames] using fun member ↦ argsAbsent (List.mem_of_mem_tail member)
    · rw [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm pipedName),
        lookup_append_of_absent fun entry member same ↦ nameAbsent (by
          obtain ⟨key, _⟩ := entry
          exact List.mem_of_mem_tail (same ▸ (List.of_mem_zip (List.mem_reverse.mp member)).1))]
      simpa [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm argsName)] using bound
    · refine evaluatesAll_map_identifier_of_forall₂ host (names := "piped" :: body.parameters.tail)
        (.cons (by simp) ?_)
      refine ((List.forall₂_and_left _ _).mpr ⟨fun _ member ↦ member,
        lookup_zip_reverse_of_nodup (environment := ("args", .array given) :: environment)
          tailNodup (by simp [length])⟩).imp fun parameter _ ⟨member, looked⟩ ↦ ?_
      have differ : parameter ≠ "piped" := fun same ↦
        pipedAbsent (same ▸ List.mem_of_mem_tail member)
      simpa [List.lookup, beq_eq_false_iff_ne.mpr differ] using looked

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
    rw [isUnitParameters_eq_false_of_formOf_ne_plain (by rw [pipeable]; decide)] at hUnit
    cases hUnit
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

/-- The unified specification certified for a lowered declaration of a given calling form: always
proves direct evaluation at all parameters, plus the curried or piped overload for
{name}`Effect.FunctionForm.dual` and {name}`Effect.FunctionForm.pipeable`. -/
def FormRepresents (form : Effect.FunctionForm) (reference : Reference)
    (monad : Option FunctionMonad) (environment : Environment) (value : Value) :
    ∀ (types : List SemanticType) (result : SemanticType),
      (SemanticTypes.ofList types).Denotation interpretation.types
        (result.Denotation interpretation.types) → Prop
  | types, result, meant =>
    Represents host representation (.function (.ofList types) result) value meant ∧
    match form with
    | .plain => True
    | .dual => match types, meant with
      | first :: rest, meant =>
        ∀ self,
          environment.lookup (Effect.valueNameOf (Effect.functionReferenceOf monad reference)) =
            some self →
          Represents host representation (.function (.ofList (first :: rest)) result) self meant →
          RepresentsFunction host representation (.ofList rest) false value []
            (.unary first result) (Represents host representation (.unary first result))
            (dataLastDenotation meant)
      | [], _ => True
    | .pipeable =>
      ∀ (initial : List SemanticType) (piped : SemanticType) (split : types = initial ++ [piped])
          self,
        environment.lookup (Effect.valueNameOf (Effect.functionReferenceOf monad reference)) =
          some self →
        Represents host representation (.function (.ofList (initial ++ [piped])) result) self
          (split ▸ meant) →
        RepresentsFunction host representation (.ofList initial) false value []
            (.unary piped result) (Represents host representation (.unary piped result))
            (curriedLastDenotation (split ▸ meant)) ∧
          RepresentsFunction host representation (.ofList (initial ++ [.unit])) false value []
            (.unary piped result) (Represents host representation (.unary piped result))
            (unitLastDenotation (curriedLastDenotation (split ▸ meant)))

/-- Eliminates a false equality between two distinct {name}`Effect.FunctionForm` values. -/
theorem of_form_ne {f₁ f₂ : Effect.FunctionForm} {P : Prop} (ne : (f₁ == f₂) = false)
    (eq : f₁ = f₂) : P := by
  subst eq; cases f₁ <;> cases ne

/-- Eliminates a false equality between two distinct {name}`Bool` values. -/
theorem of_bool_ne {b₁ b₂ : Bool} {P : Prop} (ne : (b₁ == b₂) = false)
    (eq : b₁ = b₂) : P := by
  subst eq; cases b₁ <;> cases ne

/-- Unified form-indexed declaration certificate: proves direct evaluation and, for dual and
pipeable signatures, the curried and piped overloads directly from {name}`Effect.formOf` computed
inside the kernel. -/
theorem certifies_of_implementationOf (interpretation : Interpretation) (body : Body)
    (signature : TypeTerm) (types : List SemanticType) (result : SemanticType)
    (meaning : Context.Denotation interpretation.types [] →
      (SemanticType.ofParameters types result).Denotation interpretation.types)
    (written : Lean.Name)
    (covered : body.lambda.covered true = true)
    (free : body.lambda.captureFree interpretation (some written) = true)
    (dualFree : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 =
        .dual →
      (body.lambda.readNames interpretation (some written)).contains "args" = false)
    (streamed : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 =
        .pipeable →
      ∃ item, types.getLast? = some (.stream item) ∨ types.getLast? = some (.sequence item))
    (unitParam : Effect.isUnitParameters signature.parametersAndResult.1 = true → types = [.unit])
    (typed : types.length = body.parameters.length)
    (denoted : Term.denote interpretation [] body.lambda (SemanticType.ofParameters types result) =
      some meaning) :
    ∀ (host : Host) (representation : Representation interpretation)
      (context : Effect.Context) (bundles : List Reference)
      (functions : List (Lean.Name × String)) (reference : Reference)
      (documentation : Documentation) (typeParameters : List String)
      (monad : Option FunctionMonad) (statement : TypeScript.Statement),
      Effect.implementationOf context bundles functions reference documentation typeParameters monad
        signature body = .ok statement →
      context.mainModule = written →
      ∀ (environment : Environment),
      (∀ primitive ∈ body.lambda.primitives.flatMap grounds, primitive ∉ provedPrimitives →
        Assumption host representation primitive) →
      (∀ global ∈ body.lambda.globals, Global host representation
        (context.termContext bundles functions monad) environment global) →
      (∀ reference interpreted, interpretation.structure? reference = some interpreted →
        Structure host representation (context.termContext bundles functions monad) environment
          reference interpreted) →
      (∀ bundle ∈ interpretation.bundles, Constructs host
        (context.termContext bundles functions monad) environment bundle.1 bundle.2) →
      ∃ value, Declares host environment statement value ∧
        FormRepresents host representation
          (Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2)
          reference monad environment value types result (ofParametersDenotation (meaning ())) := by
  intro host representation context bundles functions reference documentation typeParameters monad
    statement implemented writtenIn environment assumed named structured constructed
  obtain ⟨value, declared, represents⟩ := represents_of_implementationOf host representation
    (types := types) (result := result) implemented covered (by rw [writtenIn]; exact free)
    (fun primitive member ↦ assumption_of_grounds host representation
      fun ground grounded ↦ assumed ground (List.mem_flatMap.mpr ⟨_, member, grounded⟩))
    named structured (fun bundle member ↦ bundle_of_constructs host (constructed bundle member))
    (fun isDual mem ↦ by
      rw [writtenIn] at mem
      exact Bool.noConfusion ((List.contains_iff_mem.mpr mem).symm.trans (dualFree isDual)))
    streamed unitParam typed denoted
  refine ⟨value, declared, represents, ?_⟩
  cases hForm : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 with
  | plain => trivial
  | dual =>
    cases types with
    | nil => trivial
    | cons first rest =>
      intro self bound selfRepresents
      exact representsFunction_dataLastDenotation_of_implementationOf host representation
        implemented hForm bound (by simpa using typed)
        (representsFunction_of_represents host representation selfRepresents) declared
  | pipeable =>
    intro initial piped split self bound selfRepresents
    subst split
    exact representsFunction_curriedLastDenotation_of_implementationOf host representation
      implemented covered hForm bound (by simpa using typed)
      (representsFunction_of_represents host representation selfRepresents) declared

/-- Direct lowering certificate for a palette operation lowered as a plain arrow function via
{name}`Effect.lowerBody`, matching {lit}`Palette.Operation`. -/
theorem certifies_of_lowerBody (interpretation : Interpretation) (body : Body)
    (types : List SemanticType) (result : SemanticType)
    (meaning : Context.Denotation interpretation.types [] →
      (SemanticType.ofParameters types result).Denotation interpretation.types)
    (covered : body.lambda.covered true = true)
    (free : body.lambda.captureFree interpretation none = true)
    (own : Effect.ownNames [] body.lambda = true)
    (denoted : Term.denote interpretation [] body.lambda (SemanticType.ofParameters types result) =
      some meaning) :
    ∀ (host : Host) (representation : Representation interpretation)
      (lowering : Effect.TermContext) (loweredBody : TypeScript.Body),
      lowering.readers = [] → lowering.module = none →
      Effect.lowerBody lowering body.lambda = .ok loweredBody →
      ∀ (environment : Environment),
      (∀ primitive ∈ body.lambda.primitives.flatMap grounds, primitive ∉ provedPrimitives →
        Assumption host representation primitive) →
      (∀ global ∈ body.lambda.globals, Global host representation lowering environment global) →
      (∀ reference interpreted, interpretation.structure? reference = some interpreted →
        Structure host representation lowering environment reference interpreted) →
      (∀ bundle ∈ interpretation.bundles, Constructs host lowering environment bundle.1 bundle.2) →
      ∃ value, EvaluatesBody host environment loweredBody value ∧
        Represents host representation (.ofParameters types result) value (meaning ()) := by
  intro host representation lowering loweredBody readers noModule lowered environment assumed named
    structured constructed
  exact computes_of_lowerBody host representation readers covered (by rw [noModule]; exact free)
    lowered
    (fun primitive member ↦ assumption_of_grounds host representation
      fun ground grounded ↦ assumed ground (List.mem_flatMap.mpr ⟨_, member, grounded⟩))
    named structured (fun bundle member ↦ bundle_of_constructs host (constructed bundle member))
    (representsContext_nil host representation) own denoted

end Translator.Certificate

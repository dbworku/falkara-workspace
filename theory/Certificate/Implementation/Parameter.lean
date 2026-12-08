/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Assumption.Representation
public import Certificate.Lowering.Fragment
public import Semantics.Term
public import Translator.Target.Effect.Body
import Batteries.Tactic.SeqFocus
import Certificate.Lowering.Sound
import all Translator.Target.Effect.Body
import all Translator.Target.Effect.Shape
import all Translator.Target.Effect.Term

/-!
# Parameter

The module defines the meanings of a function of parameters that takes one of them apart, after the
others, and proves how the parameters that the translator writes bind the arguments of a call: in
order, ignoring the arguments after them, or unpacked from the rest array {lit}`args` by constants
of a block.

## Shape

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
theorem lowerBinders_names {typeContext : Effect.Context} :
    ∀ {parameters : List String}, (∀ p ∈ parameters, TypeScript.isForbiddenBinder p = false) →
      Effect.lowerBinders typeContext (parameters.map fun parameter ↦ ⟨.name parameter, none⟩) =
        .ok (parameters.map fun parameter ↦ .mk (.identifier parameter) none)
  | [], _ => rfl
  | parameter :: rest, valid => by
    simp [Effect.lowerBinders, Pattern.names, valid parameter List.mem_cons_self, Effect.bindingOf,
      lowerBinders_names fun p m ↦ valid p (.tail _ m), bind, Except.bind, pure, Except.pure]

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
  | name :: _, parameter :: _, length =>
    .cons (named name parameter) (named_zip_map named (by simpa using length))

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

/-- The term of a body is covered in the place of the body of a function where the function of its
parameters is. -/
theorem covered_term {body : Body} (covered : body.lambda.covered true) :
    body.term.covered true := by
  unfold Body.lambda at covered; split at covered <;> simp_all [Term.covered]

/-- The statements of a block that gives what a body gives return what the body gives. -/
theorem evaluatesStatements_of_evaluatesBody {environment : Environment} {value : Value} :
    ∀ {body : TypeScript.Body}, EvaluatesBody host environment body value →
      EvaluatesStatements host environment (Effect.statementsOf body) value
  | .expression _, .expression evaluated =>
    .return (by simpa [declaredNames, mask_nil] using evaluated)
  | .block _, .block evaluated => evaluated

/-- A value whose calls transfer from a family of source functions indexed by all represented
arguments and the trailing arguments of the call represents every function call that the source
family represents. -/
theorem representsFunction_map {source : List Value → List Value → Value} {target : Value}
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
    rw [List.append_nil] at transfer represents
    obtain ⟨result, called, resultRep⟩ :=
      represents arguments extra represented this extra (.inl rfl)
    exact ⟨result, transfer arguments represented this extra result called, resultRep⟩
  | type :: rest, consumed, arguments, _, transfer, represented, represents =>
    fun argument x argRep ↦
      representsFunction_map (consumed := consumed ++ [type])
        (arguments := arguments ++ [argument]) (by simpa [List.append_assoc] using transfer)
        (List.rel_append represented (.cons ⟨x, argRep⟩ .nil))
        fun all extra rep ↦ represents all extra (by simpa [List.append_assoc] using rep) argument x
          argRep

/-- A closure over parameters naming the same names as another closure, whose body evaluates
whenever the inner body does at represented arguments, represents every call of the first. -/
theorem representsFunction_of_closure {environment : Environment} {names : List String}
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
theorem declaredNames_unpack {argsName : String} {rest : List TypeScript.Statement} :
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
theorem evaluatesStatements_unpack {argsName : String} {values : List Value}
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
    have hget : values.getD k .undefined = values[k] := by simp [hlt]
    simp only [List.zipIdx_cons, List.map_cons, List.cons_append]
    refine .constant
      (by rw [declaredNames_unpack]; exact List.not_mem_append notTail (disjoint name (.head _)))
      (hget ▸ Evaluates.element (.identifier ((lookup_mask_of_absent
        (by rw [declaredNames_unpack]; exact absent)).trans looked)) .literal)
      (evaluatesStatements_unpack (values := values) tail (k + 1) ((name, values[k]) :: env)
        (by simp [List.lookup, beq_eq_false_iff_ne.mpr (List.ne_of_not_mem_cons absent), looked])
        (absent <| List.mem_cons_of_mem _ ·) tailNodup
        (fun n mn ↦ disjoint n (List.mem_cons_of_mem _ mn)) (by simp at bounds; omega) ?_)
    rwa [← List.cons_getElem_drop_succ (h := hlt), List.zip_cons_cons, List.reverse_cons,
      List.append_assoc, List.singleton_append] at evaluated

/-- Parameters that bind names that strict-mode JavaScript takes for bindings in order declare no
type of {lit}`this` by the first of them. -/
theorem ne_this_of_named {names : List String} {parameters : List TypeScript.Parameter}
    (named : Named names parameters)
    (valid : ∀ name ∈ names, TypeScript.isForbiddenBinder name = false) :
    ∀ type rest, parameters ≠ .mk (.identifier "this") type :: rest := by
  rintro type rest rfl
  rcases named with _ | ⟨⟨_, ⟨⟩⟩, _⟩
  exact absurd (valid _ List.mem_cons_self) (by decide)

/-- The parameters of a function of a form other than the plain one are not the one value of the
type of one value alone. -/
theorem isUnitParameters_eq_false_of_formOf_ne_plain {parameters : List NamedType}
    {result : TypeTerm} (h : Effect.formOf parameters result ≠ .plain) :
    Effect.isUnitParameters parameters = false := by
  rcases parameters with _ | ⟨⟨_, ⟨⟩⟩, _ | _⟩ <;> simp_all [Effect.isUnitParameters, Effect.formOf]

/-- The signature of a function takes a parameter of TypeScript for every parameter, except for a
function of the one value of the type of one value alone, which takes none. -/
theorem signatureOf_parameters_length {context : Effect.Context}
    {typeParameters : List String} {monad : Option FunctionMonad} {signature : TypeTerm}
    (notUnit : Effect.isUnitParameters signature.parametersAndResult.1 = false) :
    (Effect.signatureOf context typeParameters monad signature).parameters.length =
      signature.parametersAndResult.1.length := by
  simp [Effect.signatureOf, notUnit]

end Translator.Certificate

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
        rcases hs : signature.parametersAndResult.1 with _ | ⟨⟨_, ⟨⟩⟩, _ | _⟩ <;>
          simp [Effect.isUnitParameters, hs] at hUnit
        rcases bp : body.parameters with _ | ⟨param, _ | _⟩ <;> simp [hs, bp] at length
        simp only [↓reduceIte, Effect.signatureOf, hs, Effect.isUnitParameters,
          List.zip_nil_right, List.map_nil]
        exact .unit (by simp [Effect.isUnitParameters, hs]) param bp rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine .plain notDual (fun isPipeable ↦ ?_) (namedOf hUnit) rfl
        cases lastNamed : body.parameters.getLast? with
        | none => exact List.getLast?_eq_none_iff.mp lastNamed
        | some last =>
          refine (notPipeable last _ isPipeable lastNamed
            (List.getLast?_eq_some_getLast fun empty ↦ ?_)).elim
          have zero := congrArg List.length empty
          simp_all [signatureOf_parameters_length hUnit]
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
    generalize ra : arguments.reverse = reversed at rev
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at rev
    rcases rev with _ | ⟨⟨_, rep⟩, _⟩
    exact ⟨_, by simp [← List.head?_reverse, ra], rep.1⟩

end Translator.Certificate

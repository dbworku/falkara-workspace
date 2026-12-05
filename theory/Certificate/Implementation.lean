/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Certificate.Lowering
public import Translator.Target.Effect.Body
public import Translator.Target.Effect.Shape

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
arguments represent. It defines the assumption of {lit}`Function.dual` of Effect.

## Implementation Notes

The implementation is an arrow function of all the parameters of the function at once, whose body
gives the lowered body of the function, or the value that {lit}`Function.dual` of Effect gives at
the number of the parameters and the arrow function, or a function whose last parameter is a
stream, which gives the lowered body where the stream is given. The theorem reads the function of
its parameters that the body is, which {name}`Translator.Certificate.computes_of_lowerBody` covers,
so its trust is that of the lowering, and its body is the body of the implementation, evaluated in
the environment that binds every parameter to its argument.

{lit}`Function.dual` is a function of Effect, so what it gives is an assumption: the function that
it gives at a number and a function gives, called with as many arguments as the number, what the
function gives. The theorem claims the call with every argument alone, and leaves out the call that
a pipe makes with one fewer, which the assumption does not state.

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

/-- The assumption of {lit}`Function.dual` of Effect: called with a number and a function, it gives
a function that, called with as many arguments as the number and any value of {lit}`this`, gives
what the function gives. -/
def Dual : Prop :=
  ∀ arity function, ∃ dual,
    Calls host (host.symbol (.effect "Function" "dual")) .undefined [.number arity, function] dual ∧
      ∀ this arguments result, arguments.length = arity →
        Calls host function this arguments result → Calls host dual this arguments result

/-- Gives the denotation of a function of parameters over their list of semantic types. -/
def ofParametersDenotation {t : Types} :
    ∀ {types : List SemanticType} {result : SemanticType},
      (SemanticType.ofParameters types result).Denotation t →
      (SemanticTypes.ofList types).Denotation t (result.Denotation t)
  | [], _, value => value
  | _ :: _, _, value => value

/-- The lowering of parameter binders without {lit}`undefined` gives identifier parameters in
order. -/
theorem lowerBinders_names {typeContext : Effect.Context} :
    ∀ {parameters : List String}, "undefined" ∉ parameters →
      Effect.lowerBinders typeContext (parameters.map fun parameter ↦ ⟨.name parameter, none⟩) =
        .ok (parameters.map fun parameter ↦ .mk (.identifier parameter) none)
  | [], _ => rfl
  | parameter :: rest, unnamed => by
    simp only [List.mem_cons, not_or] at unnamed
    simp only [List.map_cons, Effect.lowerBinders, Effect.boundOf, List.contains_cons,
      List.contains_nil, Bool.or_false, beq_iff_eq, unnamed.1, ↓reduceIte, Effect.bindingOf,
      Option.map_none, lowerBinders_names unnamed.2, bind, Except.bind, pure, Except.pure]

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

/-- A value whose calls transfer from a source function at all represented accumulated arguments
represents every function call that the source function represents. -/
private theorem representsFunction_map {source target : Value} {codomain : SemanticType}
    {sourceTrailing targetTrailing : Bool} :
    ∀ {types consumed : List SemanticType} {arguments : List Value}
      {f : (SemanticTypes.ofList types).Denotation interpretation.types
        (codomain.Denotation interpretation.types)},
      (∀ allArguments, List.Forall₂ (fun type argument ↦
          ∃ x, Represents host representation type argument x) (consumed ++ types) allArguments →
        ∀ this extra, (targetTrailing = true ∨ extra = []) →
          (sourceTrailing = true ∨ extra = []) ∧
            ∀ result, Calls host source this (allArguments ++ extra) result →
              Calls host target this (allArguments ++ extra) result) →
      List.Forall₂ (fun type argument ↦ ∃ x, Represents host representation type argument x)
        consumed arguments →
      RepresentsFunction host representation (SemanticTypes.ofList types) sourceTrailing source
        arguments codomain (Represents host representation codomain) f →
      RepresentsFunction host representation (SemanticTypes.ofList types) targetTrailing target
        arguments codomain (Represents host representation codomain) f
  | [], _, arguments, _, transfer, represented, represents => fun this extra narrow ↦ by
    obtain ⟨sourceNarrow, mapCall⟩ :=
      transfer arguments (by simpa using represented) this extra narrow
    obtain ⟨result, called, resultRep⟩ := represents this extra sourceNarrow
    exact ⟨result, mapCall result called, resultRep⟩
  | type :: _, consumed, arguments, _, transfer, represented, represents =>
    fun argument x argRep ↦ representsFunction_map (consumed := consumed ++ [type])
      (arguments := arguments ++ [argument]) (by simpa [List.append_assoc] using transfer)
      (List.rel_append represented (.cons ⟨x, argRep⟩ .nil)) (represents argument x argRep)

/-- A closure over parameters naming the same names as another closure, whose body evaluates
whenever the inner body does at represented arguments, represents every call of the first,
preserving trailing arguments. -/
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
    (represents : RepresentsFunction host representation (SemanticTypes.ofList types) trailing
      (.closure environment source inner) [] codomain
      (Represents host representation codomain) f) :
    RepresentsFunction host representation (SemanticTypes.ofList types) trailing
      (.closure environment written final) [] codomain
      (Represents host representation codomain) f :=
  representsFunction_map host representation (consumed := [])
    (fun arguments represented _ _ narrow ↦ ⟨narrow, fun result called ↦ by
      have argsLength : arguments.length = names.length :=
        represented.length_eq.symm.trans length
      cases called with
      | closure bound evaluated =>
        rw [bindParameters?_of_named sourceNamed argsLength, Option.some.injEq] at bound
        subst bound
        exact .closure (bindParameters?_of_named writtenNamed argsLength)
          (finished arguments represented result evaluated)
      | host notClosure _ => exact absurd rfl (notClosure _ _ _)⟩) .nil represents

/-- A function that gives, called with as many arguments as a number, what another function gives
represents every call that the other function represents with as many arguments in all. -/
theorem representsFunction_of_calls {function dual : Value} {arity : ℕ} {codomain : SemanticType}
    {types : List SemanticType}
    {f : (SemanticTypes.ofList types).Denotation interpretation.types
      (codomain.Denotation interpretation.types)}
    (calls : ∀ this arguments result, arguments.length = arity →
      Calls host function this arguments result → Calls host dual this arguments result)
    (length : types.length = arity)
    (represented : RepresentsFunction host representation (SemanticTypes.ofList types) false
      function [] codomain (Represents host representation codomain) f) :
    RepresentsFunction host representation (SemanticTypes.ofList types) false dual [] codomain
      (Represents host representation codomain) f :=
  representsFunction_map host representation (consumed := []) (fun arguments rep this extra narrow ↦
    ⟨narrow, fun result called ↦ by
      rcases narrow with h | rfl
      · cases h
      · exact calls this _ result (by simpa [← rep.length_eq] using length) called⟩) .nil
    represented

/-- The signature of a function takes a parameter of TypeScript for every parameter. -/
theorem signatureOf_parameters_length {context : Effect.Context} {typeParameters : List String}
    {monad : Option FunctionMonad} {signature : TypeTerm} :
    (Effect.signatureOf context typeParameters monad signature).parameters.length =
      signature.parametersAndResult.1.length := by
  simp [Effect.signatureOf]

/-- The implementation of a function with a body binds no parameter {lit}`undefined`, and is the
arrow function of its parameters around the lowered body, the value that {lit}`Function.dual` gives
at the number of the parameters and the arrow function where the function is an operation on a
type, or a function of the parameters whose first statement returns where the last parameter is
{lit}`undefined` and whose other statements give the lowered body where the last parameter is a
stream. -/
theorem implementationOf_eq {context : Effect.Context} {bundles : List Reference}
    {functions : List (Lean.Name × String)} {reference : Reference}
    {documentation : Documentation} {typeParameters : List String}
    {monad : Option FunctionMonad} {signature : TypeTerm} {body : Body}
    {statement : TypeScript.Statement}
    (implemented : Effect.implementationOf context bundles functions reference documentation
      typeParameters monad signature body = .ok statement) :
    "undefined" ∉ body.parameters ∧ ∃ inner written,
      Effect.lowerBody
          { theory := context.theory, readers := [], module := some context.mainModule, bundles,
            functions, monad }
          body.term = .ok inner ∧
        Named body.parameters written ∧
      ((∃ documentation exported name type typeParameters result,
          statement = .constant documentation exported name type
            (.arrow typeParameters written .lines result (Effect.arrowBodyOf inner))) ∨
        (Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 = .dual ∧
          ∃ documentation exported name type typeParameters result,
            statement = .constant documentation exported name type
              (.call (.symbol (.effect "Function" "dual"))
                [.literal (.number body.parameters.length),
                  .arrow typeParameters written .lines result (Effect.arrowBodyOf inner)])) ∨
        (Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 =
            .pipeable ∧
          ∃ last documentation exported name overloads typeParameters optional result piped,
            body.parameters.getLast? = some last ∧
            statement = .function documentation exported name overloads typeParameters written
              optional result (.returnWhen (.binary .strictEquals (.identifier last)
                (.identifier "undefined")) piped ::
                  Effect.statementsOf (Effect.arrowBodyOf inner)))) := by
  unfold Effect.implementationOf at implemented
  simp only [bind, Except.bind] at implemented
  split at implemented
  rotate_left
  · cases implemented
  rename_i length
  split at implemented
  · cases implemented
  rename_i unnamed
  split at implemented
  · cases implemented
  split at implemented
  · cases implemented
  rename_i inner lowered
  have named := named_zip_map (names := body.parameters)
    (parameters := (Effect.signatureOf context typeParameters monad signature).parameters)
    (f := fun (name, .mk _ type) ↦ TypeScript.Parameter.mk (.identifier name) type)
    (fun _ parameter ↦ by cases parameter; exact ⟨_, rfl⟩)
    (by rw [signatureOf_parameters_length]; simp only [beq_iff_eq] at length; exact length.ge)
  refine ⟨by simpa using unnamed, inner, _, lowered, named, ?_⟩
  split at implemented
  · rename_i _ _ _ last _ isPipeable lastNamed _
    simp only [pure, Except.pure, Except.ok.injEq] at implemented; subst implemented
    exact .inr (.inr ⟨isPipeable, last, _, _, _, _, _, _, _, _, lastNamed, rfl⟩)
  · simp only [pure, Except.pure, Except.ok.injEq] at implemented; subst implemented
    split
    · rename_i dual
      simp only [beq_iff_eq] at length dual; rw [length]
      exact .inr (.inl ⟨dual, _, _, _, _, _, _, rfl⟩)
    · exact .inl ⟨_, _, _, _, _, _, rfl⟩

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
  obtain ⟨item, lastTyped | lastTyped⟩ := streamed <;>
  · obtain ⟨initialTypes, rfl⟩ := List.getLast?_eq_some_iff.mp lastTyped
    have rev := List.forall₂_reverse_iff.mpr represented
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append] at rev
    cases revArgs : arguments.reverse with
    | nil => rw [revArgs] at rev; cases rev
    | cons lastArg _ =>
      rw [revArgs] at rev
      cases rev with
      | cons argRep _ =>
        obtain ⟨_, rep⟩ := argRep
        exact ⟨lastArg, by rw [← List.head?_reverse, revArgs]; rfl, rep.1⟩

/-- The declaration that the translator writes for a function of the theory with a body declares a
value that represents the function: where the implementation of the function is a declaration, and
the function of its parameters that its body is lies in the covered fragment, is free of capture,
and means a function of Lean, the declaration gives, in an environment of the module that binds no
name {lit}`undefined`, a value that, called with a value for every parameter at any value of
{lit}`this`, gives a value that represents the function applied to the values that the arguments
represent, given the model of JavaScript, the assumption of the rule of every primitive that the
body applies, the representation in the environment of every declaration of the theory that the
body names, of every structure of the theory, and of every bundled structure, the assumption of
{lit}`Function.dual` where the function is an operation on a type, and a semantic type of the last
parameter that is a stream or a sequence where the function takes a stream last. -/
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
      { theory := context.theory, readers := [], module := some context.mainModule, bundles,
        functions, monad } environment global)
    (structured : ∀ reference interpreted,
      interpretation.structure? reference = some interpreted →
        Structure host representation
          { theory := context.theory, readers := [], module := some context.mainModule, bundles,
            functions, monad } environment reference interpreted)
    (bundled : ∀ reference ∈ interpretation.bundles, Bundle host
      { theory := context.theory, readers := [], module := some context.mainModule, bundles,
        functions, monad } environment reference)
    (unbound : environment.lookup "undefined" = none)
    (dual : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 = .dual →
      Dual host)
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
  obtain ⟨unnamed, inner, written, lowered, parameters, shape⟩ := implementationOf_eq implemented
  have closureRepresents : ∀ final, (∀ arguments, List.Forall₂ (fun type argument ↦
        ∃ x, Represents host representation type argument x) types arguments → ∀ value,
      EvaluatesBody host ((body.parameters.zip arguments).reverse ++ environment)
        (Effect.arrowBodyOf inner) value →
      EvaluatesBody host ((body.parameters.zip arguments).reverse ++ environment) final value) →
      RepresentsCall host representation (.closure environment written final) (.ofList types)
        result (ofParametersDenotation (meaning ())) := by
    intro final finished
    cases bodyParams : body.parameters with
    | nil =>
      cases types with
      | cons => simp [bodyParams] at typed
      | nil =>
        have bodyLambdaEq : body.lambda = body.term := by simp [Body.lambda, bodyParams]
        rw [bodyLambdaEq] at covered free assumed named denoted
        obtain ⟨value, evaluated, represents⟩ := computes_of_lowerBody host representation rfl
          covered free lowered assumed named structured bundled
          (representsContext_nil host representation) unbound denoted
        intro this extra narrow
        rcases narrow with h | rfl
        · cases h
        have writtenNil : written = [] := by rw [bodyParams] at parameters; cases parameters; rfl
        refine ⟨value, .closure (bound := []) (by simp [writtenNil, bindParameters?]) ?_,
          represents⟩
        have evaluatedBody : EvaluatesBody host ((body.parameters.zip []).reverse ++ environment)
            (Effect.arrowBodyOf inner) value := by
          simpa [bodyParams] using evaluatesBody_arrowBodyOf host evaluated
        simpa [bodyParams] using finished [] .nil value evaluatedBody
    | cons first rest =>
      cases types with
      | nil => simp [bodyParams] at typed
      | cons firstType restTypes =>
        have loweredLambda : Effect.lowerBody
            { theory := context.theory, readers := [], module := some context.mainModule, bundles,
              functions, monad } body.lambda =
            .ok (.expression (.arrow []
              (body.parameters.map fun parameter ↦ .mk (.identifier parameter) none) .inline none
              (Effect.arrowBodyOf inner))) := by
          have binders := lowerBinders_names (typeContext :=
            { theory := context.theory, mainModule := Lean.Name.anonymous, channels := false })
            (bodyParams ▸ unnamed)
          simp only [List.map_cons] at binders
          rw [Body.lambda, bodyParams]
          simp only [List.map_cons, Effect.lowerBody, List.filter_nil, Option.filter_none,
            Option.map_none, binders, lowered, bind, Except.bind, pure, Except.pure]
        obtain ⟨_, evaluated, represents⟩ := computes_of_lowerBody host representation rfl
          covered free loweredLambda assumed named structured bundled
          (representsContext_nil host representation) unbound denoted
        cases evaluated
        have sourceNamed : Named body.parameters
            (body.parameters.map fun parameter ↦ .mk (.identifier parameter) none) :=
          List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ ↦ ⟨none, rfl⟩)
        have rep := representsFunction_of_closure host representation sourceNamed parameters typed
          finished represents
        exact representsFunction_map host representation (consumed := [])
          (fun _ _ _ _ narrow ↦ ⟨.inl rfl, fun _ h ↦ h⟩) .nil rep
  rcases shape with ⟨_, _, _, _, _, _, rfl⟩ | ⟨isDual, _, _, _, _, _, _, rfl⟩ |
    ⟨isPipeable, last, _, _, _, _, _, _, _, _, lastNamed, rfl⟩
  · exact ⟨_, .constant .arrow, closureRepresents _ fun _ _ _ evaluated ↦ evaluated⟩
  · obtain ⟨function, calls, same⟩ := dual isDual body.parameters.length
      (.closure environment written (Effect.arrowBodyOf inner))
    exact ⟨function, .constant (.call (by simp) (by simp) .symbol
        (.cons .literal (.cons .arrow .nil)) calls),
      representsFunction_of_calls host representation same typed
        (closureRepresents _ fun _ _ _ evaluated ↦ evaluated)⟩
  · refine ⟨_, .function, closureRepresents _ fun arguments represented value evaluated ↦ ?_⟩
    obtain ⟨argument, lastArgument, identity, rfl⟩ :=
      host_of_forall₂ host representation represented (streamed isPipeable)
    have length : body.parameters.length = arguments.length :=
      typed.symm.trans represented.length_eq
    refine .block (.returnWhenFalse (.compare
      (.identifier (lookup_zip_reverse lastNamed lastArgument length)) (.undefined ?_) rfl)
      (evaluatesStatements_of_evaluatesBody host evaluated))
    rw [lookup_append_of_absent]
    · exact unbound
    · intro entry member same
      exact unnamed (same ▸ (List.of_mem_zip (List.mem_reverse.mp member)).1)

end Translator.Certificate

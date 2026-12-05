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
arguments represent. It defines the term of the function of its parameters that a body is, and the
assumption of {lit}`Function.dual` of Effect.

## Implementation Notes

The implementation is an arrow function of all the parameters of the function at once, whose body
gives the lowered body of the function, or the value that {lit}`Function.dual` of Effect gives at
the number of the parameters and the arrow function, or a function whose last parameter is a
stream, which gives the lowered body where the stream is given. The theorem reads the function of
its parameters that the body is, a function of one parameter for every parameter, which the
lowering writes as one arrow function of one parameter in another, and which
{name}`Translator.Certificate.computes_of_lowerBody` covers, so its trust is that of the lowering,
and the body of the innermost arrow function is the body of the implementation, evaluated in the
environment that binds every parameter to its argument, as the arrow function of all the
parameters evaluates it.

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

namespace Translator.Core

/-- Gives the term of the function of its parameters that a body is, a function of one parameter
for every parameter, the first outermost. -/
def Body.lambda (body : Body) : Term :=
  body.parameters.foldr (fun parameter term ↦ .lambda ⟨.name parameter, none⟩ term) body.term

end Translator.Core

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

/-- Gives the body that the lowering gives the function of parameters whose body the lowering gives
a body: an arrow function of one parameter for every parameter, the first outermost. -/
def arrowsOf (parameters : List String) (body : TypeScript.Body) : TypeScript.Body :=
  parameters.foldr (fun parameter body ↦ .expression (.arrow [] [.mk (.identifier parameter) none]
    .inline none (Effect.arrowBodyOf body))) body

/-- The lowering without readers of a function of parameters other than {lit}`undefined` gives an
arrow function of one parameter for every parameter around the lowered body. -/
theorem lowerBody_arrowsOf {lowering : Effect.TermContext} (readers : lowering.readers = [])
    {term : Term} {inner : TypeScript.Body} (lowered : Effect.lowerBody lowering term = .ok inner) :
    ∀ {parameters : List String}, "undefined" ∉ parameters →
      Effect.lowerBody lowering
          (parameters.foldr (fun parameter term ↦ .lambda ⟨.name parameter, none⟩ term) term) =
        .ok (arrowsOf parameters inner)
  | [], _ => lowered
  | parameter :: rest, unnamed => by
    simp only [List.mem_cons, not_or] at unnamed
    simp only [List.foldr_cons, Effect.lowerBody, filter_readers readers, Effect.boundOf,
      List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq, unnamed.1, ↓reduceIte,
      Effect.bindingOf, Option.filter_none, Option.map_none,
      lowerBody_arrowsOf readers lowered unnamed.2, bind,
      Except.bind, pure, Except.pure, arrowsOf]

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

/-- Parameters that bind names in order bind them to as many arguments, the name bound last
first. -/
theorem bindParameters?_of_named :
    ∀ {names : List String} {parameters : List TypeScript.Parameter} {arguments : List Value},
      Named names parameters → arguments.length = names.length →
      bindParameters? parameters arguments = some (names.zip arguments).reverse
  | [], [], [], .nil, _ => rfl
  | _ :: _, _ :: _, [], _, length => by simp at length
  | name :: _, _ :: _, argument :: _, .cons ⟨type, rfl⟩ rest, length => by
    simp only [bindParameters?, bind?, List.headD_cons, List.tail_cons,
      bindParameters?_of_named rest (by simpa using length), Option.bind_eq_bind, Option.bind_some,
      List.zip_cons_cons, List.reverse_cons]
    rfl

/-- The statements of a block that gives what a body gives return what the body gives. -/
theorem evaluatesStatements_of_evaluatesBody {environment : Environment} {value : Value} :
    ∀ {body : TypeScript.Body}, EvaluatesBody host environment body value →
      EvaluatesStatements host environment (Effect.statementsOf body) value
  | .expression _, .expression evaluated => .return evaluated
  | .block _, .block evaluated => evaluated

/-- The arrow functions of one parameter for every parameter, after the parameters that some
arguments are given for, represent at a function the function that the arrow function of all the
parameters represents called with the arguments, where its body gives what the body of the
innermost arrow function gives, for arguments that represent values of the types of the
parameters. -/
theorem representsCall_of_arrowsOf {environment : Environment} {names : List String}
    {written : List TypeScript.Parameter} (parameters : Named names written)
    {body final : TypeScript.Body} {types : List SemanticType} {result : SemanticType}
    (finished : ∀ arguments, List.Forall₂ (fun type argument ↦
        ∃ x, Represents host representation type argument x) types arguments → ∀ value,
      EvaluatesBody host ((names.zip arguments).reverse ++ environment) (Effect.arrowBodyOf body)
        value →
      EvaluatesBody host ((names.zip arguments).reverse ++ environment) final value) :
    ∀ {rest : List String} {consumed : List String} {consumedTypes restTypes : List SemanticType}
      {arguments : List Value} {f : (restTypes.foldr .function result).Denotation
        interpretation.types} {value : Value},
      names = consumed ++ rest → types = consumedTypes ++ restTypes →
      rest.length = restTypes.length → consumed.length = arguments.length →
      List.Forall₂ (fun type argument ↦ ∃ x, Represents host representation type argument x)
        consumedTypes arguments →
      EvaluatesBody host ((consumed.zip arguments).reverse ++ environment)
        (Effect.arrowBodyOf (arrowsOf rest body)) value →
      Represents host representation (restTypes.foldr .function result) value f →
      RepresentsCall host representation (.closure environment written final) arguments
        rest.length (restTypes.foldr .function result) f
  | [], consumed, consumedTypes, [], arguments, f, value, named, typed, _, length, represented,
      evaluated, represents => by
    subst named typed
    simp only [List.append_nil] at parameters finished
    intro this
    refine ⟨value, .closure (bindParameters?_of_named parameters length.symm) ?_, represents⟩
    exact finished arguments represented value evaluated
  | [], _, _, _ :: _, _, _, _, _, _, length, _, _, _, _ => by simp at length
  | _ :: _, _, _, [], _, _, _, _, _, length, _, _, _, _ => by simp at length
  | parameter :: rest, consumed, consumedTypes, type :: restTypes, arguments, f, value, named,
      typed, length, consumedLength, represented, evaluated, represents => by
    intro argument x argumentRepresents
    change EvaluatesBody host _ (.expression (.arrow [] [.mk (.identifier parameter) none] .inline
      none (Effect.arrowBodyOf (arrowsOf rest body)))) value at evaluated
    cases evaluated with
    | expression evaluated =>
      cases evaluated
      obtain ⟨called, calls, calledRepresents⟩ :=
        represents .undefined argument x [] argumentRepresents
      cases calls with
      | closure bound evaluated =>
        simp only [bindParameters?, bind?, List.headD_cons, Option.bind_eq_bind, Option.bind_some,
          List.nil_append, Option.pure_def, Option.some.injEq] at bound
        subst bound
        refine representsCall_of_arrowsOf parameters finished (consumed := consumed ++ [parameter])
          (consumedTypes := consumedTypes ++ [type]) (by simp [named]) (by simp [typed])
          (by simpa using length) (by simp [consumedLength])
          (List.rel_append represented (.cons ⟨x, argumentRepresents⟩ .nil)) ?_ calledRepresents
        simpa [List.zip_append consumedLength] using evaluated
      | host notClosure _ => exact absurd rfl (notClosure _ _ _)

/-- A function that gives, called with as many arguments as a number, what another function gives
represents every call that the other function represents with as many arguments in all. -/
theorem representsCall_of_calls {function dual : Value} {arity : ℕ}
    (calls : ∀ this arguments result, arguments.length = arity →
      Calls host function this arguments result → Calls host dual this arguments result) :
    ∀ {count : ℕ} {arguments : List Value} {type : SemanticType}
      {f : type.Denotation interpretation.types}, arguments.length + count = arity →
      RepresentsCall host representation function arguments count type f →
      RepresentsCall host representation dual arguments count type f
  | 0, _, _, _, length, represented => fun this ↦ by
    obtain ⟨result, called, represents⟩ := represented this
    exact ⟨result, calls this _ result length called, represents⟩
  | count + 1, _, type, _, length, represented => by
    cases type with
    | function | positional =>
      exact fun argument x argumentRepresents ↦ representsCall_of_calls calls (count := count)
        (by rw [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 count]
            exact length)
        (represented argument x argumentRepresents)
    | _ => exact False.elim represented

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
    (f := fun (name, parameter) ↦ match parameter with
      | .mk _ type => TypeScript.Parameter.mk (.identifier name) type)
    (fun _ parameter ↦ by cases parameter; exact ⟨_, rfl⟩)
    (by rw [signatureOf_parameters_length]; simp only [beq_iff_eq] at length; exact length.ge)
  refine ⟨by simpa using unnamed, inner, _, lowered, named, ?_⟩
  split at implemented
  · rename_i _ _ _ last _ isPipeable lastNamed _
    simp only [pure, Except.pure, Except.ok.injEq] at implemented
    subst implemented
    exact .inr (.inr ⟨isPipeable, last, _, _, _, _, _, _, _, _, lastNamed, rfl⟩)
  · simp only [pure, Except.pure, Except.ok.injEq] at implemented
    subst implemented
    split
    · rename_i dual
      simp only [beq_iff_eq] at length dual
      rw [length]
      exact .inr (.inl ⟨dual, _, _, _, _, _, _, rfl⟩)
    · exact .inl ⟨_, _, _, _, _, _, rfl⟩

/-- The last of names bound in order to as many arguments is bound to the last argument. -/
theorem lookup_zip_reverse {names : List String} {arguments : List Value} {last : String}
    {argument : Value} {environment : Environment} (lastNamed : names.getLast? = some last)
    (lastArgument : arguments.getLast? = some argument) (length : names.length = arguments.length) :
    ((names.zip arguments).reverse ++ environment).lookup last = some argument := by
  obtain ⟨initial, rfl⟩ := List.getLast?_eq_some_iff.mp lastNamed
  obtain ⟨initialArguments, rfl⟩ := List.getLast?_eq_some_iff.mp lastArgument
  rw [List.zip_append (by simpa using length)]
  simp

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
    have reversed := List.forall₂_reverse_iff.mpr represented
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.singleton_append] at reversed
    cases reversing : arguments.reverse with
    | nil =>
      rw [reversing] at reversed
      cases reversed
    | cons argument _ =>
      rw [reversing] at reversed
      cases reversed with
      | cons argumentRepresents _ =>
        obtain ⟨_, argumentRepresents⟩ := argumentRepresents
        exact ⟨argument, by rw [← List.head?_reverse, reversing]; rfl, argumentRepresents.1⟩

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
      (types.foldr .function result).Denotation interpretation.types}
    (denoted : Term.denote interpretation [] body.lambda (types.foldr .function result) =
      some meaning) :
    ∃ value, Declares host environment statement value ∧
      RepresentsCall host representation value [] body.parameters.length
        (types.foldr .function result) (meaning ()) := by
  obtain ⟨unnamed, inner, written, lowered, parameters, shape⟩ := implementationOf_eq implemented
  obtain ⟨value, evaluated, represents⟩ := computes_of_lowerBody host representation rfl covered
    free (lowerBody_arrowsOf rfl lowered unnamed) assumed named structured bundled
    (representsContext_nil host representation) unbound denoted
  -- The function of all the parameters gives, called with every argument, what the innermost
  -- arrow function of one parameter gives, where its body gives what the lowered body gives.
  have curried : ∀ final, (∀ arguments, List.Forall₂ (fun type argument ↦
        ∃ x, Represents host representation type argument x) types arguments → ∀ value,
      EvaluatesBody host ((body.parameters.zip arguments).reverse ++ environment)
        (Effect.arrowBodyOf inner) value →
      EvaluatesBody host ((body.parameters.zip arguments).reverse ++ environment) final value) →
      RepresentsCall host representation (.closure environment written final) []
        body.parameters.length (types.foldr .function result) (meaning ()) :=
    fun _ finished ↦ representsCall_of_arrowsOf host representation parameters finished
      (consumed := []) (consumedTypes := []) rfl rfl typed.symm rfl .nil
      (evaluatesBody_arrowBodyOf host evaluated) represents
  rcases shape with ⟨_, _, _, _, _, _, rfl⟩ | ⟨isDual, _, _, _, _, _, _, rfl⟩ |
    ⟨isPipeable, last, _, _, _, _, _, _, _, _, lastNamed, rfl⟩
  · exact ⟨_, .constant .arrow, curried _ fun _ _ _ evaluated ↦ evaluated⟩
  · -- The function that `Function.dual` gives gives what the arrow function gives.
    obtain ⟨function, calls, same⟩ := dual isDual body.parameters.length
      (.closure environment written (Effect.arrowBodyOf inner))
    exact ⟨function, .constant (.call (by simp) (by simp) .symbol
        (.cons .literal (.cons .arrow .nil)) calls),
      representsCall_of_calls host representation same (by simp)
        (curried _ fun _ _ _ evaluated ↦ evaluated)⟩
  · -- The last argument, a stream, is a value of the host, so no `undefined`, and the function
    -- gives the lowered body.
    refine ⟨_, .function, curried _ fun arguments represented value evaluated ↦ ?_⟩
    obtain ⟨argument, lastArgument, identity, rfl⟩ :=
      host_of_forall₂ host representation represented (streamed isPipeable)
    have length : body.parameters.length = arguments.length := by
      rw [← typed]
      exact represented.length_eq
    refine .block (.returnWhenFalse (.compare
      (.identifier (lookup_zip_reverse lastNamed lastArgument length)) (.undefined ?_) rfl)
      (evaluatesStatements_of_evaluatesBody host evaluated))
    rw [lookup_append_of_absent]
    · exact unbound
    · intro entry member same
      exact unnamed (same ▸ (List.of_mem_zip (List.mem_reverse.mp member)).1)

end Translator.Certificate

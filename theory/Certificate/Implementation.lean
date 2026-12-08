/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Implementation.Curried
public import Certificate.Implementation.Parameter
public import Certificate.Lowering.Sound
import all Translator.Target.Effect.Body
import all Translator.Target.Effect.Declaration
import all Translator.Target.Effect.Shape
import all Translator.Target.Effect.Term
public import Certificate.Assumption
import Certificate.Lowering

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

A dual operation on a type checks {lit}`args.length === n - 1` and returns a data-last callback
when called with one fewer argument, and otherwise unpacks {lit}`args[0]`, ..., {lit}`args[n - 1]`
into the lowered body, in the other block. The theorems prove both calls from the model of
JavaScript alone, with no assumption of the host for {lit}`Function.dual`.

The function that waits for the argument that a pipe gives calls the function by its own name, which
it reads in the environment of the module, which the model is given. So the theorems of the calls
without that argument take a value that the environment binds the name to and that represents the
function, as the theorem of the call with every argument proves of the value that the declaration
gives, and the statements compose without a circle.

## Bundle

The module proves that the primitive constructor that the translator writes for a bundled structure
represents the structure: the value that its declaration gives, called on a literal object of a
property for every field of the structure, gives a value that holds every property of the object,
so that a constructor of a bundled structure that evaluates to it meets the representation of the
bundled structure that the lowering takes as a hypothesis.

## Implementation Notes

The primitive constructor reads {lit}`pipe` and the brand from the module of its root, which the
model gives as values of the environment of the module or of the host, so the theorem takes as a
hypothesis that {lit}`pipe` evaluates to a value and the brand to a string that names no field, and
that no field takes the name {lit}`pipe`, as the object that the constructor gives holds
{lit}`pipe` and the brand after the fields. The model gives the function {lit}`pipe` of a root no
value, as it reads {lit}`this` and {lit}`arguments`, so the theorem holds at any value of
{lit}`pipe`.

## Declaration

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

variable (host : Host)

/-- Tells whether a value is the primitive constructor that the translator writes for a bundled
structure of the names of its fields: the closure of the parameter {lit}`fields` over an
environment that gives the object of the fields, of {lit}`pipe`, and of the brand, where, after any
object of the fields, {lit}`pipe` evaluates to a value and the brand to a string, and neither the
string nor {lit}`pipe` names a field. -/
private def Primitive (function : Value) (names : List String) : Prop :=
  ∃ environment type pipe brand key,
    function = .closure environment [.mk (.identifier "fields") type]
      (.expression (Effect.bundleObjectOf names pipe brand)) ∧
    "pipe" ∉ names ∧ key ∉ names ∧
    ∀ object, (∃ value, Evaluates host (("fields", object) :: environment) pipe value) ∧
      Evaluates host (("fields", object) :: environment) brand (.string key)

/-- Tells whether the constructor that the lowering calls on the object of the fields of a bundled
structure of the names of its fields evaluates in an environment to the value that the declaration
of its primitive constructor that the translator writes gives in an environment of its module, where
{lit}`pipe` evaluates to a value and the brand to a string that names no field. -/
def DeclaresPrimitive (lowering : Effect.TermContext) (environment : Environment)
    (reference : Reference) (names : List String) : Prop :=
  ∀ constructor, Effect.lowerBody lowering (.construct reference none []) =
      .ok (.expression (.call constructor [.object []])) →
    ∃ (context : Effect.Context) (root : Root) (typeParameters : List (TypeParameter Argument))
      (fields : List (Field TypeTerm)) (declaring : Environment) (function pipe : Value)
      (key : String), fields.map (·.name) = names ∧ key ∉ names ∧
      Evaluates host environment constructor function ∧
      Declares host declaring (Effect.primitiveOf context reference root typeParameters fields)
        function ∧
      Evaluates host declaring (Effect.rootMembersOf context reference root).1 pipe ∧
      Evaluates host declaring (Effect.rootMembersOf context reference root).2 (.string key)

/-- The properties that read every field of an object from the property of its name of the object
of {lit}`fields`, before properties of given values, evaluate to the fields and then those values,
where the object holds every field. -/
private theorem evaluatesProperties_fields {environment : Environment}
    {object : List (String × Value)} (looked : environment.lookup "fields" = some (.object object))
    {rest : List TypeScript.Property} {restValues : List (String × Value)}
    (evaluatedRest : EvaluatesProperties host environment rest restValues) :
    ∀ {values : List (String × Value)}, (∀ entry ∈ values, object.lookup entry.1 = some entry.2) →
      EvaluatesProperties host environment
        ((values.map (·.1)).map (fun name ↦ .mk none name (.member (.identifier "fields") name)) ++
          rest) (values ++ restValues)
  | [], _ => evaluatedRest
  | (_, _) :: _, held =>
    .cons (.member (.identifier looked) (held _ List.mem_cons_self))
      (evaluatesProperties_fields looked evaluatedRest fun entry member ↦
        held entry (List.mem_cons_of_mem _ member))

/-- The primitive constructor that the translator writes for a bundled structure of distinct names
of its fields gives, called on a literal object of a property for every name in order at any value
of {lit}`this`, a value that holds every property of the object. -/
private theorem calls_of_primitive {function : Value} {names : List String}
    (primitive : Primitive host function names) (distinct : names.Nodup)
    {values : List (String × Value)} (named : values.map (·.1) = names) (this : Value) :
    ∃ result, Calls host function this [.object values.reverse] result ∧
      ∀ entry ∈ values, host.Property result entry.1 entry.2 := by
  obtain ⟨environment, type, pipe, brand, key, rfl, pipeAbsent, keyAbsent, evaluated⟩ := primitive
  obtain ⟨⟨pipeValue, pipeEvaluated⟩, brandEvaluated⟩ := evaluated (.object values.reverse)
  have distinctValues : (values.reverse.map (·.1)).Nodup := by
    rw [List.map_reverse, named]; exact List.nodup_reverse.mpr distinct
  have held : ∀ entry ∈ values, values.reverse.lookup entry.1 = some entry.2 :=
    fun entry member ↦ lookup_of_mem distinctValues (List.mem_reverse.mpr member)
  refine ⟨.object (values ++ [("pipe", pipeValue), (key, .string key)]).reverse,
    .closure (bound := [("fields", .object values.reverse)]) (by simp [bindParameters?, bind?])
      (.expression (.object ?_)), fun entry member ↦ ?_⟩
  · rw [← named]
    exact evaluatesProperties_fields host (by simp [List.lookup])
      (.cons pipeEvaluated (.computed brandEvaluated brandEvaluated .nil)) held
  · have named' : entry.1 ∈ names := named ▸ List.mem_map_of_mem member
    have := held entry member
    change List.lookup _ _ = _
    grind [List.lookup]

/-- A name of at least six characters other than {lit}`fields` gives a name other than
{lit}`fields` after any other name. -/
private theorem append_ne_fields {first second : String} (long : 6 ≤ second.length)
    (differ : second ≠ "fields") : first ++ second ≠ "fields" := fun same ↦ by
  have length := congrArg String.length same
  rw [String.length_append, show "fields".length = 6 by decide] at length
  exact differ (by simpa [String.length_eq_zero_iff.mp (by omega : first.length = 0)] using same)

/-- Neither the {lit}`pipe` member nor the brand of a root is named {lit}`fields`. -/
private theorem rootMember_cons_fields {environment : Environment} {object value : Value}
    {expression : TypeScript.Expression}
    (form : (∃ name, name ≠ "fields" ∧ expression = .identifier name) ∨
      ∃ symbol, expression = .symbol symbol)
    (eval : Evaluates host environment expression value) :
    Evaluates host (("fields", object) :: environment) expression value := by
  rcases form with ⟨name, neFields, rfl⟩ | ⟨symbol, rfl⟩ <;> cases eval
  exacts [.identifier (by simp [List.lookup, beq_eq_false_iff_ne.mpr neFields, *]), .symbol]

/-- The declaration of the primitive constructor of a bundled structure that the translator writes
gives the primitive constructor of the names of the fields of the structure, whether the structure
is its own root or applies another root, where {lit}`pipe` evaluates to a value and the brand to a
string that names no field, and {lit}`pipe` names no field. -/
private theorem primitive_of_declares {context : Effect.Context} {reference : Reference}
    {root : Root}
    {typeParameters : List (TypeParameter Argument)} {fields : List (Field TypeTerm)}
    {environment : Environment} {function pipeValue : Value} {key : String}
    (declared : Declares host environment
      (Effect.primitiveOf context reference root typeParameters fields) function)
    (pipeAbsent : "pipe" ∉ fields.map (·.name)) (keyAbsent : key ∉ fields.map (·.name))
    (piped : Evaluates host environment (Effect.rootMembersOf context reference root).1 pipeValue)
    (branded : Evaluates host environment (Effect.rootMembersOf context reference root).2
      (.string key)) :
    Primitive host function (fields.map (·.name)) := by
  have neFields : ∀ r : Reference,
      Effect.pipeNameOf r ≠ "fields" ∧ Effect.typeIdNameOf r ≠ "fields" := fun r ↦ by
    refine ⟨?_, ?_⟩ <;> simp only [Effect.pipeNameOf, Effect.typeIdNameOf] <;>
      split <;> first | decide | exact append_ne_fields (by decide) (by decide)
  have memberForm : ∀ member, member ≠ "fields" → ∀ r : Reference,
      (∃ name, name ≠ "fields" ∧
        Effect.theoryMemberOf context.theory context.mainModule r member = .identifier name) ∨
      ∃ symbol,
        Effect.theoryMemberOf context.theory context.mainModule r member = .symbol symbol := by
    intro member neF r; unfold Effect.theoryMemberOf
    split
    exacts [.inl ⟨member, neF, rfl⟩, .inr ⟨_, rfl⟩]
  unfold Effect.primitiveOf Effect.fieldsArrow at declared
  rcases declared with ⟨⟨⟩⟩
  refine ⟨_, _, _, _, key, rfl, pipeAbsent, keyAbsent, fun object ↦ ?_⟩
  cases root with
  | own _ _ =>
    exact ⟨⟨pipeValue, rootMember_cons_fields host (.inl ⟨_, (neFields reference).1, rfl⟩) piped⟩,
      rootMember_cons_fields host (.inl ⟨_, (neFields reference).2, rfl⟩) branded⟩
  | label label _ =>
    exact ⟨⟨pipeValue, rootMember_cons_fields host (memberForm _ (neFields label).1 label) piped⟩,
      rootMember_cons_fields host (memberForm _ (neFields label).2 label) branded⟩

/-- A bundled structure of names of its fields other than {lit}`pipe` is represented in an
environment where the constructor that the lowering calls on the object of its fields evaluates to
the value that the declaration of its primitive constructor that the translator writes gives. -/
theorem bundle_of_declaresPrimitive {lowering : Effect.TermContext} {environment : Environment}
    {reference : Reference} {names : List String} (pipeAbsent : "pipe" ∉ names)
    (declared : DeclaresPrimitive host lowering environment reference names) :
    Bundle host lowering environment reference names := fun constructor lowered ↦ by
  obtain ⟨_, _, _, _, _, function, _, _, rfl, keyAbsent, evaluated, declares, piped, branded⟩ :=
    declared constructor lowered
  exact ⟨function, evaluated, fun _ named distinct this ↦ calls_of_primitive host
    (primitive_of_declares host declares pipeAbsent keyAbsent piped branded) distinct named this⟩

end Translator.Certificate

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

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
  cases shape with
  | plain _ _ parameters eq =>
    subst eq; have rf := closureAt environment _ parameters baseEnv _ fun _ _ _ e ↦ e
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
      exact ⟨res, .closure (by simpa [bindParameters?, bind?] using hBind) hBody, hRes⟩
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

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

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
    (covered : body.lambda.covered true)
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
  obtain ⟨_, nodup, _, inner, lowered, shape⟩ := implementationOf_eq implemented
  cases shape with
  | plain notDual _ _ _ => exact absurd dual notDual
  | unit hUnit _ _ _ =>
    rw [isUnitParameters_eq_false_of_formOf_ne_plain (by rw [dual]; decide)] at hUnit; cases hUnit
  | pipeable isPipeable _ _ _ _ _ _ _ => exact absurd (dual.symm.trans isPipeable) (by decide)
  | dual _ _ _ _ kept ownKept eq =>
    subst eq; cases declared
    simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or] at kept
    obtain ⟨⟨_, argsName, argsAbsent⟩, ⟨pipedName, -⟩, nameAbsent, -⟩ := kept
    let name := Effect.valueNameOf (Effect.functionReferenceOf monad reference)
    let rest := (body.parameters.zipIdx.map fun (param, i) ↦ TypeScript.Statement.constant none
      false param none (.element (.identifier "args") (.literal (.number i)))) ++
      Effect.statementsOf inner
    -- The constants after the early return hide neither the rest array nor the function itself.
    have absent : ∀ k ∈ ["args", name], k ∉ declaredNames rest := fun k member hidden ↦ by
      rw [declaredNames_unpack] at hidden
      rcases List.mem_append.mp hidden with parameter | declaredMember
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl
        · exact argsAbsent parameter
        · exact nameAbsent parameter
      · exact (declaredNames_of_lowerBody host representation rfl (covered_term covered) lowered _
          declaredMember).2 _ ownKept (by simp at member ⊢; tauto)
    refine representsFunction_dataLastDenotation host representation
      (count := body.parameters.length - 1) (fun given this length ↦ ?_) (by simp; omega)
      fun argument x argumentRepresents ↦ represents argument x argumentRepresents
    let captured := mask (declaredNames rest) (("args", .array given) :: environment)
    have argsLooked : captured.lookup "args" = some (.array given) := by
      rw [lookup_mask_of_absent (absent _ (by simp))]; simp [List.lookup]
    refine ⟨.closure captured [.mk (.identifier "piped") none]
      (.expression (.call (.identifier name) (.identifier "piped" ::
        (List.range (body.parameters.length - 1)).map fun i ↦
          .element (.identifier "args") (.literal (.number i))))), ?_,
      forwards_piped_callback host (fun argument ↦ ?_) fun argument ↦ ?_⟩
    · refine .closure (bound := [("args", .array given)]) (by simp [bindParameters?])
        (.block (.returnWhenTrue ?_ .arrow))
      refine .compare (.member (whole := .array given) (value := .number given.length)
        (.identifier argsLooked) rfl) .literal ?_
      change some (given.length == body.parameters.length - 1) = some true; simp [length]
    · rw [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm pipedName),
        lookup_mask_of_absent (absent _ (by simp)), List.lookup,
        beq_eq_false_iff_ne.mpr (Ne.symm argsName)]
      exact bound
    · have looked : (("piped", argument) :: captured).lookup "args" = some (.array given) := by
        simpa [List.lookup] using argsLooked
      rw [← length]
      exact .cons (.identifier (by simp [List.lookup])) (evaluatesAll_range_element host looked)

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
    (dualFree : (Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 !=
        .dual || !(body.lambda.readNames interpretation (some written)).contains "args") = true)
    (streamed : (Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 !=
        .pipeable || match types.getLast? with
          | some (.stream _) | some (.sequence _) => true
          | _ => false) = true)
    (unitParam : (!Effect.isUnitParameters signature.parametersAndResult.1 ||
        match types with | [.unit] => true | _ => false) = true)
    (typed : types.length = body.parameters.length)
    (denoted : Term.denote interpretation [] body.lambda (SemanticType.ofParameters types result) =
      some meaning)
    (unpiped : interpretation.bundles.all (!·.2.contains "pipe") = true) :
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
      (∀ bundle ∈ interpretation.bundles, DeclaresPrimitive host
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
    named structured (fun bundle member ↦
      bundle_of_declaresPrimitive host (by grind) (constructed bundle member))
    (fun isDual mem ↦ by
      rw [writtenIn] at mem
      simp [isDual, mem] at dualFree)
    (fun isPipe ↦ by
      simp only [isPipe, bne_self_eq_false, Bool.false_or] at streamed
      cases hLast : types.getLast? with
      | none => simp [hLast] at streamed
      | some last => cases last with
        | stream item => exact ⟨item, .inl rfl⟩
        | sequence item => exact ⟨item, .inr rfl⟩
        | _ => simp [hLast] at streamed)
    (fun isUnit ↦ by
      simp only [isUnit, Bool.not_true, Bool.false_or] at unitParam
      cases types with
      | nil => cases unitParam
      | cons head tail => cases head <;> cases tail <;> first | rfl | cases unitParam)
    typed denoted
  refine ⟨value, declared, represents, ?_⟩
  cases hForm : Effect.formOf signature.parametersAndResult.1 signature.parametersAndResult.2 with
  | plain => trivial
  | dual =>
    cases types with
    | nil => trivial
    | cons first rest =>
      intro self bound selfRepresents
      exact representsFunction_dataLastDenotation_of_implementationOf host representation
        implemented covered hForm bound (by simpa using typed)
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
      some meaning)
    (unpiped : interpretation.bundles.all (!·.2.contains "pipe") = true) :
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
      (∀ bundle ∈ interpretation.bundles,
        DeclaresPrimitive host lowering environment bundle.1 bundle.2) →
      ∃ value, EvaluatesBody host environment loweredBody value ∧
        Represents host representation (.ofParameters types result) value (meaning ()) := by
  intro host representation lowering loweredBody readers noModule lowered environment assumed named
    structured constructed
  exact computes_of_lowerBody host representation readers covered (by rw [noModule]; exact free)
    lowered
    (fun primitive member ↦ assumption_of_grounds host representation
      fun ground grounded ↦ assumed ground (List.mem_flatMap.mpr ⟨_, member, grounded⟩))
    named structured (fun bundle member ↦
      bundle_of_declaresPrimitive host (by grind) (constructed bundle member))
    (representsContext_nil host representation) own denoted

end Translator.Certificate

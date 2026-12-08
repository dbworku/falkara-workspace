/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Assumption
public import Certificate.Bundle
public import Certificate.Implementation.Curried
public import Certificate.Implementation.Declaration

import Certificate.Implementation.Shape
import Certificate.Lowering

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

A dual operation on a type checks {lit}`args.length === n - 1` and returns a data-last callback
when called with one fewer argument, and otherwise unpacks {lit}`args[0]`, ..., {lit}`args[n - 1]`
into the lowered body, in the other block. The theorems prove both calls from the model of
JavaScript alone, with no assumption of the host for {lit}`Function.dual`.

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

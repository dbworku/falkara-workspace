/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Assumption.Representation
public import Certificate.Lowering.Fragment
public import Semantics.Term
public import Translator.Target.Effect.Shape
public import Translator.Target.Effect.Term

import Certificate.Lowering.Scope

import all Translator.Target.Effect.Body
import all Translator.Target.Effect.Shape
import all Translator.Target.Effect.Term

/-!
# Parameter

The module defines the meanings of a function of parameters that takes one of them apart, after the
others, and proves how the parameters that the translator writes bind the arguments of a call: in
order, ignoring the arguments after them, or unpacked from the rest array {lit}`args` by constants
of a block.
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
    have pValid := valid parameter (List.mem_cons_self ..)
    have rValid : ∀ p ∈ rest, TypeScript.isForbiddenBinder p = false :=
      fun p m ↦ valid p (List.mem_cons_of_mem _ m)
    simp only [List.map_cons, Effect.lowerBinders, Pattern.names, List.any_cons, List.any_nil,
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

/-- The term of a body is covered in the place of the body of a function where the function of its
parameters is. -/
theorem covered_term {body : Body} (covered : body.lambda.covered true) :
    body.term.covered true := by
  unfold Body.lambda at covered; split at covered <;> simp_all [Term.covered]

/-- The statements of a block that gives what a body gives return what the body gives. -/
theorem evaluatesStatements_of_evaluatesBody {environment : Environment} {value : Value} :
    ∀ {body : TypeScript.Body}, EvaluatesBody host environment body value →
      EvaluatesStatements host environment (Effect.statementsOf body) value
  | .expression _, .expression evaluated => .return evaluated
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
theorem ne_this_of_named {names : List String} {parameters : List TypeScript.Parameter}
    (named : Named names parameters)
    (valid : ∀ name ∈ names, TypeScript.isForbiddenBinder name = false) :
    ∀ type rest, parameters ≠ .mk (.identifier "this") type :: rest := by
  intro type rest same; subst same
  cases named with
  | cons head _ =>
    obtain ⟨_, same⟩ := head; cases same
    exact absurd (valid _ List.mem_cons_self) (by decide)

/-- The parameters of a function of a form other than the plain one are not the one value of the
type of one value alone. -/
theorem isUnitParameters_eq_false_of_formOf_ne_plain {parameters : List NamedType}
    {result : TypeTerm} (h : Effect.formOf parameters result ≠ .plain) :
    Effect.isUnitParameters parameters = false := by
  rcases parameters with _ | ⟨⟨_, t⟩, _ | _⟩
  · rfl
  · cases t with | unit => exact absurd rfl h | _ => rfl
  · simp [Effect.isUnitParameters]

/-- The signature of a function takes a parameter of TypeScript for every parameter, except for a
function of the one value of the type of one value alone, which takes none. -/
theorem signatureOf_parameters_length {context : Effect.Context}
    {typeParameters : List String} {monad : Option FunctionMonad} {signature : TypeTerm}
    (notUnit : Effect.isUnitParameters signature.parametersAndResult.1 = false) :
    (Effect.signatureOf context typeParameters monad signature).parameters.length =
      signature.parametersAndResult.1.length := by
  simp [Effect.signatureOf, notUnit]

end Translator.Certificate

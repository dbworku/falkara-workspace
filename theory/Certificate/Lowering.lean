/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Certificate.Assumption
public import Translator.Target.Effect.Term

import all Translator.Target.Effect.Declaration
import all Translator.Target.Effect.Term

/-!
# Lowering

The module proves that the lowering of a term of the core into an expression of TypeScript keeps
its meaning: wherever a term of the covered fragment means a value of Lean at a semantic type and
the lowering gives it an expression, the expression evaluates, in an environment that represents
the variables of the term, to a value that represents the meaning of the term, given the model of
JavaScript, the assumption of the rule of every primitive that the term applies, and the
representation of the declarations of the theory that the term names. The module defines the
covered fragment, the primitives, the declarations of the theory with the number of their
arguments, and the names that a term binds, and what the representation of a declaration of the
theory states.

## Implementation Notes

The fragment covers a variable, a natural number, a character, a string, a list, an element of a
pair, a field of a structure, of a pair that names its fields, and of a record, a pair, one that
names its fields by two distinct names among them, an application of a function and of a
morphism, a function by a pattern without names of fields, the morphism that a function gives, a
binding, a structure and a bundled structure of distinct fields, a declaration of the theory, and
a primitive, the natural number of a rational literal as the argument of the literal alone, and the
one value of the type of one value, which the lowering writes as the name {lit}`undefined`, as it
refuses a function or a binding that binds the name, so the value is the name in every environment
that does not bind it at the outset. It covers as well a positional function of several parameters
by patterns without names of fields and the call of a function with all of its arguments at once,
alongside the call without arguments of a declaration that takes type parameters alone, which the
module writes as a function without parameters and whose representation states the call. It leaves
out a pattern that names its fields, as the lowering writes it as a pattern of an object, which the
model takes apart only on a literal object. The meaning leaves out every other term, the integer of
a rational literal outside the literal among them, which means nothing there.

A declaration of the theory is a value of the program around the term, by its name in the module
or by the name that the file imports, so its representation is a hypothesis: the expression that
the lowering gives it evaluates to a value that represents its value, called with as many
arguments as the term gives it at once, and a structure is a value of the host whose fields are
its properties, which the constructor that the lowering calls builds from the object of its
fields, the constructor of its module or, for a bundled structure in a module, the primitive
constructor of its root. A bundled structure is built at the record of its fields by the
constructor that the lowering calls, which gives a value that holds every property of the object
of its fields, so its representation is a hypothesis as well, which a constructor that returns the
object of the fields meets. A hypothesis holds in the environment of the term. The name of a
declaration in the module is a name that a parameter of the same name would capture, so the
theorem takes a term free of capture, which binds no name that the expression of a declaration may
read in its module, a decision on the term, and the hypotheses then hold in every environment that
a binding of the term extends the environment to.
-/

@[expose] public section

namespace Translator.Core

/-- Tells whether a pattern takes no pair apart by the names of its fields. -/
def Pattern.covered : Pattern → Bool
  | .name _ | .unit => true
  | .pair none first second => first.covered && second.covered
  | .pair (some _) _ _ => false

mutual

/-- Tells whether a term lies in the fragment that the certificate covers. -/
def Term.covered : Term → Bool
  | .bound _ | .number _ | .character _ | .text _ | .unit => true
  | .array elements => Term.coveredAll elements
  | .element term _ | .field term _ | .morphism term => term.covered
  | .pair none first second | .applyMorphism first second
  | .bind _ first second => first.covered && second.covered
  | .pair (some (firstName, secondName)) first second =>
    firstName != secondName && first.covered && second.covered
  | .lambda binders body _ => binders.all (·.pattern.covered) && body.covered
  | .construct _ _ fields => decide (fields.map (·.1)).Nodup && Term.coveredFields fields
  | .global _ arguments => Term.coveredAll arguments
  | .call (.global _ []) [] => true
  | .call function (first :: rest) => function.covered && Term.coveredAll (first :: rest)
  | .primitive .rationalLiteral [.natural _] => true
  | .primitive .rationalLiteral _ => false
  | .primitive _ arguments => Term.coveredAll arguments
  | _ => false

/-- Tells whether every term of a list lies in the fragment that the certificate covers. -/
def Term.coveredAll : List Term → Bool
  | [] => true
  | term :: rest => term.covered && Term.coveredAll rest

/-- Tells whether the value of every field lies in the fragment that the certificate covers. -/
def Term.coveredFields : List (String × Term) → Bool
  | [] => true
  | (_, term) :: rest => term.covered && Term.coveredFields rest

end

mutual

/-- Gives every primitive that a term applies, in order. -/
def Term.primitives : Term → List Primitive
  | .array terms | .global _ terms => Term.primitivesAll terms
  | .element term _ | .field term _ | .morphism term | .functorMap _ term | .lambda _ term _ =>
    term.primitives
  | .pair _ first second | .applyMorphism first second
  | .bind _ first second => first.primitives ++ second.primitives
  | .call function arguments => function.primitives ++ Term.primitivesAll arguments
  | .construct _ _ fields => Term.primitivesFields fields
  | .primitive applied arguments => applied :: Term.primitivesAll arguments
  | .bound _ | .sample _ | .natural _ | .number _ | .character _ | .text _ | .unit => []

/-- Gives every primitive that the terms of a list apply, in order. -/
def Term.primitivesAll : List Term → List Primitive
  | [] => []
  | term :: rest => term.primitives ++ Term.primitivesAll rest

/-- Gives every primitive that the values of the fields apply, in order. -/
def Term.primitivesFields : List (String × Term) → List Primitive
  | [] => []
  | (_, term) :: rest => term.primitives ++ Term.primitivesFields rest

end

mutual

/-- Gives every declaration of the theory that a term names, with the number of the arguments
that the term calls it with at once, or none where the term names it without a call, in order. -/
def Term.globals : Term → List (Reference × Option ℕ)
  | .array terms | .primitive _ terms => Term.globalsAll terms
  | .element term _ | .field term _ | .morphism term | .functorMap _ term | .lambda _ term _ =>
    term.globals
  | .pair _ first second | .applyMorphism first second
  | .bind _ first second => first.globals ++ second.globals
  | .call (.global reference []) [] => [(reference, some 0)]
  | .call function arguments => function.globals ++ Term.globalsAll arguments
  | .construct _ _ fields => Term.globalsFields fields
  | .global reference arguments =>
    (reference, if arguments.isEmpty then none else some arguments.length) ::
      Term.globalsAll arguments
  | .bound _ | .sample _ | .natural _ | .number _ | .character _ | .text _ | .unit => []

/-- Gives every declaration of the theory that the terms of a list name, with the number of their
arguments, in order. -/
def Term.globalsAll : List Term → List (Reference × Option ℕ)
  | [] => []
  | term :: rest => term.globals ++ Term.globalsAll rest

/-- Gives every declaration of the theory that the values of the fields name, with the number of
their arguments, in order. -/
def Term.globalsFields : List (String × Term) → List (Reference × Option ℕ)
  | [] => []
  | (_, term) :: rest => term.globals ++ Term.globalsFields rest

end

mutual

/-- Gives every name that a function or a binding of a term binds, in order. -/
def Term.boundNames : Term → List String
  | .array terms | .global _ terms | .primitive _ terms => Term.boundNamesAll terms
  | .element term _ | .field term _ | .morphism term | .functorMap _ term => term.boundNames
  | .pair _ first second | .applyMorphism first second =>
    first.boundNames ++ second.boundNames
  | .call function arguments => function.boundNames ++ Term.boundNamesAll arguments
  | .lambda binders body _ =>
    (binders.flatMap fun binder ↦ Effect.boundOf binder.pattern) ++ body.boundNames
  | .bind name value body => name :: (value.boundNames ++ body.boundNames)
  | .construct _ _ fields => Term.boundNamesFields fields
  | .bound _ | .sample _ | .natural _ | .number _ | .character _ | .text _ | .unit => []

/-- Gives every name that the terms of a list bind, in order. -/
def Term.boundNamesAll : List Term → List String
  | [] => []
  | term :: rest => term.boundNames ++ Term.boundNamesAll rest

/-- Gives every name that the values of the fields bind, in order. -/
def Term.boundNamesFields : List (String × Term) → List String
  | [] => []
  | (_, term) :: rest => term.boundNames ++ Term.boundNamesFields rest

end

/-- Gives every name that the expression of a declaration of the theory may read in the module of
the declaration, at every monad that a function is written at. -/
def Reference.valueNames (reference : Reference) : List String :=
  [Effect.valueNameOf reference,
    Effect.valueNameOf (Effect.functionReferenceOf (some (.computation "" "")) reference)]

/-- Gives every name that the constructor of a structure of the theory, or the primitive constructor
of a bundled structure, may read in the module of the structure. -/
def Reference.constructorNames (reference : Reference) : List String :=
  [Effect.constructorNameOf reference, Effect.primitiveNameOf reference]

/-- Gives every name that the expression of a declaration of the theory that a term names, or the
constructor of a structure or of a bundled structure of an interpretation, may read in the module
that the term is written in, where it is written in one, as a declaration of another module is a
name that the file imports. -/
def Term.readNames (interpretation : Interpretation) (module : Option Lean.Name) (term : Term) :
    List String :=
  let inModule := fun reference : Reference ↦ module.any fun written ↦
    @decide (reference.module = written) (nameDecEq _ _)
  ((term.globals.map (·.1)).filter inModule).flatMap Reference.valueNames ++
    ((interpretation.structures.map (·.1) ++ interpretation.bundles).filter inModule).flatMap
      Reference.constructorNames

/-- Tells whether no name that a term binds is a name that the expression of a declaration of the
theory that the term names, or the constructor of a structure or of a bundled structure of an
interpretation, may read in the module that the term is written in, so that no binding of the term
captures one. -/
def Term.captureFree (interpretation : Interpretation) (module : Option Lean.Name) (term : Term) :
    Bool :=
  term.boundNames.all fun name ↦ !(term.readNames interpretation module).contains name

end Translator.Core

namespace Translator.Certificate

open Core hiding Value
open JavaScript

/-- The decision whether two references are one that the meaning of a term takes. -/
local instance (priority := high) decidableEqReference : DecidableEq Reference := Reference.decEq

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- Tells whether the expression that the lowering gives a declaration of the theory evaluates in
an environment to a value that represents the value of the declaration, by itself where the term
names it without a call, and called with all its arguments at once otherwise, with none where it
takes type parameters alone and is written as a function without parameters. -/
def Global (lowering : Effect.TermContext) (environment : Environment) :
    Reference × Option ℕ → Prop
  | (reference, arity) => ∀ type value expression,
    interpretation.globals.lookup reference = some ⟨type, value⟩ →
    Effect.lowerBody lowering (.global reference []) = .ok (.expression expression) →
    ∃ function, Evaluates host environment expression function ∧
      match arity with
      | none => Represents host representation type function value
      | some 0 => RepresentsCall host representation function .nil type value
      | some arity => match type, value with
        | .function domains codomain, value =>
          domains.length = arity ∧
            RepresentsCall host representation function domains codomain value
        | _, _ => False

/-- Tells whether a structure of the theory is represented in an environment: a value that
represents it holds every field as a property, and the constructor that the lowering calls on the
object of its fields builds from it a value that represents the structure of the values of the
fields. -/
def Structure (lowering : Effect.TermContext) (environment : Environment) (reference : Reference)
    (interpreted : StructureInterpretation interpretation.types reference) : Prop :=
  (∀ value x name type project, representation.structures reference value x →
    interpreted.fields.lookup? interpretation.types name = some ⟨type, project⟩ →
    ∃ field, host.Property value name field ∧
      Represents host representation type field (project (interpreted.project x))) ∧
  ∀ constructor, Effect.lowerBody lowering (.construct reference none []) =
      .ok (.expression (.call constructor [.object []])) →
    ∃ function, Evaluates host environment constructor function ∧
      ∀ values x, RepresentsFields host representation values interpreted.fields x → ∀ this,
        ∃ result, Calls host function this [.object values.reverse] result ∧
          representation.structures reference result (interpreted.make x)

/-- Tells whether a bundled structure of the theory is represented in an environment: the
constructor that the lowering calls on the object of the fields of the structure, the primitive
constructor of its root, gives, at every value of {lit}`this`, a value that holds every property of
the object. -/
def Bundle (lowering : Effect.TermContext) (environment : Environment) (reference : Reference) :
    Prop :=
  ∀ constructor, Effect.lowerBody lowering (.construct reference none []) =
      .ok (.expression (.call constructor [.object []])) →
    ∃ function, Evaluates host environment constructor function ∧
      ∀ values this, ∃ result, Calls host function this [.object values] result ∧
        ∀ name value, host.Property (.object values) name value → host.Property result name value

/-- Tells whether an expression evaluates in an environment to a value that represents the meaning
of a term in a context at its values, at every semantic type at which the term has one. -/
def Keeps (environment : Environment) (context : Context)
    (values : context.Denotation interpretation.types) (term : Term)
    (expression : TypeScript.Expression) : Prop :=
  ∀ type meaning, Term.denote interpretation context term type = some meaning →
    Computes host representation environment expression type (meaning values)

/-- The ambient assumptions held of an environment and its extensions by names in {lit}`names`. -/
structure EnvAssumptions (lowering : Effect.TermContext) (primitives : List Primitive)
    (globals : List (Reference × Option ℕ)) (names : List String)
    (environment : Environment) : Prop where
  /-- Every primitive in {lit}`primitives` satisfies its assumption. -/
  assumed : ∀ primitive ∈ primitives, Assumption host representation primitive
  /-- Every global in {lit}`globals` is represented in every extension by names in {lit}`names`. -/
  named : ∀ global ∈ globals, ∀ scope : Environment, (∀ entry ∈ scope, entry.1 ∈ names) →
    Global host representation lowering (scope ++ environment) global
  /-- Every structure of the interpretation is represented in every extension. -/
  structured : ∀ reference interpreted, interpretation.structure? reference = some interpreted →
    ∀ scope : Environment, (∀ entry ∈ scope, entry.1 ∈ names) →
      Structure host representation lowering (scope ++ environment) reference interpreted
  /-- Every bundle of the interpretation is represented in every extension. -/
  bundled : ∀ reference ∈ interpretation.bundles, ∀ scope : Environment,
    (∀ entry ∈ scope, entry.1 ∈ names) →
      Bundle host lowering (scope ++ environment) reference
  /-- The environment binds no name {lit}`undefined`. -/
  unbound : environment.lookup "undefined" = none

/-- Tells whether an expression keeps the meaning of a term under ambient environment
assumptions. -/
def Sound (lowering : Effect.TermContext) (term : Term) (expression : TypeScript.Expression) :
    Prop :=
  ∀ primitives globals names environment,
    term.primitives ⊆ primitives → term.globals ⊆ globals → term.boundNames ⊆ names →
    EnvAssumptions host representation lowering primitives globals names environment →
    ∀ context values, RepresentsContext host representation environment context values →
      Keeps host representation environment context values term expression

/-- A monadic bind of {name}`Except` returns {name}`Except.ok` only when its first step does. -/
private theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

/-- The call of an expression evaluates to a value of a property where the call of the value of
the expression gives one at every value of {lit}`this`. -/
theorem evaluates_call {environment : Environment} {property : Value → Prop} :
    ∀ {callee : TypeScript.Expression} {arguments : List TypeScript.Expression}
      {function : Value} {values : List Value},
    Evaluates host environment callee function → EvaluatesAll host environment arguments values →
    (∀ this, ∃ result, Calls host function this values result ∧ property result) →
    ∃ result, Evaluates host environment (.call callee arguments) result ∧ property result := by
  intro callee arguments function values evaluated evalArgs calls
  match callee with
  | .member _ _ =>
    cases evaluated with
    | member whole held =>
      obtain ⟨result, called, holds⟩ := calls _
      exact ⟨result, .method whole held evalArgs called, holds⟩
  | .parenthesized _ =>
    cases evaluated with
    | parenthesized evaluated =>
      obtain ⟨result, evaluates, holds⟩ := evaluates_call evaluated evalArgs calls
      exact ⟨result, .callParenthesized evaluates, holds⟩
  | .identifier _ | .symbol _ | .literal _ | .element _ _ | .call _ _ | .instantiation _ _
  | .arrow _ _ _ _ _ | .object _ | .array _ | .not _ | .asConst _ | .binary _ _ _
  | .conditional _ _ _ =>
    obtain ⟨result, called, holds⟩ := calls .undefined
    exact ⟨result, .call (by simp) (by simp) evaluated evalArgs called, holds⟩

/-- The expression that the body of an arrow function takes returns, as the statements of a block,
the value it evaluates to. -/
theorem evaluatesStatements_of_evaluates {environment : Environment} {value : Value} :
    ∀ {body : TypeScript.Body}, Evaluates host environment (Effect.expressionOf body) value →
      EvaluatesStatements host environment (Effect.statementsOf body) value
  | .expression _, evaluated => .return evaluated
  | .block _, evaluated => by
    cases evaluated with
    | call _ notParenthesized => exact absurd rfl (notParenthesized _)
    | callParenthesized evaluated =>
      cases evaluated with
      | call _ _ evaluated arguments called =>
        cases evaluated; cases arguments
        cases called with
        | closure bound evaluated =>
          cases bound; cases evaluated with | block evaluated => exact evaluated
        | host notClosure _ => exact absurd rfl (notClosure _ _ _)

/-- The body of an arrow function gives the value that the expression it takes evaluates to. -/
theorem evaluatesBody_of_evaluates {environment : Environment} {value : Value}
    {body : TypeScript.Body}
    (evaluated : Evaluates host environment (Effect.expressionOf body) value) :
    EvaluatesBody host environment body value := by
  cases body with
  | expression => exact .expression evaluated
  | block => exact .block (evaluatesStatements_of_evaluates host evaluated)

/-- The body that an arrow function takes to give what a body gives gives the value that the
expression of the body evaluates to. -/
theorem evaluatesBody_arrowBodyOf {environment : Environment} {value : Value}
    {body : TypeScript.Body}
    (evaluated : Evaluates host environment (Effect.expressionOf body) value) :
    EvaluatesBody host environment (Effect.arrowBodyOf body) value := by
  cases body with
  | block => exact evaluatesBody_of_evaluates host evaluated
  | expression expression =>
    cases expression <;>
      first | exact .expression (.parenthesized evaluated) | exact .expression evaluated

/-- Every environment represents the context without variables. -/
theorem representsContext_nil {environment : Environment} :
    RepresentsContext host representation environment [] () :=
  fun _ _ _ looked ↦ by cases looked

/-- An environment that binds a name to a value that represents a value represents the context
that binds the name to the value after a context that the environment represents. -/
theorem representsContext_cons {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types} {name : String} {type : SemanticType}
    {value : Value} {x : type.Denotation interpretation.types}
    (represented : RepresentsContext host representation environment context values)
    (represents : Represents host representation type value x) :
    RepresentsContext host representation ((name, value) :: environment) ((name, type) :: context)
      (x, values) := by
  intro found foundType get looked
  by_cases same : name = found
  · subst same
    simp only [Context.lookup?, ite_true, Option.some.injEq] at looked
    cases looked; exact ⟨value, by simp, represents⟩
  · simp only [Context.lookup?, same, ite_false, Option.map_eq_some_iff] at looked
    obtain ⟨⟨innerType, inner⟩, innerLooked, equal⟩ := looked
    cases equal
    obtain ⟨bound, boundLooked, boundRepresents⟩ := represented found innerType inner innerLooked
    exact ⟨bound, by simp [List.lookup, boundLooked, beq_eq_false_iff_ne.mpr (Ne.symm same)],
      boundRepresents⟩

/-- An environment that extends another by names other than a name binds the name as the other
does. -/
theorem lookup_append_of_absent {name : String} {environment : Environment} :
    ∀ {scope : Environment}, (∀ entry ∈ scope, entry.1 ≠ name) →
      (scope ++ environment).lookup name = environment.lookup name
  | [], _ => rfl
  | (key, value) :: _, absent => by
    have differ : key ≠ name := absent (key, value) List.mem_cons_self
    simp only [List.cons_append, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm differ)]
    exact lookup_append_of_absent fun entry member ↦ absent entry (List.mem_cons_of_mem _ member)

/-- Extending an environment by bindings whose names lie in {lit}`names` and exclude
{lit}`undefined` preserves its ambient assumptions. -/
theorem EnvAssumptions.extend {lowering primitives globals names environment}
    (env : EnvAssumptions host representation lowering primitives globals names environment)
    {extra : Environment} (inNames : ∀ entry ∈ extra, entry.1 ∈ names)
    (free : ∀ entry ∈ extra, entry.1 ≠ "undefined") :
    EnvAssumptions host representation lowering primitives globals names (extra ++ environment) :=
  let join := fun (scope : Environment) (inside : ∀ e ∈ scope, e.1 ∈ names) entry member ↦
    (List.mem_append.mp member).elim (inside entry) (inNames entry)
  ⟨env.assumed,
    fun g m s h ↦ by simpa [List.append_assoc] using env.named g m _ (join s h),
    fun r i f s h ↦ by simpa [List.append_assoc] using env.structured r i f _ (join s h),
    fun r m s h ↦ by simpa [List.append_assoc] using env.bundled r m _ (join s h),
    (lookup_append_of_absent free).trans env.unbound⟩

/-- A pattern without names of fields binds a value that represents a value to names whose
environment, after one that represents a context, represents the context that the pattern
extends it to, at the values that the pattern binds. -/
theorem bind?_of_extend? :
    ∀ {pattern : Pattern} {binding : TypeScript.Binding} {type : SemanticType} {context : Context}
      {extended : Context}
      {bindValues : type.Denotation interpretation.types × context.Denotation interpretation.types →
        extended.Denotation interpretation.types}
      {environment : Environment} {value : Value} {x : type.Denotation interpretation.types}
      {values : context.Denotation interpretation.types},
    pattern.covered → Effect.bindingOf pattern = .ok binding →
    pattern.extend? interpretation.types type context = some ⟨extended, bindValues⟩ →
    Represents host representation type value x →
    RepresentsContext host representation environment context values →
    ∃ bound, bind? binding value = some bound ∧
      (∀ entry ∈ bound, entry.1 ∈ Effect.boundOf pattern) ∧
      RepresentsContext host representation (bound ++ environment) extended (bindValues (x, values))
  | .name name, _, _, _, _, _, _, _, _, _, _, bound, extended, represents, represented => by
    simp only [Effect.bindingOf, pure, Except.pure, Except.ok.injEq] at bound
    subst bound
    simp only [Pattern.extend?, Option.some.injEq] at extended
    cases extended
    exact ⟨[(name, _)], rfl, by simp [Effect.boundOf],
      representsContext_cons host representation represented represents⟩
  | .unit, _, _, _, _, _, _, _, _, _, _, bound, _, _, _ => by cases bound
  | .pair none first second, _, type, _, _, _, _, _, _, _, covered, bound, extended, represents,
    represented => by
    simp only [Pattern.covered, Bool.and_eq_true] at covered
    simp only [Effect.bindingOf] at bound
    obtain ⟨firstBinding, firstBound, bound⟩ := except_bind_eq_ok bound
    obtain ⟨secondBinding, secondBound, bound⟩ := except_bind_eq_ok bound
    simp only [pure, Except.pure, Except.ok.injEq] at bound; subst bound
    cases type with
    | product typeFields firstType secondType =>
      cases typeFields with
      | some _ => simp [Pattern.extend?] at extended
      | none =>
      obtain ⟨⟨inner, bindFirst⟩, firstExtended, extended⟩ := Option.bind_eq_some_iff.mp extended
      obtain ⟨⟨outer, bindSecond⟩, secondExtended, extended⟩ :=
        Option.bind_eq_some_iff.mp extended
      cases extended
      obtain ⟨firstValue, secondValue, rfl, firstRepresents, secondRepresents⟩ := represents
      obtain ⟨firstNames, firstBinds, firstNamed, firstRepresented⟩ :=
        bind?_of_extend? covered.1 firstBound firstExtended firstRepresents represented
      obtain ⟨secondNames, secondBinds, secondNamed, secondRepresented⟩ :=
        bind?_of_extend? covered.2 secondBound secondExtended secondRepresents firstRepresented
      refine ⟨secondNames ++ firstNames, ?_, ?_,
        by simpa [List.append_assoc] using secondRepresented⟩
      · simp [bind?, bindElements?, firstBinds, secondBinds]
      · intro entry member
        simp only [Effect.boundOf, List.mem_append] at member ⊢
        exact member.elim (fun named ↦ .inr (secondNamed entry named))
          (fun named ↦ .inl (firstNamed entry named))
    | _ => nomatch extended
  | .pair (some _) _ _, _, _, _, _, _, _, _, _, _, covered, _, _, _, _ => by
    simp [Pattern.covered] at covered

/-- The expressions of the terms of a list that keep their meanings, given ambient environment
assumptions, keep them in an environment that represents a context. -/
theorem forall₂_keeps_of_forall₂_sound
    {lowering primitives globals names environment context values}
    (env : EnvAssumptions host representation lowering primitives globals names environment)
    (represented : RepresentsContext host representation environment context values) :
    ∀ {terms : List Term} {expressions : List TypeScript.Expression},
    List.Forall₂ (Sound host representation lowering) terms expressions →
    Term.primitivesAll terms ⊆ primitives → Term.globalsAll terms ⊆ globals →
    Term.boundNamesAll terms ⊆ names →
    List.Forall₂ (Keeps host representation environment context values) terms expressions
  | [], [], .nil, _, _, _ => .nil
  | _ :: _, _ :: _, .cons sound sounds, primitivesSub, globalsSub, namesSub => by
    simp only [Term.primitivesAll, Term.globalsAll, Term.boundNamesAll, List.append_subset]
      at primitivesSub globalsSub namesSub
    exact .cons (sound _ _ _ _ primitivesSub.1 globalsSub.1 namesSub.1 env _ _ represented)
      (forall₂_keeps_of_forall₂_sound env represented sounds primitivesSub.2 globalsSub.2
        namesSub.2)

/-- The values of the fields of a structure whose expressions keep their meanings keep them in an
environment that represents a context. -/
theorem forall₂_keeps_of_forall₂_sound_fields
    {lowering primitives globals names environment context values}
    (env : EnvAssumptions host representation lowering primitives globals names environment)
    (represented : RepresentsContext host representation environment context values) :
    ∀ {fields : List (String × Term)} {properties : List TypeScript.Property},
    List.Forall₂ (fun field property ↦ ∃ expression, property = .mk none field.1 expression ∧
      Sound host representation lowering field.2 expression) fields properties →
    Term.primitivesFields fields ⊆ primitives → Term.globalsFields fields ⊆ globals →
    Term.boundNamesFields fields ⊆ names →
    List.Forall₂ (fun field property ↦ ∃ expression, property = .mk none field.1 expression ∧
      Keeps host representation environment context values field.2 expression) fields properties
  | [], [], .nil, _, _, _ => .nil
  | _ :: _, _ :: _, .cons ⟨expression, equal, sound⟩ sounds, primitivesSub, globalsSub,
    namesSub => by
    simp only [Term.primitivesFields, Term.globalsFields, Term.boundNamesFields,
      List.append_subset] at primitivesSub globalsSub namesSub
    exact .cons ⟨expression, equal,
        sound _ _ _ _ primitivesSub.1 globalsSub.1 namesSub.1 env _ _ represented⟩
      (forall₂_keeps_of_forall₂_sound_fields env represented sounds primitivesSub.2 globalsSub.2
        namesSub.2)

/-- The expressions that keep the meanings of the elements of a list evaluate to the elements of
an array that represents the list of their meanings. -/
theorem evaluatesAll_of_denoteElements {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types} {item : SemanticType} :
    ∀ {terms : List Term} {expressions : List TypeScript.Expression} {meaning},
    List.Forall₂ (Keeps host representation environment context values) terms expressions →
    Term.denoteElements interpretation context terms item = some meaning →
    ∃ elements, EvaluatesAll host environment expressions elements ∧
      List.Forall₂ (Represents host representation item) elements (meaning values)
  | [], [], _, .nil, denoted => by cases denoted; exact ⟨[], .nil, .nil⟩
  | _ :: _, _ :: _, _, .cons keeps keepsRest, denoted => by
    obtain ⟨first, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨rest, restDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    obtain ⟨value, evaluated, represents⟩ := keeps item first firstDenoted
    obtain ⟨elements, evaluatedAll, representsAll⟩ :=
      evaluatesAll_of_denoteElements keepsRest restDenoted
    exact ⟨value :: elements, .cons evaluated evaluatedAll, .cons represents representsAll⟩

/-- The expressions that keep the meanings of the arguments of a function evaluate to values
with which a function that represents the function, called after arguments it has, gives a value
that represents the value of the function at the meanings of the arguments. -/
theorem calls_of_denoteArguments {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types} {function : Value} {trailing : Bool} :
    ∀ {terms : List Term} {expressions : List TypeScript.Expression}
      {domains : SemanticTypes} {codomain type : SemanticType}
      {functionMeaning : context.Denotation interpretation.types →
        domains.Denotation interpretation.types (codomain.Denotation interpretation.types)}
      {meaning} {accumulated : List Value},
    List.Forall₂ (Keeps host representation environment context values) terms expressions →
    Term.denoteArguments interpretation context terms domains codomain type functionMeaning =
      some meaning →
    RepresentsFunction host representation domains trailing function accumulated codomain
      (Represents host representation codomain) (functionMeaning values) →
    ∃ arguments, EvaluatesAll host environment expressions arguments ∧ ∀ this,
      ∃ result, Calls host function this (accumulated ++ arguments) result ∧
        Represents host representation type result (meaning values)
  | [], [], .nil, codomain, type, functionMeaning, meaning, accumulated, .nil, denoted, call => by
    change (if same : codomain = type then some (same ▸ functionMeaning) else none) =
      some meaning at denoted
    split at denoted
    · rename_i same; subst same; cases denoted
      exact ⟨[], .nil, fun this ↦ by simpa using call this [] (.inr rfl)⟩
    · cases denoted
  | _ :: _, _ :: _, .cons domain restDomains, codomain, type, functionMeaning, meaning, accumulated,
    .cons keeps keepsRest, denoted, call => by
    obtain ⟨argumentMeaning, argumentDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨argument, evaluated, represents⟩ := keeps domain argumentMeaning argumentDenoted
    obtain ⟨arguments, evaluatedAll, calls⟩ :=
      calls_of_denoteArguments keepsRest denoted (call argument _ represents)
    exact ⟨argument :: arguments, .cons evaluated evaluatedAll,
      by simpa [List.append_assoc] using calls⟩
  | [], [], .cons _ _, _, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .nil, _, _, _, _, _, _, denoted, _ => by cases denoted

/-- The expressions that keep the meanings of the values of the fields of a structure evaluate to
the properties of an object that represent the values of the fields. -/
theorem evaluatesProperties_of_denoteFields {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types} :
    ∀ {fields : List (String × Term)} {properties : List TypeScript.Property} {declared : Context}
      {meaning},
    List.Forall₂ (fun field property ↦ ∃ expression, property = .mk none field.1 expression ∧
      Keeps host representation environment context values field.2 expression) fields
      properties →
    Term.denoteFields interpretation context fields declared = some meaning →
    ∃ evaluated, EvaluatesProperties host environment properties evaluated ∧
      RepresentsFields host representation evaluated declared (meaning values)
  | [], [], [], _, .nil, denoted => by cases denoted; exact ⟨[], .nil, trivial⟩
  | [], [], _ :: _, _, .nil, denoted => by cases denoted
  | (name, term) :: _, _ :: _, (field, type) :: declared, _,
    .cons ⟨expression, rfl, keeps⟩ keepsRest, denoted => by
    change (if name = field then (do
        let firstMeaning ← Term.denote interpretation context term type
        let restMeaning ← Term.denoteFields interpretation context _ declared
        return fun values ↦ (firstMeaning values, restMeaning values)) else none) =
      some _ at denoted
    split at denoted
    · rename_i same; subst same
      obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨restMeaning, restDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      cases denoted
      obtain ⟨value, evaluated, represents⟩ := keeps type firstMeaning firstDenoted
      obtain ⟨rest, evaluatedRest, representsRest⟩ :=
        evaluatesProperties_of_denoteFields keepsRest restDenoted
      exact ⟨(name, value) :: rest, .cons evaluated evaluatedRest, rfl, represents, representsRest⟩
    · cases denoted
  | _ :: _, _ :: _, [], _, _, denoted => by cases denoted

/-- A literal object whose properties take distinct names holds every property of the list of its
properties. -/
theorem lookup_of_mem {name : String} {value : Value} :
    ∀ {properties : List (String × Value)}, (properties.map (·.1)).Nodup →
      (name, value) ∈ properties → properties.lookup name = some value
  | (first, firstValue) :: rest, distinct, member => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at distinct
    rcases List.mem_cons.mp member with same | inRest
    · cases same; simp [List.lookup]
    · have differ : name ≠ first := fun same ↦ distinct.1 ⟨(name, value), inRest, same⟩
      simp only [List.lookup, beq_eq_false_iff_ne.mpr differ]
      exact lookup_of_mem distinct.2 inRest

/-- A value that represents a product that names its fields or a record holds, as the property of
the name of a field, a value that represents the field. -/
theorem property_of_field? :
    ∀ {whole : SemanticType} {name : String} {found : SemanticType}
      {project : whole.Denotation interpretation.types → found.Denotation interpretation.types}
      {value : Value} {x : whole.Denotation interpretation.types},
    whole.field? interpretation.types name = some ⟨found, project⟩ →
    Represents host representation whole value x →
    ∃ field, host.Property value name field ∧
      Represents host representation found field (project x) := by
  intro whole name found project value x looked represents
  cases whole with
  | product fields _ _ =>
    cases fields with
    | none => cases looked
    | some names =>
      obtain ⟨firstName, secondName⟩ := names
      obtain ⟨_, _, firstHeld, secondHeld, firstRepresents, secondRepresents⟩ := represents
      simp only [SemanticType.field?] at looked
      split at looked
      · rename_i same; subst same; cases looked; exact ⟨_, firstHeld, firstRepresents⟩
      · split at looked
        · rename_i same; subst same; cases looked; exact ⟨_, secondHeld, secondRepresents⟩
        · cases looked
  | recordCons _ _ _ =>
    obtain ⟨⟨_, held, fieldRepresents⟩, restRepresents⟩ := represents
    simp only [SemanticType.field?] at looked
    split at looked
    · rename_i same; subst same; cases looked; exact ⟨_, held, fieldRepresents⟩
    · obtain ⟨⟨_, _⟩, innerLooked, equal⟩ := Option.map_eq_some_iff.mp looked
      cases equal; exact property_of_field? innerLooked restRepresents
  | _ => cases looked

/-- The expressions that keep the meanings of the values of the fields of a bundled structure
evaluate to properties of the names of the fields of its record, in order, such that every value
that holds them as its properties represents the record of their meanings. -/
theorem evaluatesProperties_of_denoteRecord {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types} :
    ∀ {fields : List (String × Term)} {properties : List TypeScript.Property}
      {record : SemanticType} {meaning},
    List.Forall₂ (fun field property ↦ ∃ expression, property = .mk none field.1 expression ∧
      Keeps host representation environment context values field.2 expression) fields
      properties →
    Term.denoteRecord interpretation context fields record = some meaning →
    ∃ evaluated, EvaluatesProperties host environment properties evaluated ∧
      evaluated.map (·.1) = fields.map (·.1) ∧
      ∀ object, (∀ entry ∈ evaluated, host.Property object entry.1 entry.2) →
        Represents host representation record object (meaning values) := by
  intro fields properties record meaning keeps denoted
  cases keeps with
  | nil =>
    cases record <;> cases denoted; exact ⟨[], .nil, rfl, fun _ _ ↦ trivial⟩
  | @cons pair _ _ _ head keepsRest =>
    cases record with
    | recordCons field type restRecord =>
      obtain ⟨expression, rfl, keep⟩ := head
      obtain ⟨name, term⟩ := pair
      change (if name = field then (do
          let firstMeaning ← Term.denote interpretation context term type
          let restMeaning ← Term.denoteRecord interpretation context _ restRecord
          return fun values ↦ (firstMeaning values, restMeaning values)) else none) =
        some _ at denoted
      split at denoted
      · rename_i same; subst same
        obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        obtain ⟨restMeaning, restDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        cases denoted
        obtain ⟨value, evaluated, represents⟩ := keep type firstMeaning firstDenoted
        obtain ⟨rest, evaluatedRest, named, representsRest⟩ :=
          evaluatesProperties_of_denoteRecord keepsRest restDenoted
        refine ⟨(name, value) :: rest, .cons evaluated evaluatedRest, by simp [named], ?_⟩
        intro object holds
        exact ⟨⟨value, holds _ List.mem_cons_self, represents⟩,
          representsRest object fun entry member ↦ holds entry (List.mem_cons_of_mem _ member)⟩
      · cases denoted
    | _ => cases denoted

/-- A context of lowering without readers is itself with its readers filtered. -/
theorem filter_readers {lowering : Effect.TermContext} (readers : lowering.readers = [])
    (keep : String × TypeScript.Expression → Bool) :
    { lowering with readers := lowering.readers.filter keep } = lowering := by
  cases lowering; cases readers; rfl

/-- The lowering of a declaration of the theory applied to arguments calls the expression of the
declaration with the expressions of the arguments, where it has arguments. -/
theorem lowerBody_global {lowering : Effect.TermContext} {reference : Reference}
    {terms : List Term} {body : TypeScript.Body}
    (lowered : Effect.lowerBody lowering (.global reference terms) = .ok body) :
    ∃ expression expressions,
      Effect.lowerBody lowering (.global reference []) = .ok (.expression expression) ∧
      Effect.lowerTerms lowering terms = .ok expressions ∧
      body = .expression
        (if expressions.isEmpty then expression else .call expression expressions) := by
  simp only [Effect.lowerBody] at lowered
  obtain ⟨expressions, loweredTerms, lowered⟩ := except_bind_eq_ok lowered
  simp only [Effect.lowerBody, Effect.lowerTerms, bind, Except.bind, pure, Except.pure,
    List.isEmpty_nil, ite_true] at lowered ⊢
  cases lowered
  exact ⟨_, expressions, rfl, loweredTerms, rfl⟩

/-- The lowering of a structure gives the call of a constructor on the object of the expressions of
its fields, the constructor that the lowering of the structure without fields calls. -/
theorem lowerBody_construct {lowering : Effect.TermContext} {reference : Reference}
    {carrier : Option TypeTerm} {fields : List (String × Term)} {body : TypeScript.Body}
    (lowered : Effect.lowerBody lowering (.construct reference carrier fields) = .ok body) :
    ∃ properties constructor, Effect.lowerFields lowering fields = .ok properties ∧
      Effect.lowerBody lowering (.construct reference none []) =
        .ok (.expression (.call constructor [.object []])) ∧
      body = .expression (.call constructor [.object properties]) := by
  simp only [Effect.lowerBody] at lowered
  obtain ⟨properties, loweredFields, lowered⟩ := except_bind_eq_ok lowered
  simp only [Effect.lowerBody, Effect.lowerFields, bind, Except.bind, pure, Except.pure]
    at lowered ⊢
  cases lowered
  exact ⟨properties, _, loweredFields, rfl, rfl⟩

/-- Applying an operation that computes its result to expressions that keep the meanings of its
arguments computes the denoted application. -/
theorem computes_of_denoteApplied {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types} {primitive : Primitive}
    {expression : TypeScript.Expression} :
    ∀ {terms : List Term} {expressions accumulated : List TypeScript.Expression}
      {domains : SemanticTypes} {codomain : SemanticType}
      {f : context.Denotation interpretation.types →
        domains.Denotation interpretation.types (codomain.Denotation interpretation.types)}
      {meaning},
    List.Forall₂ (Keeps host representation environment context values) terms expressions →
    Term.denoteApplied interpretation context terms domains codomain f = some meaning →
    ComputesOp host representation primitive environment domains codomain (f values) accumulated →
    Writes primitive (accumulated ++ expressions) expression →
    Computes host representation environment expression codomain (meaning values)
  | [], [], _, .nil, _, _, _, .nil, denoted, op, writes => by
    cases denoted; exact op expression (by simpa using writes)
  | _ :: _, _ :: _, _, .cons domain _, _, _, _, .cons keep restKeeps, denoted, op, writes => by
    obtain ⟨argMeaning, argDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    exact computes_of_denoteApplied restKeeps denoted
      (op _ _ (keep domain argMeaning argDenoted)) (by simpa [List.append_assoc] using writes)
  | [], [], _, .cons _ _, _, _, _, _, denoted, _, _
  | _ :: _, _ :: _, _, .nil, _, _, _, _, denoted, _, _ => by cases denoted

/-- The expression that the rule of a primitive other than the rational literal writes from
expressions that keep the meanings of the arguments keeps the meaning of the application, given
the assumption of the primitive. -/
theorem keeps_primitive {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types} {primitive : Primitive} {terms : List Term}
    {expressions : List TypeScript.Expression} {expression : TypeScript.Expression}
    (literal : primitive ≠ .rationalLiteral)
    (keeps : List.Forall₂ (Keeps host representation environment context values) terms
      expressions)
    (writes : Writes primitive expressions expression)
    (assumed : Assumption host representation primitive) :
    Keeps host representation environment context values (.primitive primitive terms)
      expression := by
  intro type meaning denoted
  change (if primitive = .rationalLiteral then _ else _) = some meaning at denoted
  simp only [literal, ↓reduceIte] at denoted
  simp only [Assumption, literal, ↓reduceIte] at assumed
  split at assumed
  · obtain ⟨inferred, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨⟨domains, operation⟩, signed, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    exact computes_of_denoteApplied host representation keeps denoted
      (assumed inferred type domains operation signed environment) writes
  · exact False.elim assumed

/-- The lowering of the binders of a function succeeds only where no binder binds {lit}`undefined`
and every pattern lowers to the binding of its parameter. -/
theorem lowerBinders_eq {typeContext : Effect.Context} :
    ∀ {binders : List Binder} {parameters : List TypeScript.Parameter},
    Effect.lowerBinders typeContext binders = .ok parameters →
    List.Forall₂ (fun binder parameter ↦ "undefined" ∉ Effect.boundOf binder.pattern ∧
      ∃ binding type, Effect.bindingOf binder.pattern = .ok binding ∧
        parameter = .mk binding type) binders parameters
  | [], _, lowered => by
    simp only [Effect.lowerBinders, pure, Except.pure, Except.ok.injEq] at lowered
    subst lowered; exact .nil
  | binder :: rest, _, lowered => by
    simp only [Effect.lowerBinders] at lowered
    split at lowered
    · cases lowered
    rename_i free
    obtain ⟨binding, bound, lowered⟩ := except_bind_eq_ok lowered
    obtain ⟨parameters, loweredRest, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    exact .cons ⟨by simpa using free, binding, _, bound, rfl⟩ (lowerBinders_eq loweredRest)

/-- The lowering of a function without readers lowers its binders (or takes no parameter for a
single binder of the one value of the type of one value) and gives an arrow function whose body
gives what the expression of the lowered body evaluates to. -/
theorem lowerBody_lambda {lowering : Effect.TermContext} (readers : lowering.readers = [])
    {binders : List Binder} {term : Term} {resultType : Option TypeTerm} {result : TypeScript.Body}
    (lowered : Effect.lowerBody lowering (.lambda binders term resultType) = .ok result) :
    ∃ parameters inner arrowBody returnType,
      ((∃ annotation, binders = [⟨.unit, annotation⟩] ∧ parameters = []) ∨
        List.Forall₂ (fun binder parameter ↦ "undefined" ∉ Effect.boundOf binder.pattern ∧
          ∃ binding type, Effect.bindingOf binder.pattern = .ok binding ∧
            parameter = .mk binding type) binders parameters) ∧
      Effect.lowerBody lowering term = .ok inner ∧
      result = .expression (.arrow [] parameters .inline returnType arrowBody) ∧
      (∀ environment value, Evaluates host environment (Effect.expressionOf inner) value →
        EvaluatesBody host environment arrowBody value) := by
  simp only [Effect.lowerBody, filter_readers readers] at lowered
  split at lowered
  · rename_i annotation
    simp only [pure, Except.pure, bind, Except.bind] at lowered
    obtain ⟨inner, loweredTerm, lowered⟩ := except_bind_eq_ok lowered
    simp only [Except.ok.injEq] at lowered; subst lowered
    exact ⟨[], inner, _, _, .inl ⟨annotation, rfl, rfl⟩, loweredTerm, rfl,
      fun _ _ ↦ evaluatesBody_arrowBodyOf host⟩
  · obtain ⟨parameters, loweredBinders, lowered⟩ := except_bind_eq_ok lowered
    obtain ⟨inner, loweredTerm, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    exact ⟨parameters, inner, _, _, .inr (lowerBinders_eq loweredBinders), loweredTerm, rfl,
      fun _ _ ↦ evaluatesBody_arrowBodyOf host⟩

/-- A closure whose parameters lower from binders of a function represents the denotation of those
binders over a sound body, after any prefix of parameters already bound. -/
theorem representsFunction_of_binders {lowering : Effect.TermContext}
    {primitives : List Primitive} {globals : List (Reference × Option ℕ)} {names : List String}
    {captured : Environment} {allParameters : List TypeScript.Parameter}
    {arrowBody : TypeScript.Body} {term : Term} {inner : TypeScript.Body}
    (sound : Sound host representation lowering term (Effect.expressionOf inner))
    (evaluatesBody : ∀ environment value,
      Evaluates host environment (Effect.expressionOf inner) value →
        EvaluatesBody host environment arrowBody value)
    (primitivesSub : term.primitives ⊆ primitives) (globalsSub : term.globals ⊆ globals)
    (bodyNamesSub : term.boundNames ⊆ names)
    (env : EnvAssumptions host representation lowering primitives globals names captured) :
    ∀ {binders : List Binder} {remainingParameters : List TypeScript.Parameter}
      {prefixArgs : List Value} {prefixBound : Environment}
      {context : Context} {values : context.Denotation interpretation.types}
      {domains : SemanticTypes} {codomain : SemanticType}
      {meaning : context.Denotation interpretation.types →
        domains.Denotation interpretation.types (codomain.Denotation interpretation.types)},
      (∀ trailing, bindParameters? allParameters (prefixArgs ++ trailing) =
        (bindParameters? remainingParameters trailing).map (· ++ prefixBound)) →
      (∀ entry ∈ prefixBound, entry.1 ∈ names) →
      (∀ entry ∈ prefixBound, entry.1 ≠ "undefined") →
      RepresentsContext host representation (prefixBound ++ captured) context values →
      binders.all (·.pattern.covered) →
      (binders.flatMap fun binder ↦ Effect.boundOf binder.pattern) ⊆ names →
      List.Forall₂ (fun binder parameter ↦ "undefined" ∉ Effect.boundOf binder.pattern ∧
        ∃ binding type, Effect.bindingOf binder.pattern = .ok binding ∧
          parameter = .mk binding type) binders remainingParameters →
      denoteBinders interpretation.types
        (fun extended codomain ↦ Term.denote interpretation extended term codomain) context
        binders domains codomain = some meaning →
      RepresentsFunction host representation domains true (.closure captured allParameters
        arrowBody) prefixArgs codomain (Represents host representation codomain) (meaning values)
  | [], [], prefixArgs, prefixBound, context, values, .nil, codomain, meaning, bindsPrefix,
    prefixNamed, prefixFree, represented, _, _, .nil, denoted => by
    intro this extra _
    obtain ⟨result, evaluated, represents⟩ := sound _ _ _ _ primitivesSub globalsSub bodyNamesSub
      (env.extend host representation prefixNamed prefixFree) context values represented _ _ denoted
    refine ⟨result, .closure ?_ (evaluatesBody _ _ evaluated), represents⟩
    rw [bindsPrefix extra]; simp [bindParameters?]
  | binder :: rest, _ :: restParameters, prefixArgs, prefixBound, context, values,
    .cons domain restDomains, codomain, meaning, bindsPrefix, prefixNamed, prefixFree, represented,
    covered, bindersNamesSub, .cons ⟨free, binding, _, bound, paramEq⟩ restLowered, denoted => by
    subst paramEq
    simp only [List.all_cons, Bool.and_eq_true] at covered
    simp only [List.flatMap_cons, List.append_subset] at bindersNamesSub
    change (if binder.type.all (·.semantic? {} == some domain) then (do
        let ⟨extended, bindValues⟩ ← binder.pattern.extend? interpretation.types domain context
        let restValue ← denoteBinders interpretation.types
          (fun extended codomain ↦ Term.denote interpretation extended term codomain) extended
          rest restDomains codomain
        return fun values argument ↦ restValue (bindValues (argument, values))) else none) =
      some meaning at denoted
    split at denoted
    · obtain ⟨⟨extended, bindValues⟩, extendedFound, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨restMeaning, restDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      cases denoted
      intro argument x argumentRepresents
      obtain ⟨boundEnvironment, binds, boundNamed, extendedRepresented⟩ :=
        bind?_of_extend? host representation covered.1 bound extendedFound argumentRepresents
          represented
      refine representsFunction_of_binders sound evaluatesBody primitivesSub globalsSub
        bodyNamesSub env (prefixArgs := prefixArgs ++ [argument])
        (prefixBound := boundEnvironment ++ prefixBound) ?_ ?_ ?_
        (by simpa [List.append_assoc] using extendedRepresented)
        covered.2 bindersNamesSub.2 restLowered restDenoted
      · intro trailing
        rw [List.append_assoc, List.singleton_append, bindsPrefix (argument :: trailing)]
        simp only [bindParameters?, binds, List.headD_cons, List.tail_cons, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def]
        cases bindParameters? restParameters trailing <;> simp [List.append_assoc]
      · intro entry member
        exact (List.mem_append.mp member).elim (fun h ↦ bindersNamesSub.1 (boundNamed entry h))
          (prefixNamed entry)
      · intro entry member same
        exact (List.mem_append.mp member).elim
          (fun h ↦ free (by simpa [same] using boundNamed entry h))
          (fun h ↦ prefixFree entry h same)
    · cases denoted
  | [], [], _, _, _, _, .cons _ _, _, _, _, _, _, _, _, _, _, denoted
  | _ :: _, _ :: _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, denoted => by cases denoted
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, shape, _
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, shape, _ => by cases shape

mutual

/-- The expression of the body that the lowering without readers gives a covered term keeps the
meaning of the term. -/
theorem sound_of_lowerBody {lowering : Effect.TermContext} (readers : lowering.readers = []) :
    ∀ (term : Term) (body : TypeScript.Body), term.covered →
      Effect.lowerBody lowering term = .ok body →
      Sound host representation lowering term (Effect.expressionOf body)
  | .bound name, _, _, lowered => by
    simp only [Effect.lowerBody, readers, List.lookup, Option.getD, pure, Except.pure,
      Except.ok.injEq] at lowered; subst lowered
    intro _ _ _ _ _ _ _ _ _ _ represented type meaning denoted
    obtain ⟨⟨found, get⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    dsimp only at denoted
    split at denoted
    · rename_i same; subst same; cases denoted
      obtain ⟨bound, boundLooked, represents⟩ := represented name found get looked
      exact ⟨bound, .identifier boundLooked, represents⟩
    · split at denoted
      · split at denoted
        · rename_i same; subst same; cases denoted
          obtain ⟨bound, boundLooked, represents⟩ := represented name _ _ looked
          exact ⟨bound, .identifier boundLooked, fun argument x argumentRepresents this extra _ ↦
            represents this argument x extra argumentRepresents⟩
        · cases denoted
      · cases denoted
  | .number _, _, _, lowered | .character _, _, _, lowered | .text _, _, _, lowered => by
    simp only [Effect.lowerBody, pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    intro _ _ _ _ _ _ _ _ _ _ _ type meaning denoted
    cases type <;> cases denoted; exact ⟨_, .literal, rfl⟩
  | .unit, _, _, lowered => by
    simp only [Effect.lowerBody, pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    intro _ _ _ _ _ _ _ env _ _ _ type meaning denoted
    cases type <;> cases denoted; exact ⟨_, .undefined env.unbound, rfl⟩
  | .array elements, _, covered, lowered => by
    simp only [Term.covered] at covered
    simp only [Effect.lowerBody] at lowered
    obtain ⟨expressions, loweredElements, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    have sounds := forall₂_sound_of_lowerTerms readers elements expressions covered loweredElements
    intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented type meaning denoted
    cases type <;> try cases denoted
    obtain ⟨evaluated, evaluatedAll, represents⟩ := evaluatesAll_of_denoteElements host
      representation (forall₂_keeps_of_forall₂_sound host representation env represented sounds
        primitivesSub globalsSub namesSub) denoted
    exact ⟨_, .array evaluatedAll, evaluated, rfl, represents⟩
  | .element tuple index, _, covered, lowered => by
    simp only [Term.covered] at covered
    simp only [Effect.lowerBody] at lowered
    obtain ⟨tupleBody, loweredTuple, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    have sound := sound_of_lowerBody readers tuple tupleBody covered loweredTuple
    intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented type meaning denoted
    rcases index with _ | _ | index
    · obtain ⟨_, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      split at denoted
      · obtain ⟨_, tupleDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
        obtain ⟨_, evaluated, first, _, rfl, represents, _⟩ :=
          sound _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented _ _ tupleDenoted
        exact ⟨first, .element (position := 0) evaluated .literal, represents⟩
      · cases denoted
    · obtain ⟨_, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      split at denoted
      · obtain ⟨_, tupleDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
        obtain ⟨_, evaluated, _, second, rfl, _, represents⟩ :=
          sound _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented _ _ tupleDenoted
        exact ⟨second, .element (position := 1) evaluated .literal, represents⟩
      · cases denoted
    · cases denoted
  | .field whole name, _, covered, lowered => by
    simp only [Term.covered] at covered
    simp only [Effect.lowerBody] at lowered
    obtain ⟨wholeBody, loweredWhole, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    have sound := sound_of_lowerBody readers whole wholeBody covered loweredWhole
    intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented type meaning denoted
    obtain ⟨wholeType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases wholeType <;> try cases denoted
    case product | recordCons =>
      obtain ⟨⟨_, _⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨_, wholeDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      split at denoted
      · rename_i same; subst same; cases denoted
        obtain ⟨_, evaluated, represents⟩ :=
          sound _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented _ _ wholeDenoted
        obtain ⟨field, held, fieldRepresents⟩ :=
          property_of_field? host representation looked represents
        exact ⟨field, .member evaluated held, fieldRepresents⟩
      · cases denoted
    rename_i reference _
    obtain ⟨interpreted, interpretedFound, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨⟨_, _⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, wholeDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    split at denoted
    · rename_i same; subst same; cases denoted
      obtain ⟨_, evaluated, represents⟩ :=
        sound _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented _ _ wholeDenoted
      obtain ⟨fieldsHeld, _⟩ := env.structured reference interpreted interpretedFound [] (by simp)
      obtain ⟨field, held, fieldRepresents⟩ := fieldsHeld _ _ name _ _ represents looked
      exact ⟨field, .member evaluated held, fieldRepresents⟩
    · cases denoted
  | .pair fields first second, _, covered, lowered => by
    rcases fields with _ | ⟨firstName, secondName⟩
    · simp only [Term.covered, Bool.and_eq_true] at covered
      simp only [Effect.lowerBody] at lowered
      obtain ⟨firstBody, loweredFirst, lowered⟩ := except_bind_eq_ok lowered
      obtain ⟨secondBody, loweredSecond, lowered⟩ := except_bind_eq_ok lowered
      simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
      have firstSound := sound_of_lowerBody readers first firstBody covered.1 loweredFirst
      have secondSound := sound_of_lowerBody readers second secondBody covered.2 loweredSecond
      intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented type meaning denoted
      simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset]
        at primitivesSub globalsSub namesSub
      cases type <;> try cases denoted
      rename_i typeFields _ _
      cases typeFields <;> try cases denoted
      obtain ⟨_, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨_, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
      obtain ⟨fv, fe, fr⟩ :=
        firstSound _ _ _ _ primitivesSub.1 globalsSub.1 namesSub.1 env _ _ represented _ _
          firstDenoted
      obtain ⟨sv, se, sr⟩ :=
        secondSound _ _ _ _ primitivesSub.2 globalsSub.2 namesSub.2 env _ _ represented _ _
          secondDenoted
      exact ⟨_, .asConst (.array (.cons fe (.cons se .nil))), fv, sv, rfl, fr, sr⟩
    · simp only [Term.covered, Bool.and_eq_true, bne_iff_ne, ne_eq] at covered
      simp only [Effect.lowerBody] at lowered
      obtain ⟨firstBody, loweredFirst, lowered⟩ := except_bind_eq_ok lowered
      obtain ⟨secondBody, loweredSecond, lowered⟩ := except_bind_eq_ok lowered
      simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
      have firstSound := sound_of_lowerBody readers first firstBody covered.1.2 loweredFirst
      have secondSound := sound_of_lowerBody readers second secondBody covered.2 loweredSecond
      intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented type meaning denoted
      simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset]
        at primitivesSub globalsSub namesSub
      cases type <;> try cases denoted
      rename_i typeFields firstType secondType
      change (if some (firstName, secondName) = typeFields then (do
          let firstValue ← Term.denote interpretation _ first firstType
          let secondValue ← Term.denote interpretation _ second secondType
          return fun values ↦ (firstValue values, secondValue values)) else none) =
        some meaning at denoted
      split at denoted
      · rename_i same; subst same
        obtain ⟨_, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        obtain ⟨_, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
        obtain ⟨fv, fe, fr⟩ :=
          firstSound _ _ _ _ primitivesSub.1 globalsSub.1 namesSub.1 env _ _ represented _ _
            firstDenoted
        obtain ⟨sv, se, sr⟩ :=
          secondSound _ _ _ _ primitivesSub.2 globalsSub.2 namesSub.2 env _ _ represented _ _
            secondDenoted
        refine ⟨_, .object (.cons fe (.cons se .nil)), fv, sv, ?_, by simp [Host.Property], fr, sr⟩
        simp [Host.Property, List.lookup, beq_eq_false_iff_ne.mpr covered.1.1]
      · cases denoted
  | .applyMorphism arrow argument, _, covered, lowered => by
    simp only [Term.covered, Bool.and_eq_true] at covered
    simp only [Effect.lowerBody] at lowered
    obtain ⟨arrowBody, loweredArrow, lowered⟩ := except_bind_eq_ok lowered
    obtain ⟨argumentBody, loweredArgument, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    have arrowSound := sound_of_lowerBody readers arrow arrowBody covered.1 loweredArrow
    have argumentSound := sound_of_lowerBody readers argument argumentBody covered.2 loweredArgument
    intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented type meaning denoted
    simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset]
      at primitivesSub globalsSub namesSub
    obtain ⟨arrowType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases arrowType <;> try cases denoted
    obtain ⟨_, arrowDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, argumentDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
    obtain ⟨_, arrowEvaluated, arrowRepresents⟩ :=
      arrowSound _ _ _ _ primitivesSub.1 globalsSub.1 namesSub.1 env _ _ represented _ _
        arrowDenoted
    obtain ⟨argumentValue, argumentEvaluated, argumentRepresents⟩ :=
      argumentSound _ _ _ _ primitivesSub.2 globalsSub.2 namesSub.2 env _ _ represented _ _
        argumentDenoted
    exact evaluates_call host arrowEvaluated (.cons argumentEvaluated .nil) fun this ↦
      arrowRepresents this argumentValue _ [] argumentRepresents
  | .morphism function, body, covered, lowered => by
    have sound := sound_of_lowerBody readers function body covered lowered
    intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented type meaning denoted
    cases type <;> try cases denoted
    obtain ⟨_, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
    obtain ⟨value, evaluated, represents⟩ :=
      sound _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented _ _ functionDenoted
    exact ⟨value, evaluated, fun this argument x rest argumentRepresents ↦
      represents argument x argumentRepresents this rest (.inl rfl)⟩
  | .lambda binders term _, _, covered, lowered => by
    simp only [Term.covered, Bool.and_eq_true] at covered
    obtain ⟨parameters, inner, arrowBody, _, shape, loweredTerm, rfl, evaluatesBody⟩ :=
      lowerBody_lambda host readers lowered
    have sound := sound_of_lowerBody readers term inner covered.2 loweredTerm
    intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented type meaning denoted
    simp only [Term.boundNames, List.append_subset] at namesSub
    cases type <;> try cases denoted
    rename_i domains codomain
    refine ⟨_, .arrow, ?_⟩
    rcases shape with ⟨annotation, rfl, rfl⟩ | bindersLowered
    · cases domains with
      | nil => cases denoted
      | cons domain restDomains =>
        cases restDomains with
        | cons head tail =>
          change (if annotation.all (·.semantic? {} == some domain) then (do
              let ⟨extended, bindValues⟩ ← Pattern.unit.extend? interpretation.types domain _
              let restValue ← denoteBinders interpretation.types
                (fun extended codomain ↦ Term.denote interpretation extended term codomain) extended
                [] (.cons head tail) codomain
              return fun values argument ↦ restValue (bindValues (argument, values))) else none) =
            some meaning at denoted
          split at denoted
          · obtain ⟨⟨_, _⟩, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
            obtain ⟨_, restDenoted, _⟩ := Option.bind_eq_some_iff.mp denoted; cases restDenoted
          · cases denoted
        | nil =>
          change (if annotation.all (·.semantic? {} == some domain) then (do
              let ⟨extended, bindValues⟩ ← Pattern.unit.extend? interpretation.types domain _
              let bodyValue ← Term.denote interpretation extended term codomain
              return fun values argument ↦ bodyValue (bindValues (argument, values))) else none) =
            some meaning at denoted
          split at denoted
          · obtain ⟨⟨_, _⟩, extendedFound, denoted⟩ := Option.bind_eq_some_iff.mp denoted
            obtain ⟨_, bodyDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
            cases domain <;> cases extendedFound
            intro argument x _ this extra _
            obtain ⟨result, evaluated, represents⟩ :=
              sound _ _ _ _ primitivesSub globalsSub namesSub.2 env _ _ represented _ _ bodyDenoted
            exact ⟨result, .closure rfl (evaluatesBody _ _ evaluated), represents⟩
          · cases denoted
    · exact representsFunction_of_binders host representation sound evaluatesBody primitivesSub
        globalsSub namesSub.2 env (prefixArgs := []) (prefixBound := []) (fun _ ↦ by simp)
        (by simp) (by simp) represented covered.1 namesSub.1 bindersLowered denoted
  | .bind name value term, _, covered, lowered => by
    simp only [Term.covered, Bool.and_eq_true] at covered
    simp only [Effect.lowerBody, filter_readers readers] at lowered
    split at lowered
    · cases lowered
    rename_i free
    obtain ⟨rest, loweredTerm, lowered⟩ := except_bind_eq_ok lowered
    obtain ⟨valueBody, loweredValue, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    have valueSound := sound_of_lowerBody readers value valueBody covered.1 loweredValue
    have termSound := sound_of_lowerBody readers term rest covered.2 loweredTerm
    intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented type meaning denoted
    simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset,
      List.cons_subset] at primitivesSub globalsSub namesSub
    obtain ⟨_, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, valueDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, termDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
    obtain ⟨bound, valueEvaluated, valueRepresents⟩ :=
      valueSound _ _ _ _ primitivesSub.1 globalsSub.1 namesSub.2.1 env _ _ represented _ _
        valueDenoted
    have extEnv := env.extend host representation (extra := [(name, bound)])
      (fun entry m ↦ by simp only [List.mem_singleton] at m; exact m ▸ namesSub.1)
      (fun entry m ↦ by simp only [List.mem_singleton] at m; exact m ▸ free)
    obtain ⟨result, evaluated, represents⟩ :=
      termSound _ _ _ _ primitivesSub.2 globalsSub.2 namesSub.2.2 extEnv _ _
        (representsContext_cons host representation represented valueRepresents) _ _ termDenoted
    exact ⟨result, .callParenthesized (.call (by simp) (by simp) .arrow .nil (.closure rfl
      (.block (.constant valueEvaluated (evaluatesStatements_of_evaluates host evaluated))))),
      represents⟩
  | .construct reference carrier fields, body, covered, lowered => by
    simp only [Term.covered, Bool.and_eq_true, decide_eq_true_eq] at covered
    obtain ⟨properties, constructor, loweredFields, emptyLowered, shape⟩ :=
      lowerBody_construct lowered
    have sounds := forall₂_sound_of_lowerFields readers fields properties covered.2 loweredFields
    intro _ _ _ environment primitivesSub globalsSub namesSub env context values represented type
      meaning denoted
    have recorded : ∀ name record rest
        (recordMeaning : context.Denotation interpretation.types →
          (SemanticType.recordCons name record rest).Denotation interpretation.types),
        (if interpretation.bundles.any fun bundle ↦ decide (bundle = reference) then
          Term.denoteRecord interpretation context fields (.recordCons name record rest)
          else none) = some recordMeaning →
        Computes host representation environment (Effect.expressionOf body)
          (.recordCons name record rest) (recordMeaning values) := by
      intro name record rest _ recordDenoted
      split at recordDenoted
      · rename_i isBundle
        obtain ⟨bundle, member, same⟩ := List.any_eq_true.mp isBundle
        obtain rfl : bundle = reference := of_decide_eq_true same
        obtain ⟨evaluated, evaluatedProperties, evaluatedNames, representsOf⟩ :=
          evaluatesProperties_of_denoteRecord host representation
            (forall₂_keeps_of_forall₂_sound_fields host representation env represented sounds
              primitivesSub globalsSub namesSub) recordDenoted
        obtain ⟨_, functionEvaluated, calls⟩ :=
          env.bundled bundle member [] (by simp) constructor emptyLowered
        cases shape
        refine evaluates_call host functionEvaluated (.cons (.object evaluatedProperties) .nil)
          fun this ↦ ?_
        obtain ⟨result, called, holds⟩ := calls evaluated.reverse this
        refine ⟨result, called, representsOf result fun entry member ↦ holds _ _ ?_⟩
        exact lookup_of_mem (by simpa [List.map_reverse, evaluatedNames] using covered.1)
          (List.mem_reverse.mpr member)
      · cases recordDenoted
    cases carrier with
    | some _ =>
      cases type <;> try cases denoted
      exact recorded _ _ _ _ denoted
    | none =>
      cases type <;> try cases denoted
      case recordCons => exact recorded _ _ _ _ denoted
      rename_i expected
      change (if reference = expected then (do
          let interpreted ← interpretation.structure? expected
          let fieldValues ← Term.denoteFields interpretation _ fields interpreted.fields
          return fun values ↦ interpreted.make (fieldValues values)) else none) =
        some meaning at denoted
      split at denoted
      · rename_i same; subst same
        obtain ⟨interpreted, found, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        obtain ⟨_, fieldsDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
        obtain ⟨evaluated, evaluatedProperties, fieldsRepresent⟩ :=
          evaluatesProperties_of_denoteFields host representation
            (forall₂_keeps_of_forall₂_sound_fields host representation env represented sounds
              primitivesSub globalsSub namesSub) fieldsDenoted
        obtain ⟨_, called⟩ := env.structured reference interpreted found [] (by simp)
        cases shape
        obtain ⟨_, functionEvaluated, calls⟩ := called constructor emptyLowered
        exact evaluates_call host functionEvaluated (.cons (.object evaluatedProperties) .nil)
          (calls evaluated _ fieldsRepresent)
      · cases denoted
  | .global reference terms, _, covered, lowered => by
    simp only [Term.covered] at covered
    obtain ⟨expression, expressions, emptyLowered, loweredTerms, rfl⟩ := lowerBody_global lowered
    have sounds := forall₂_sound_of_lowerTerms readers terms expressions covered loweredTerms
    intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented type meaning denoted
    simp only [Term.globals, List.cons_subset] at globalsSub
    obtain ⟨⟨globalType, value⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨function, evaluated, representsFunction⟩ :=
      env.named _ globalsSub.1 [] (by simp) globalType value expression looked emptyLowered
    have keeps := forall₂_keeps_of_forall₂_sound host representation env represented sounds
      primitivesSub globalsSub.2 namesSub
    cases keeps with
    | nil =>
      change (if same : globalType = type then some (same ▸ fun _ ↦ value) else none) =
        some meaning at denoted
      split at denoted
      · rename_i same; subst same; cases denoted; exact ⟨function, evaluated, representsFunction⟩
      · cases denoted
    | cons first rest =>
      cases globalType <;> try cases denoted
      obtain ⟨_, representsCall⟩ := representsFunction
      obtain ⟨_, evaluatedAll, calls⟩ := calls_of_denoteArguments host representation
        (.cons first rest) denoted representsCall
      exact evaluates_call host evaluated evaluatedAll (by simpa using calls)
  | .call function arguments, _, covered, lowered => by
    cases arguments with
    | nil =>
      obtain ⟨reference, rfl⟩ : ∃ reference, function = .global reference [] := by
        cases function with
        | global reference callArguments =>
          cases callArguments with
          | nil => exact ⟨reference, rfl⟩
          | cons => simp [Term.covered] at covered
        | _ => simp [Term.covered] at covered
      simp only [Effect.lowerBody] at lowered
      obtain ⟨fnBody, emptyLowered, lowered⟩ := except_bind_eq_ok lowered
      obtain ⟨expressions, loweredEmpty, lowered⟩ := except_bind_eq_ok lowered
      simp only [Effect.lowerTerms, pure, Except.pure, Except.ok.injEq] at loweredEmpty lowered
      subst loweredEmpty; subst lowered
      obtain ⟨expression, emptyTerms, emptyEq, loweredEmptyTerms, fnEq⟩ :=
        lowerBody_global emptyLowered
      simp only [Effect.lowerTerms, pure, Except.pure, Except.ok.injEq] at loweredEmptyTerms
      subst loweredEmptyTerms; subst fnEq
      intro _ _ _ _ _ globalsSub _ env _ _ _ type meaning denoted
      simp only [Term.globals, List.cons_subset, List.nil_subset, and_true] at globalsSub
      obtain ⟨functionType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨functionMeaning, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      change (if same : functionType = type then some (same ▸ functionMeaning) else none) =
        some meaning at denoted
      split at denoted
      · rename_i same; subst same; cases denoted
        obtain ⟨⟨globalType, value⟩, looked, functionDenoted⟩ :=
          Option.bind_eq_some_iff.mp functionDenoted
        change (if same : globalType = functionType then some (same ▸ fun _ ↦ value) else none) =
          some functionMeaning at functionDenoted
        split at functionDenoted
        · rename_i same; subst same; cases functionDenoted
          obtain ⟨_, evaluated, calls⟩ :=
            env.named _ globalsSub [] (by simp) globalType value expression looked emptyEq
          exact evaluates_call host evaluated .nil fun this ↦ by
            simpa using calls this [] (.inr rfl)
        · cases functionDenoted
      · cases denoted
    | cons first rest =>
      simp only [Term.covered, Bool.and_eq_true] at covered
      simp only [Effect.lowerBody] at lowered
      obtain ⟨functionBody, loweredFunction, lowered⟩ := except_bind_eq_ok lowered
      obtain ⟨expressions, loweredArguments, lowered⟩ := except_bind_eq_ok lowered
      simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
      have functionSound := sound_of_lowerBody readers function functionBody covered.1
        loweredFunction
      have argumentsSound := forall₂_sound_of_lowerTerms readers (first :: rest) expressions
        covered.2 loweredArguments
      intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented type meaning denoted
      simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset]
        at primitivesSub globalsSub namesSub
      obtain ⟨functionType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨functionMeaning, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨_, functionEvaluated, functionRepresents⟩ :=
        functionSound _ _ _ _ primitivesSub.1 globalsSub.1 namesSub.1 env _ _ represented _ _
          functionDenoted
      have keeps := forall₂_keeps_of_forall₂_sound host representation env represented
        argumentsSound primitivesSub.2 globalsSub.2 namesSub.2
      cases functionType with
      | function domains codomain =>
        obtain ⟨_, evaluatedAll, calls⟩ := calls_of_denoteArguments host representation keeps
          denoted functionRepresents
        exact evaluates_call host functionEvaluated evaluatedAll (by simpa using calls)
      | morphism domain codomain =>
        cases keeps with
        | cons firstKeeps restKeeps =>
          cases restKeeps with
          | nil =>
            obtain ⟨argumentMeaning, argumentDenoted, denoted⟩ :=
              Option.bind_eq_some_iff.mp denoted
            change (if h : codomain = type then
                some fun values ↦ h ▸ CategoryTheory.ConcreteCategory.hom
                  (functionMeaning values) (argumentMeaning values) else none) =
              some meaning at denoted
            split at denoted
            · rename_i same; subst same; cases denoted
              obtain ⟨argumentValue, argumentEvaluated, argumentRepresents⟩ :=
                firstKeeps domain argumentMeaning argumentDenoted
              exact evaluates_call host functionEvaluated (.cons argumentEvaluated .nil)
                fun this ↦ functionRepresents this argumentValue _ [] argumentRepresents
            · cases denoted
          | cons => cases denoted
      | _ => cases denoted
  | .primitive primitive terms, body, covered, lowered => by
    simp only [Effect.lowerBody] at lowered
    obtain ⟨expressions, loweredTerms, lowered⟩ := except_bind_eq_ok lowered
    obtain ⟨expression, writes, rfl⟩ :
        ∃ expression, Writes primitive expressions expression ∧ body = .expression expression := by
      cases ruled : Effect.rule primitive with
      | unavailable _ => simp only [ruled] at lowered; cases lowered
      | implemented template trust =>
        cases instantiated : template.instantiate expressions with
        | error failure => cases failure; simp only [ruled, instantiated] at lowered; cases lowered
        | ok expression =>
          simp only [ruled, instantiated, pure, Except.pure, Except.ok.injEq] at lowered
          exact ⟨expression, ⟨template, trust, ruled, instantiated⟩, lowered.symm⟩
    intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented type meaning denoted
    simp only [Term.primitives, List.cons_subset] at primitivesSub
    by_cases literal : primitive = .rationalLiteral
    · subst literal
      obtain ⟨n, rfl⟩ : ∃ n, terms = [.natural n] := by
        rcases terms with _ | ⟨term, _ | ⟨_, _⟩⟩
        all_goals try cases term
        all_goals simp [Term.covered] at covered ⊢
      simp only [Effect.lowerTerms, Effect.lowerBody, Effect.expressionOf, bind, Except.bind, pure,
        Except.pure, Except.ok.injEq] at loweredTerms
      subst loweredTerms
      cases type <;> cases denoted
      exact env.assumed _ primitivesSub.1 _ n expression writes
    · have coveredAll : Term.coveredAll terms := by
        cases primitive <;> first | exact absurd rfl literal | exact covered
      have sounds := forall₂_sound_of_lowerTerms readers terms expressions coveredAll loweredTerms
      exact keeps_primitive host representation literal (forall₂_keeps_of_forall₂_sound host
        representation env represented sounds primitivesSub.2 globalsSub namesSub) writes
        (env.assumed primitive primitivesSub.1) type meaning denoted
  | .sample _, _, covered, _ | .natural _, _, covered, _ | .functorMap _ _, _, covered, _ => by
    simp [Term.covered] at covered

/-- The expressions that the lowering without readers gives covered terms keep their
meanings. -/
theorem forall₂_sound_of_lowerTerms {lowering : Effect.TermContext}
    (readers : lowering.readers = []) :
    ∀ (terms : List Term) (expressions : List TypeScript.Expression), Term.coveredAll terms →
      Effect.lowerTerms lowering terms = .ok expressions →
      List.Forall₂ (Sound host representation lowering) terms expressions
  | [], _, _, lowered => by
    simp only [Effect.lowerTerms, pure, Except.pure, Except.ok.injEq] at lowered
    subst lowered; exact .nil
  | term :: rest, _, covered, lowered => by
    simp only [Term.coveredAll, Bool.and_eq_true] at covered
    simp only [Effect.lowerTerms] at lowered
    obtain ⟨body, loweredTerm, lowered⟩ := except_bind_eq_ok lowered
    obtain ⟨expressions, loweredRest, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    exact .cons (sound_of_lowerBody readers term body covered.1 loweredTerm)
      (forall₂_sound_of_lowerTerms readers rest expressions covered.2 loweredRest)

/-- The properties that the lowering without readers gives the covered values of the fields of a
structure keep their meanings, each by the name of its field. -/
theorem forall₂_sound_of_lowerFields {lowering : Effect.TermContext}
    (readers : lowering.readers = []) :
    ∀ (fields : List (String × Term)) (properties : List TypeScript.Property),
      Term.coveredFields fields → Effect.lowerFields lowering fields = .ok properties →
      List.Forall₂ (fun field property ↦ ∃ expression, property = .mk none field.1 expression ∧
        Sound host representation lowering field.2 expression) fields properties
  | [], _, _, lowered => by
    simp only [Effect.lowerFields, pure, Except.pure, Except.ok.injEq] at lowered
    subst lowered; exact .nil
  | (_, term) :: rest, _, covered, lowered => by
    simp only [Term.coveredFields, Bool.and_eq_true] at covered
    simp only [Effect.lowerFields] at lowered
    obtain ⟨body, loweredTerm, lowered⟩ := except_bind_eq_ok lowered
    obtain ⟨properties, loweredRest, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    exact .cons ⟨_, rfl, sound_of_lowerBody readers term body covered.1 loweredTerm⟩
      (forall₂_sound_of_lowerFields readers rest properties covered.2 loweredRest)

end

/-- A reference lowered through {name}`Effect.memberOf` is either an imported symbol or, in a
module, an identifier among the names that may be read in its module. -/
private theorem reads_of_memberOf {lowering : Effect.TermContext} {reference : Reference}
    {member : String} {names : List String}
    (memberIn : ∀ module, lowering.module = some module → member ∈ names) :
    (∃ symbol, Effect.memberOf lowering reference member = .symbol symbol) ∨
      ∃ name ∈ names,
        lowering.module.any (fun written ↦ @decide (reference.module = written) (nameDecEq _ _)) ∧
          Effect.memberOf lowering reference member = .identifier name := by
  cases h : lowering.module with
  | none =>
    simp only [Effect.memberOf, h]
    exact .inl ⟨_, rfl⟩
  | some module =>
    simp only [Effect.memberOf, h, Effect.theoryMemberOf, Option.any_some]
    split
    · rename_i inModule
      exact .inr ⟨member, memberIn module h,
        @decide_eq_true _ (nameDecEq _ _) (beq_iff_eq.mp inModule), rfl⟩
    · exact .inl ⟨_, rfl⟩

/-- The expression that the lowering gives a declaration of the theory is a name that the file
imports, or, in the module of the declaration, a name among those that the expression of the
declaration may read there. -/
theorem reads_of_lowerBody_global {lowering : Effect.TermContext} {reference : Reference}
    {expression : TypeScript.Expression}
    (lowered : Effect.lowerBody lowering (.global reference []) = .ok (.expression expression)) :
    (∃ symbol, expression = .symbol symbol) ∨ ∃ name ∈ reference.valueNames,
      lowering.module.any (fun written ↦ @decide (reference.module = written) (nameDecEq _ _)) ∧
        expression = .identifier name := by
  simp only [Effect.lowerBody, Effect.lowerTerms, bind, Except.bind, pure, Except.pure,
    List.isEmpty_nil, ite_true, Except.ok.injEq, TypeScript.Body.expression.injEq] at lowered
  subst lowered
  exact reads_of_memberOf fun _ _ ↦ by
    split
    · cases lowering.monad with
      | none => simp [Reference.valueNames, Effect.functionReferenceOf]
      | some m => cases m <;> simp [Reference.valueNames, Effect.functionReferenceOf]
    · simp [Reference.valueNames]

/-- The constructor that the lowering calls on the object of the fields of a structure is a name
that the file imports, or, in the module of the structure, a name among those that the expression
of the structure may read there. -/
theorem reads_of_lowerBody_construct {lowering : Effect.TermContext} {reference : Reference}
    {constructor : TypeScript.Expression}
    (lowered : Effect.lowerBody lowering (.construct reference none []) =
      .ok (.expression (.call constructor [.object []]))) :
    (∃ symbol, constructor = .symbol symbol) ∨ ∃ name ∈ reference.constructorNames,
      lowering.module.any (fun written ↦ @decide (reference.module = written) (nameDecEq _ _)) ∧
        constructor = .identifier name := by
  simp only [Effect.lowerBody, Effect.lowerFields, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq, TypeScript.Body.expression.injEq, TypeScript.Expression.call.injEq] at lowered
  obtain ⟨rfl, -⟩ := lowered
  exact reads_of_memberOf fun _ h ↦ by simp only [h]; split <;> simp [Reference.constructorNames]

/-- A name that a file imports, or a name that a scope does not bind, evaluates in an environment
extended by the scope to the value it evaluates to in the environment. -/
theorem evaluates_append {scope environment : Environment} {expression : TypeScript.Expression}
    {value : Value}
    (reads : (∃ symbol, expression = .symbol symbol) ∨
      ∃ name, expression = .identifier name ∧ ∀ entry ∈ scope, entry.1 ≠ name)
    (evaluated : Evaluates host environment expression value) :
    Evaluates host (scope ++ environment) expression value := by
  rcases reads with ⟨_, rfl⟩ | ⟨_, rfl, absent⟩
  · cases evaluated; exact .symbol
  · cases evaluated with
    | identifier looked => exact .identifier ((lookup_append_of_absent absent).trans looked)
    | undefined looked => exact .undefined ((lookup_append_of_absent absent).trans looked)

/-- A term free of capture in a module binds no name that the expression of a declaration of the
module among those that it names, or the constructor of a structure or of a bundled structure of the
interpretation, may read in the module. -/
theorem absent_of_captureFree {module : Option Lean.Name} {term : Term}
    (free : term.captureFree interpretation module) {name : String}
    (read : name ∈ term.readNames interpretation module) {scope : Environment}
    (inside : ∀ entry ∈ scope, entry.1 ∈ term.boundNames) : ∀ entry ∈ scope, entry.1 ≠ name := by
  intro entry member same
  simp only [Term.captureFree, List.all_eq_true] at free
  have excluded := free entry.1 (inside entry member)
  rw [same, List.contains_iff_mem.mpr read] at excluded
  exact absurd excluded (by decide)

/-- The lowering keeps the meaning of a term: where the lowering without readers gives a covered
term free of capture a body, and the term means a value at a semantic type in a context whose
variables an environment represents, the expression of the body evaluates in the environment to a
value that represents the meaning, given the model of JavaScript, the assumption of the rule of
every primitive that the term applies, the representation in the environment of every declaration
of the theory that the term names, at the number of arguments it gives it, of every structure of
the theory, and of every bundled structure, and an environment that binds no name
{lit}`undefined`. -/
theorem computes_of_lowerBody {lowering : Effect.TermContext} (readers : lowering.readers = [])
    {term : Term} (covered : term.covered) (free : term.captureFree interpretation lowering.module)
    {body : TypeScript.Body} (lowered : Effect.lowerBody lowering term = .ok body)
    {environment : Environment}
    (assumed : ∀ primitive ∈ term.primitives, Assumption host representation primitive)
    (named : ∀ global ∈ term.globals, Global host representation lowering environment global)
    (structured : ∀ reference interpreted,
      interpretation.structure? reference = some interpreted →
        Structure host representation lowering environment reference interpreted)
    (bundled : ∀ reference ∈ interpretation.bundles, Bundle host lowering environment reference)
    {context : Context} {values : context.Denotation interpretation.types}
    (represented : RepresentsContext host representation environment context values)
    (unbound : environment.lookup "undefined" = none)
    {type : SemanticType} {meaning : context.Denotation interpretation.types →
      type.Denotation interpretation.types}
    (denoted : Term.denote interpretation context term type = some meaning) :
    Computes host representation environment (Effect.expressionOf body) type (meaning values) := by
  have reads : ∀ scope : Environment, (∀ entry ∈ scope, entry.1 ∈ term.boundNames) →
      ∀ expression, ((∃ symbol, expression = .symbol symbol) ∨
        ∃ name ∈ term.readNames interpretation lowering.module, expression = .identifier name) →
      ∀ value, Evaluates host environment expression value →
        Evaluates host (scope ++ environment) expression value := fun scope inside _ shape _ eval ↦
    evaluates_append host (shape.imp id fun ⟨name, read, same⟩ ↦
      ⟨name, same, absent_of_captureFree free read inside⟩) eval
  have constructs : ∀ reference ∈ interpretation.structures.map (·.1) ++ interpretation.bundles,
      ∀ constructor, Effect.lowerBody lowering (.construct reference none []) =
        .ok (.expression (.call constructor [.object []])) →
      (∃ symbol, constructor = .symbol symbol) ∨
        ∃ name ∈ term.readNames interpretation lowering.module, constructor = .identifier name :=
    fun reference declared _ emptyLowered ↦
      (reads_of_lowerBody_construct emptyLowered).imp id fun ⟨name, read, inModule, same⟩ ↦
        ⟨name, List.mem_append_right _
          (List.mem_flatMap.mpr ⟨reference, List.mem_filter.mpr ⟨declared, inModule⟩, read⟩), same⟩
  refine sound_of_lowerBody host representation readers term body covered lowered term.primitives
    term.globals term.boundNames environment (List.Subset.refl _) (List.Subset.refl _)
    (List.Subset.refl _) ⟨assumed, ?_, ?_, ?_, unbound⟩ context values represented type meaning
    denoted
  · intro ⟨reference, arity⟩ member scope inside globalType value expression looked emptyLowered
    obtain ⟨function, evaluated, represents⟩ :=
      named _ member globalType value expression looked emptyLowered
    refine ⟨function, reads scope inside expression ?_ function evaluated, represents⟩
    exact (reads_of_lowerBody_global emptyLowered).imp id fun ⟨name, read, inModule, same⟩ ↦
      ⟨name, List.mem_append_left _ (List.mem_flatMap.mpr ⟨reference,
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, member, rfl⟩, inModule⟩, read⟩), same⟩
  · intro reference interpreted found scope inside
    obtain ⟨fields, constructed⟩ := structured reference interpreted found
    refine ⟨fields, fun constructor emptyLowered ↦ ?_⟩
    obtain ⟨function, evaluated, calls⟩ := constructed constructor emptyLowered
    obtain ⟨entry, member, entryFound⟩ := List.exists_of_findSome?_eq_some found
    split at entryFound
    · rename_i same
      exact ⟨function, reads scope inside constructor (constructs reference
        (List.mem_append_left _ (List.mem_map.mpr ⟨entry, member, same⟩)) constructor emptyLowered)
        function evaluated, calls⟩
    · cases entryFound
  · intro reference member scope inside constructor emptyLowered
    obtain ⟨function, evaluated, calls⟩ := bundled reference member constructor emptyLowered
    exact ⟨function, reads scope inside constructor
      (constructs reference (List.mem_append_right _ member) constructor emptyLowered) function
      evaluated, calls⟩

end Translator.Certificate

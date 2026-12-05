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
  | .pair none first second | .apply first second | .applyMorphism first second
  | .bind _ first second => first.covered && second.covered
  | .pair (some (firstName, secondName)) first second =>
    firstName != secondName && first.covered && second.covered
  | .lambda binder body _ => binder.pattern.covered && body.covered
  | .positional first second rest body _ =>
    (first :: second :: rest).all (·.pattern.covered) && body.covered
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
  | .element term _ | .field term _ | .morphism term | .functorMap _ term | .lambda _ term _
  | .positional _ _ _ term _ =>
    term.primitives
  | .pair _ first second | .apply first second | .applyMorphism first second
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
  | .element term _ | .field term _ | .morphism term | .functorMap _ term | .lambda _ term _
  | .positional _ _ _ term _ =>
    term.globals
  | .pair _ first second | .apply first second | .applyMorphism first second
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
  | .pair _ first second | .apply first second | .applyMorphism first second =>
    first.boundNames ++ second.boundNames
  | .call function arguments => function.boundNames ++ Term.boundNamesAll arguments
  | .lambda binder body _ => Effect.boundOf binder.pattern ++ body.boundNames
  | .positional first second rest body _ =>
    ((first :: second :: rest).flatMap fun binder ↦ Effect.boundOf binder.pattern) ++
      body.boundNames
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
      | some arity => RepresentsCall host representation function [] arity type value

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

/-- Tells whether an expression keeps the meaning of a term: given the assumptions of a list of
primitives that holds every primitive of the term, and the representation of a list of declarations
of the theory that holds every declaration that the term names, in an environment and in every
environment that extends it by names among a list that holds every name that the term binds, the
expression keeps the meaning of the term in every context whose variables the environment
represents. -/
def Sound (lowering : Effect.TermContext) (term : Term) (expression : TypeScript.Expression) :
    Prop :=
  ∀ (primitives : List Primitive) (globals : List (Reference × Option ℕ)) (names : List String)
    (environment : Environment), term.primitives ⊆ primitives → term.globals ⊆ globals →
    term.boundNames ⊆ names →
    (∀ primitive ∈ primitives, Assumption host representation primitive) →
    (∀ global ∈ globals, ∀ scope : Environment, (∀ entry ∈ scope, entry.1 ∈ names) →
      Global host representation lowering (scope ++ environment) global) →
    ((∀ reference interpreted, interpretation.structure? reference = some interpreted →
      ∀ scope : Environment, (∀ entry ∈ scope, entry.1 ∈ names) →
        Structure host representation lowering (scope ++ environment) reference interpreted) ∧
      ∀ reference ∈ interpretation.bundles, ∀ scope : Environment,
        (∀ entry ∈ scope, entry.1 ∈ names) →
          Bundle host lowering (scope ++ environment) reference) →
    ∀ context values, RepresentsContext host representation environment context values →
      environment.lookup "undefined" = none →
        Keeps host representation environment context values term expression

/-- The call of an expression evaluates to a value of a property where the call of the value of
the expression gives one at every value of {lit}`this`. -/
theorem evaluates_call {environment : Environment} {property : Value → Prop} :
    ∀ {callee : TypeScript.Expression} {arguments : List TypeScript.Expression}
      {function : Value} {values : List Value},
    Evaluates host environment callee function → EvaluatesAll host environment arguments values →
    (∀ this, ∃ result, Calls host function this values result ∧ property result) →
    ∃ result, Evaluates host environment (.call callee arguments) result ∧ property result
  | .member object name, _, _, _, evaluated, arguments, calls => by
    cases evaluated with
    | member whole held =>
      obtain ⟨result, called, holds⟩ := calls _
      exact ⟨result, .method whole held arguments called, holds⟩
  | .parenthesized inner, _, _, _, evaluated, arguments, calls => by
    cases evaluated with
    | parenthesized evaluated =>
      obtain ⟨result, evaluates, holds⟩ := evaluates_call evaluated arguments calls
      exact ⟨result, .callParenthesized evaluates, holds⟩
  | .identifier _, _, _, _, evaluated, arguments, calls
  | .symbol _, _, _, _, evaluated, arguments, calls
  | .literal _, _, _, _, evaluated, arguments, calls
  | .element _ _, _, _, _, evaluated, arguments, calls
  | .call _ _, _, _, _, evaluated, arguments, calls
  | .instantiation _ _, _, _, _, evaluated, arguments, calls
  | .arrow _ _ _ _ _, _, _, _, evaluated, arguments, calls
  | .object _, _, _, _, evaluated, arguments, calls | .array _, _, _, _, evaluated, arguments, calls
  | .not _, _, _, _, evaluated, arguments, calls | .asConst _, _, _, _, evaluated, arguments, calls
  | .binary _ _ _, _, _, _, evaluated, arguments, calls
  | .conditional _ _ _, _, _, _, evaluated, arguments, calls => by
    obtain ⟨result, called, holds⟩ := calls .undefined
    exact ⟨result, .call (by simp) (by simp) evaluated arguments called, holds⟩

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
        cases evaluated
        cases arguments
        cases called with
        | closure bound evaluated =>
          cases bound
          cases evaluated with
          | block evaluated => exact evaluated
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
    cases looked
    exact ⟨value, by simp, represents⟩
  · simp only [Context.lookup?, same, ite_false, Option.map_eq_some_iff] at looked
    obtain ⟨⟨innerType, inner⟩, innerLooked, equal⟩ := looked
    cases equal
    obtain ⟨bound, boundLooked, boundRepresents⟩ := represented found innerType inner innerLooked
    refine ⟨bound, ?_, boundRepresents⟩
    simp [List.lookup, boundLooked, beq_eq_false_iff_ne.mpr (Ne.symm same)]

/-- An environment that extends another by names other than a name binds the name as the other
does. -/
theorem lookup_append_of_absent {name : String} {environment : Environment} :
    ∀ {scope : Environment}, (∀ entry ∈ scope, entry.1 ≠ name) →
      (scope ++ environment).lookup name = environment.lookup name
  | [], _ => rfl
  | (key, value) :: rest, absent => by
    have differ : key ≠ name := absent (key, value) List.mem_cons_self
    simp only [List.cons_append, List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm differ)]
    exact lookup_append_of_absent fun entry member ↦ absent entry (List.mem_cons_of_mem _ member)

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
  | .unit, _, _, _, _, _, _, _, _, _, _, bound, _, _, _ => by
    simp only [Effect.bindingOf] at bound
    cases bound
  | .pair none first second, _, type, _, _, _, _, _, _, _, covered, bound, extended, represents,
    represented => by
    simp only [Pattern.covered, Bool.and_eq_true] at covered
    cases firstBound : Effect.bindingOf first with
    | error _ => simp [Effect.bindingOf, firstBound, bind, Except.bind] at bound
    | ok firstBinding =>
    cases secondBound : Effect.bindingOf second with
    | error _ => simp [Effect.bindingOf, firstBound, secondBound, bind, Except.bind] at bound
    | ok secondBinding =>
    simp only [Effect.bindingOf, firstBound, secondBound, bind, Except.bind, pure, Except.pure,
      Except.ok.injEq] at bound
    subst bound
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
      refine ⟨secondNames ++ firstNames, ?_, ?_, ?_⟩
      · simp [bind?, bindElements?, firstBinds, secondBinds]
      · intro entry member
        simp only [List.mem_append] at member
        simp only [Effect.boundOf, List.mem_append]
        exact member.elim (fun named ↦ .inr (secondNamed entry named))
          (fun named ↦ .inl (firstNamed entry named))
      · simpa [List.append_assoc] using secondRepresented
    | _ => nomatch extended
  | .pair (some _) _ _, _, _, _, _, _, _, _, _, _, covered, _, _, _, _ => by
    simp [Pattern.covered] at covered

section Hypotheses

variable {lowering : Effect.TermContext} {primitives : List Primitive}
  {globals : List (Reference × Option ℕ)} {names : List String} {environment : Environment}
  {context : Context} {values : context.Denotation interpretation.types}
  (assumed : ∀ primitive ∈ primitives, Assumption host representation primitive)
  (named : ∀ global ∈ globals, ∀ scope : Environment, (∀ entry ∈ scope, entry.1 ∈ names) →
    Global host representation lowering (scope ++ environment) global)
  (structured : (∀ reference interpreted, interpretation.structure? reference = some interpreted →
    ∀ scope : Environment, (∀ entry ∈ scope, entry.1 ∈ names) →
      Structure host representation lowering (scope ++ environment) reference interpreted) ∧
    ∀ reference ∈ interpretation.bundles, ∀ scope : Environment,
      (∀ entry ∈ scope, entry.1 ∈ names) → Bundle host lowering (scope ++ environment) reference)
  (represented : RepresentsContext host representation environment context values)
  (unbound : environment.lookup "undefined" = none)

include assumed named structured represented unbound

/-- The expressions of the terms of a list that keep their meanings, given the hypotheses of the
lists that hold the primitives, the declarations, and the names of the terms, keep them in an
environment that represents a context. -/
theorem forall₂_keeps_of_forall₂_sound :
    ∀ {terms : List Term} {expressions : List TypeScript.Expression},
    List.Forall₂ (Sound host representation lowering) terms expressions →
    Term.primitivesAll terms ⊆ primitives → Term.globalsAll terms ⊆ globals →
    Term.boundNamesAll terms ⊆ names →
    List.Forall₂ (Keeps host representation environment context values) terms expressions
  | [], [], .nil, _, _, _ => .nil
  | _ :: _, _ :: _, .cons sound sounds, primitivesSub, globalsSub, namesSub => by
    simp only [Term.primitivesAll, Term.globalsAll, Term.boundNamesAll, List.append_subset]
      at primitivesSub globalsSub namesSub
    exact .cons (sound primitives globals names environment primitivesSub.1 globalsSub.1
        namesSub.1 assumed named structured context values represented unbound)
      (forall₂_keeps_of_forall₂_sound sounds primitivesSub.2 globalsSub.2 namesSub.2)

/-- The values of the fields of a structure whose expressions keep their meanings, given the
hypotheses of the lists that hold their primitives, declarations, and names, keep them in an
environment that represents a context. -/
theorem forall₂_keeps_of_forall₂_sound_fields :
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
    exact .cons ⟨expression, equal, sound primitives globals names environment primitivesSub.1
        globalsSub.1 namesSub.1 assumed named structured context values represented unbound⟩
      (forall₂_keeps_of_forall₂_sound_fields sounds primitivesSub.2 globalsSub.2 namesSub.2)

end Hypotheses

/-- The expressions that keep the meanings of the elements of a list evaluate to the elements of
an array that represents the list of their meanings. -/
theorem evaluatesAll_of_denoteElements {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types} {item : SemanticType} :
    ∀ {terms : List Term} {expressions : List TypeScript.Expression} {meaning},
    List.Forall₂ (Keeps host representation environment context values) terms expressions →
    Term.denoteElements interpretation context terms item = some meaning →
    ∃ elements, EvaluatesAll host environment expressions elements ∧
      List.Forall₂ (Represents host representation item) elements (meaning values)
  | [], [], _, .nil, denoted => by
    cases denoted
    exact ⟨[], .nil, .nil⟩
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
    {values : context.Denotation interpretation.types} {function : Value} :
    ∀ {terms : List Term} {expressions : List TypeScript.Expression}
      {functionType type : SemanticType}
      {functionMeaning : context.Denotation interpretation.types →
        functionType.Denotation interpretation.types} {meaning} {accumulated : List Value},
    List.Forall₂ (Keeps host representation environment context values) terms expressions →
    Term.denoteArguments interpretation context terms functionType type functionMeaning =
      some meaning →
    RepresentsCall host representation function accumulated terms.length functionType
      (functionMeaning values) →
    ∃ arguments, EvaluatesAll host environment expressions arguments ∧ ∀ this,
      ∃ result, Calls host function this (accumulated ++ arguments) result ∧
        Represents host representation type result (meaning values)
  | [], [], functionType, type, functionMeaning, meaning, accumulated, .nil, denoted, call => by
    change (if same : functionType = type then some (same ▸ functionMeaning) else none) =
      some meaning at denoted
    split at denoted
    · rename_i same
      subst same
      cases denoted
      exact ⟨[], .nil, by simpa [RepresentsCall] using call⟩
    · cases denoted
  | _ :: _, _ :: _, .function domain codomain, type, functionMeaning, meaning, accumulated,
    .cons keeps keepsRest, denoted, call
  | _ :: _, _ :: _, .positional domain codomain, type, functionMeaning, meaning, accumulated,
    .cons keeps keepsRest, denoted, call => by
    obtain ⟨argumentMeaning, argumentDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨argument, evaluated, represents⟩ := keeps domain argumentMeaning argumentDenoted
    obtain ⟨arguments, evaluatedAll, calls⟩ :=
      calls_of_denoteArguments keepsRest denoted (call argument _ represents)
    exact ⟨argument :: arguments, .cons evaluated evaluatedAll, by simpa using calls⟩
  | _ :: _, _ :: _, .rational, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .string, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .boolean, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .unit, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .character, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .natural, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .named _, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .option _, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .array _, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .product _ _ _, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .sum _ _, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .parameter _, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .stream _, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .sequence _, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .resumption _ _, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .morphism _ _, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .monadic _, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .monadicStream _, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .monadicResumption _ _, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .recordNil, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .recordCons _ _ _, _, _, _, _, _, denoted, _ => by
    rename_i terms _ _ _ _ _ _
    cases terms <;> cases denoted

/-- The expressions that keep the meanings of the arguments of a positional function evaluate to
values with which a value that represents the function, called after arguments it has, gives a
value that represents the value of the function at the meanings of the arguments. -/
theorem calls_of_denotePositionalArguments {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types} {function : Value} :
    ∀ {terms : List Term} {expressions : List TypeScript.Expression}
      {functionType type : SemanticType}
      {functionMeaning : context.Denotation interpretation.types →
        functionType.Denotation interpretation.types} {meaning} {accumulated : List Value},
    List.Forall₂ (Keeps host representation environment context values) terms expressions →
    Term.denotePositionalArguments interpretation context terms functionType type functionMeaning =
      some meaning →
    RepresentsPositional host representation function accumulated functionType
      (functionMeaning values) →
    ∃ arguments, EvaluatesAll host environment expressions arguments ∧ ∀ this,
      ∃ result, Calls host function this (accumulated ++ arguments) result ∧
        Represents host representation type result (meaning values)
  | [], [], _, _, _, _, _, _, denoted, _ => by cases denoted
  | [_], [_], functionType, type, functionMeaning, meaning, accumulated,
    .cons keeps .nil, denoted, call => by
    cases functionType <;> try cases denoted
    rename_i domain codomain
    obtain ⟨argumentMeaning, argumentDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    change (if h : codomain = type then
        some fun values ↦ h ▸ functionMeaning values (argumentMeaning values) else none) =
      some meaning at denoted
    split at denoted
    · rename_i same
      subst same
      cases denoted
      obtain ⟨argument, evaluated, represents⟩ := keeps domain argumentMeaning argumentDenoted
      refine ⟨[argument], .cons evaluated .nil, fun this ↦ ?_⟩
      simpa using call this argument (argumentMeaning values) [] represents
    · cases denoted
  | _ :: _ :: _, _ :: _ :: _, functionType, type, functionMeaning, meaning,
    accumulated, .cons keeps keepsRest, denoted, call => by
    cases functionType <;> try cases denoted
    rename_i domain restType
    obtain ⟨argumentMeaning, argumentDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨argument, evaluated, represents⟩ := keeps domain argumentMeaning argumentDenoted
    obtain ⟨arguments, evaluatedAll, calls⟩ :=
      calls_of_denotePositionalArguments keepsRest denoted (call argument _ represents)
    exact ⟨argument :: arguments, .cons evaluated evaluatedAll,
      by simpa [List.append_assoc] using calls⟩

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
  | [], [], [], _, .nil, denoted => by
    cases denoted
    exact ⟨[], .nil, trivial⟩
  | [], [], _ :: _, _, .nil, denoted => by cases denoted
  | (name, term) :: _, _ :: _, (field, type) :: declared, _,
    .cons ⟨expression, rfl, keeps⟩ keepsRest, denoted => by
    change (if name = field then (do
        let firstMeaning ← Term.denote interpretation context term type
        let restMeaning ← Term.denoteFields interpretation context _ declared
        return fun values ↦ (firstMeaning values, restMeaning values)) else none) =
      some _ at denoted
    split at denoted
    · rename_i same
      subst same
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
    · cases same
      simp [List.lookup]
    · have differ : name ≠ first := fun same ↦
        distinct.1 ⟨(name, value), inRest, same⟩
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
    ∃ field, host.Property value name field ∧ Represents host representation found field (project x)
  | .product (some (firstName, secondName)) _ _, name, _, _, _, _, looked, represents => by
    obtain ⟨firstValue, secondValue, firstHeld, secondHeld, firstRepresents, secondRepresents⟩ :=
      represents
    simp only [SemanticType.field?] at looked
    split at looked
    · rename_i same
      subst same
      cases looked
      exact ⟨_, firstHeld, firstRepresents⟩
    · split at looked
      · rename_i same
        subst same
        cases looked
        exact ⟨_, secondHeld, secondRepresents⟩
      · cases looked
  | .recordCons field _ rest, name, _, _, _, _, looked, represents => by
    obtain ⟨⟨fieldValue, held, fieldRepresents⟩, restRepresents⟩ := represents
    simp only [SemanticType.field?] at looked
    split at looked
    · rename_i same
      subst same
      cases looked
      exact ⟨_, held, fieldRepresents⟩
    · obtain ⟨⟨innerType, inner⟩, innerLooked, equal⟩ := Option.map_eq_some_iff.mp looked
      cases equal
      exact property_of_field? innerLooked restRepresents
  | .product none _ _, _, _, _, _, _, looked, _ | .rational, _, _, _, _, _, looked, _
  | .string, _, _, _, _, _, looked, _ | .boolean, _, _, _, _, _, looked, _
  | .unit, _, _, _, _, _, looked, _ | .character, _, _, _, _, _, looked, _
  | .natural, _, _, _, _, _, looked, _ | .named _, _, _, _, _, _, looked, _
  | .parameter _, _, _, _, _, _, looked, _ | .option _, _, _, _, _, _, looked, _
  | .array _, _, _, _, _, _, looked, _ | .stream _, _, _, _, _, _, looked, _
  | .sequence _, _, _, _, _, _, looked, _ | .resumption _ _, _, _, _, _, _, looked, _
  | .sum _ _, _, _, _, _, _, looked, _ | .function _ _, _, _, _, _, _, looked, _
  | .positional _ _, _, _, _, _, _, looked, _
  | .morphism _ _, _, _, _, _, _, looked, _ | .monadic _, _, _, _, _, _, looked, _
  | .monadicStream _, _, _, _, _, _, looked, _
  | .monadicResumption _ _, _, _, _, _, _, looked, _
  | .recordNil, _, _, _, _, _, looked, _ => by cases looked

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
        Represents host representation record object (meaning values)
  | [], [], record, _, .nil, denoted => by
    cases record <;> cases denoted
    exact ⟨[], .nil, rfl, fun _ _ ↦ trivial⟩
  | (name, term) :: _, _ :: _, .recordCons field type record, _,
    .cons ⟨expression, rfl, keeps⟩ keepsRest, denoted => by
    change (if name = field then (do
        let firstMeaning ← Term.denote interpretation context term type
        let restMeaning ← Term.denoteRecord interpretation context _ record
        return fun values ↦ (firstMeaning values, restMeaning values)) else none) =
      some _ at denoted
    split at denoted
    · rename_i same
      subst same
      obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨restMeaning, restDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      cases denoted
      obtain ⟨value, evaluated, represents⟩ := keeps type firstMeaning firstDenoted
      obtain ⟨rest, evaluatedRest, named, representsRest⟩ :=
        evaluatesProperties_of_denoteRecord keepsRest restDenoted
      refine ⟨(name, value) :: rest, .cons evaluated evaluatedRest, by simp [named], ?_⟩
      intro object holds
      exact ⟨⟨value, holds _ List.mem_cons_self, represents⟩,
        representsRest object fun entry member ↦ holds entry (List.mem_cons_of_mem _ member)⟩
    · cases denoted
  | _ :: _, _ :: _, .rational, _, _, denoted | _ :: _, _ :: _, .string, _, _, denoted
  | _ :: _, _ :: _, .boolean, _, _, denoted | _ :: _, _ :: _, .unit, _, _, denoted
  | _ :: _, _ :: _, .character, _, _, denoted | _ :: _, _ :: _, .natural, _, _, denoted
  | _ :: _, _ :: _, .named _, _, _, denoted | _ :: _, _ :: _, .parameter _, _, _, denoted
  | _ :: _, _ :: _, .option _, _, _, denoted | _ :: _, _ :: _, .array _, _, _, denoted
  | _ :: _, _ :: _, .stream _, _, _, denoted | _ :: _, _ :: _, .sequence _, _, _, denoted
  | _ :: _, _ :: _, .resumption _ _, _, _, denoted
  | _ :: _, _ :: _, .product _ _ _, _, _, denoted | _ :: _, _ :: _, .sum _ _, _, _, denoted
  | _ :: _, _ :: _, .function _ _, _, _, denoted | _ :: _, _ :: _, .positional _ _, _, _, denoted
  | _ :: _, _ :: _, .morphism _ _, _, _, denoted
  | _ :: _, _ :: _, .monadic _, _, _, denoted | _ :: _, _ :: _, .monadicStream _, _, _, denoted
  | _ :: _, _ :: _, .monadicResumption _ _, _, _, denoted
  | _ :: _, _ :: _, .recordNil, _, _, denoted => by cases denoted

/-- A context of lowering without readers is itself with its readers filtered. -/
theorem filter_readers {lowering : Effect.TermContext} (readers : lowering.readers = [])
    (keep : String × TypeScript.Expression → Bool) :
    { lowering with readers := lowering.readers.filter keep } = lowering := by
  cases lowering
  cases readers
  rfl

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
  cases loweredTerms : Effect.lowerTerms lowering terms with
  | error _ => simp [Effect.lowerBody, loweredTerms, bind, Except.bind] at lowered
  | ok expressions =>
    simp only [Effect.lowerBody, loweredTerms, Effect.lowerTerms, bind, Except.bind, pure,
      Except.pure] at lowered ⊢
    cases module : lowering.module <;> simp only [module] at lowered ⊢ <;> cases lowered <;>
      exact ⟨_, _, rfl, rfl, by simp⟩

/-- The lowering of a structure gives the call of a constructor on the object of the expressions of
its fields, the constructor that the lowering of the structure without fields calls. -/
theorem lowerBody_construct {lowering : Effect.TermContext} {reference : Reference}
    {carrier : Option TypeTerm} {fields : List (String × Term)} {body : TypeScript.Body}
    (lowered : Effect.lowerBody lowering (.construct reference carrier fields) = .ok body) :
    ∃ properties constructor, Effect.lowerFields lowering fields = .ok properties ∧
      Effect.lowerBody lowering (.construct reference none []) =
        .ok (.expression (.call constructor [.object []])) ∧
      body = .expression (.call constructor [.object properties]) := by
  cases loweredFields : Effect.lowerFields lowering fields with
  | error _ => simp [Effect.lowerBody, loweredFields, bind, Except.bind] at lowered
  | ok properties =>
    simp only [Effect.lowerBody, loweredFields, Effect.lowerFields, bind, Except.bind, pure,
      Except.pure] at lowered ⊢
    cases module : lowering.module <;> simp only [module] at lowered ⊢ <;> cases lowered <;>
      exact ⟨properties, _, rfl, rfl, rfl⟩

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
  cases primitive
  case rationalLiteral => exact absurd rfl literal
  case rationalNegate =>
    rcases keeps with _ | ⟨first, _ | ⟨_, _⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed environment _ _ _ (first _ _ firstDenoted) writes
  case rationalAdd =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted) writes
  case rationalSubtract =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted) writes
  case rationalMultiply =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted) writes
  case rationalDivide =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    rename_i item
    cases item <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted) writes
  case rationalQuotient | rationalMinimum | rationalMaximum =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted) writes
  case optionSome =>
    rcases keeps with _ | ⟨first, _ | ⟨_, _⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ environment _ _ _ (first _ _ firstDenoted) writes
  case optionNone =>
    rcases keeps with _ | ⟨_, _⟩ <;> try cases denoted
    cases type <;> cases denoted
    exact assumed _ environment _ writes
  case optionMap =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨optionType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases optionType <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ _ environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted)
      writes
  case optionMap₂ =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨third, _ | ⟨_, _⟩⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨secondType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases secondType <;> try cases denoted
    obtain ⟨thirdType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases thirdType <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨thirdMeaning, thirdDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ _ _ environment _ _ _ _ _ _ _ (first _ _ firstDenoted)
      (second _ _ secondDenoted) (third _ _ thirdDenoted) writes
  case optionGetD =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted)
      writes
  case optionAny =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨optionType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases optionType <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted)
      writes
  case sumLeft =>
    rcases keeps with _ | ⟨first, _ | ⟨_, _⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ _ environment _ _ _ (first _ _ firstDenoted) writes
  case sumRight =>
    rcases keeps with _ | ⟨first, _ | ⟨_, _⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ _ environment _ _ _ (first _ _ firstDenoted) writes
  case sumGetRight =>
    rcases keeps with _ | ⟨first, _ | ⟨_, _⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨sumType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases sumType <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ _ environment _ _ _ (first _ _ firstDenoted) writes
  case sumMap =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨sumType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases sumType <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ _ _ environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted)
      writes
  case booleanTrue =>
    rcases keeps with _ | ⟨_, _⟩ <;> try cases denoted
    cases type <;> cases denoted
    exact assumed environment _ writes
  case booleanFalse =>
    rcases keeps with _ | ⟨_, _⟩ <;> try cases denoted
    cases type <;> cases denoted
    exact assumed environment _ writes
  case booleanAnd =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted) writes
  case booleanOr | booleanImplies | booleanExclusiveOr | booleanEquivalent | booleanDifference
    | rationalLessThan | rationalLessEqual | rationalEquals =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted) writes
  case booleanCond =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨third, _ | ⟨_, _⟩⟩⟩⟩ <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨thirdMeaning, thirdDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ environment _ _ _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted)
      (third _ _ thirdDenoted) writes
  case booleanNot =>
    rcases keeps with _ | ⟨first, _ | ⟨_, _⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed environment _ _ _ (first _ _ firstDenoted) writes
  case naturalLessEqual =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted) writes
  case stringCharacters =>
    rcases keeps with _ | ⟨first, _ | ⟨_, _⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    rename_i item
    cases item <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed environment _ _ _ (first _ _ firstDenoted) writes
  case stringOfCharacters =>
    rcases keeps with _ | ⟨first, _ | ⟨_, _⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed environment _ _ _ (first _ _ firstDenoted) writes
  case characterToUpper =>
    rcases keeps with _ | ⟨first, _ | ⟨_, _⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed environment _ _ _ (first _ _ firstDenoted) writes
  case characterEquals =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted) writes
  case characterNotEquals =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted) writes
  case arrayLength =>
    rcases keeps with _ | ⟨first, _ | ⟨_, _⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨listType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases listType <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ environment _ _ _ (first _ _ firstDenoted) writes
  case arrayEvery =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨listType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases listType <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted)
      writes
  case arrayContains =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨listType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases listType <;> try cases denoted
    obtain ⟨equality, equalityFound, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ equality equalityFound environment _ _ _ _ _ (first _ _ firstDenoted)
      (second _ _ secondDenoted) writes
  case arrayHead =>
    rcases keeps with _ | ⟨first, _ | ⟨_, _⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ environment _ _ _ (first _ _ firstDenoted) writes
  case arrayLast =>
    rcases keeps with _ | ⟨first, _ | ⟨_, _⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ environment _ _ _ (first _ _ firstDenoted) writes
  case arrayTakeWhile =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted)
      writes
  case arrayMap =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨listType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases listType <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ _ environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted)
      writes
  case streamMap =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨streamType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases streamType <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ _ environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted)
      writes
  case streamMapAccum =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨third, _ | ⟨_, _⟩⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨stateType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨inputsType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases inputsType <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨thirdMeaning, thirdDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ _ _ environment _ _ _ _ _ _ _ (first _ _ firstDenoted)
      (second _ _ secondDenoted) (third _ _ thirdDenoted) writes
  case streamScan =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨third, _ | ⟨_, _⟩⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨inputsType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases inputsType <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨thirdMeaning, thirdDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ _ environment _ _ _ _ _ _ _ (first _ _ firstDenoted)
      (second _ _ secondDenoted) (third _ _ thirdDenoted) writes
  case streamUnfold | sequenceUnfold | monadicStreamUnfold | monadicStreamUnfoldOption =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨stateType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ _ environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted)
      writes
  case resumptionUnfold | monadicResumptionUnfold =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨stateType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ _ _ environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted)
      writes
  case monadPure =>
    rcases keeps with _ | ⟨first, _ | ⟨_, _⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ environment _ _ _ (first _ _ firstDenoted) writes
  case monadMap | monadicStreamMap =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨argumentType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases argumentType <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ _ environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted)
      writes
  case monadBind =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨_, _⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨computationType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases computationType <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ _ environment _ _ _ _ _ (first _ _ firstDenoted) (second _ _ secondDenoted)
      writes
  case monadMap₂ =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨third, _ | ⟨_, _⟩⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨secondType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases secondType <;> try cases denoted
    obtain ⟨thirdType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases thirdType <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨thirdMeaning, thirdDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ _ _ environment _ _ _ _ _ _ _ (first _ _ firstDenoted)
      (second _ _ secondDenoted) (third _ _ thirdDenoted) writes
  case monadicStreamMapAccum =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨third, _ | ⟨_, _⟩⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨stateType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨inputsType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases inputsType <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨thirdMeaning, thirdDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ _ _ environment _ _ _ _ _ _ _ (first _ _ firstDenoted)
      (second _ _ secondDenoted) (third _ _ thirdDenoted) writes
  case monadicStreamScan =>
    rcases keeps with _ | ⟨first, _ | ⟨second, _ | ⟨third, _ | ⟨_, _⟩⟩⟩⟩ <;> try cases denoted
    cases type <;> try cases denoted
    obtain ⟨inputsType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases inputsType <;> try cases denoted
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨thirdMeaning, thirdDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    exact assumed _ _ environment _ _ _ _ _ _ _ (first _ _ firstDenoted)
      (second _ _ secondDenoted) (third _ _ thirdDenoted) writes
  all_goals exact False.elim assumed

/-- The lowering of a function of one parameter without readers binds no name {lit}`undefined` and
gives an arrow function of the parameter that its pattern binds, or of none for the one value of the
type of one value, whose body gives what the expression of the lowered body of the function
evaluates to. -/
theorem lowerBody_lambda {lowering : Effect.TermContext} (readers : lowering.readers = [])
    {binder : Binder} {term : Term} {resultType : Option TypeTerm} {result : TypeScript.Body}
    (lowered : Effect.lowerBody lowering (.lambda binder term resultType) = .ok result) :
    "undefined" ∉ Effect.boundOf binder.pattern ∧
    ∃ parameters inner arrowBody returnType, Effect.lowerBody lowering term = .ok inner ∧
      result = .expression (.arrow [] parameters .inline returnType arrowBody) ∧
      (∀ environment value, Evaluates host environment (Effect.expressionOf inner) value →
        EvaluatesBody host environment arrowBody value) ∧
      ((binder.pattern = .unit ∧ parameters = []) ∨
        ∃ binding type, Effect.bindingOf binder.pattern = .ok binding ∧
          parameters = [.mk binding type]) := by
  obtain ⟨pattern, annotation⟩ := binder
  simp only [Effect.lowerBody, filter_readers readers] at lowered
  split at lowered
  · cases lowered
  rename_i free
  refine ⟨by simpa using free, ?_⟩
  cases loweredTerm : Effect.lowerBody lowering term with
  | error _ =>
    cases pattern <;> simp only [loweredTerm, bind, Except.bind, pure, Except.pure] at lowered <;>
      (try split at lowered) <;> simp at lowered
  | ok inner =>
    simp only [loweredTerm, bind, Except.bind] at lowered
    cases pattern with
    | unit =>
      split at lowered
      · simp only [pure, Except.pure, Except.ok.injEq] at lowered
        subst lowered
        exact ⟨[], _, _, _, rfl, rfl, fun _ _ ↦ evaluatesBody_arrowBodyOf host, .inl ⟨rfl, rfl⟩⟩
      · rename_i notUnit
        exact absurd rfl notUnit
    | name name =>
      simp only [Effect.bindingOf, pure, Except.pure, Except.ok.injEq] at lowered
      subst lowered
      exact ⟨_, _, _, _, rfl, rfl, fun _ _ ↦ evaluatesBody_arrowBodyOf host,
        .inr ⟨_, _, rfl, rfl⟩⟩
    | pair fields first second =>
      cases bound : Effect.bindingOf (.pair fields first second) with
      | error _ => simp [bound] at lowered
      | ok binding =>
        simp only [bound, pure, Except.pure, Except.ok.injEq] at lowered
        subst lowered
        exact ⟨_, _, _, _, rfl, rfl, fun _ _ ↦ evaluatesBody_arrowBodyOf host,
          .inr ⟨_, _, rfl, rfl⟩⟩

/-- The lowering of the binders of a positional function succeeds only where no binder binds
{lit}`undefined` and every pattern lowers to the binding of its parameter. -/
theorem lowerBinders_eq {typeContext : Effect.Context} :
    ∀ {binders : List Binder} {parameters : List TypeScript.Parameter},
    Effect.lowerBinders typeContext binders = .ok parameters →
    List.Forall₂ (fun binder parameter ↦ "undefined" ∉ Effect.boundOf binder.pattern ∧
      ∃ binding type, Effect.bindingOf binder.pattern = .ok binding ∧
        parameter = .mk binding type) binders parameters
  | [], _, lowered => by
    simp only [Effect.lowerBinders, pure, Except.pure, Except.ok.injEq] at lowered
    subst lowered
    exact .nil
  | binder :: rest, _, lowered => by
    simp only [Effect.lowerBinders] at lowered
    split at lowered
    · cases lowered
    rename_i free
    cases bound : Effect.bindingOf binder.pattern with
    | error _ => simp [bound, bind, Except.bind] at lowered
    | ok binding =>
    cases loweredRest : Effect.lowerBinders typeContext rest with
    | error _ => simp [bound, loweredRest, bind, Except.bind] at lowered
    | ok parameters =>
      simp only [bound, loweredRest, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
        at lowered
      subst lowered
      exact .cons ⟨by simpa using free, binding, _, bound, rfl⟩ (lowerBinders_eq loweredRest)

/-- The lowering of a positional function without readers lowers every binder and gives an arrow
function of its parameters whose body gives what the expression of the lowered body evaluates
to. -/
theorem lowerBody_positional {lowering : Effect.TermContext} (readers : lowering.readers = [])
    {first second : Binder} {rest : List Binder} {term : Term} {resultType : Option TypeTerm}
    {result : TypeScript.Body}
    (lowered : Effect.lowerBody lowering (.positional first second rest term resultType) =
      .ok result) :
    ∃ parameters inner arrowBody returnType,
      List.Forall₂ (fun binder parameter ↦ "undefined" ∉ Effect.boundOf binder.pattern ∧
        ∃ binding type, Effect.bindingOf binder.pattern = .ok binding ∧
          parameter = .mk binding type) (first :: second :: rest) parameters ∧
      Effect.lowerBody lowering term = .ok inner ∧
      result = .expression (.arrow [] parameters .inline returnType arrowBody) ∧
      (∀ environment value, Evaluates host environment (Effect.expressionOf inner) value →
        EvaluatesBody host environment arrowBody value) := by
  simp only [Effect.lowerBody, filter_readers readers] at lowered
  cases loweredBinders : Effect.lowerBinders
      { theory := lowering.theory, mainModule := Lean.Name.anonymous, channels := false }
      (first :: second :: rest) with
  | error _ => simp [loweredBinders, bind, Except.bind] at lowered
  | ok parameters =>
  cases loweredTerm : Effect.lowerBody lowering term with
  | error _ => simp [loweredBinders, loweredTerm, bind, Except.bind] at lowered
  | ok inner =>
    simp only [loweredBinders, loweredTerm, bind, Except.bind, pure, Except.pure, Except.ok.injEq]
      at lowered
    subst lowered
    exact ⟨parameters, inner, _, _, lowerBinders_eq loweredBinders, rfl, rfl,
      fun _ _ ↦ evaluatesBody_arrowBodyOf host⟩

/-- A closure whose parameters lower from binders of a positional function represents the
denotation of those binders over a sound body, after any prefix of parameters already bound. -/
theorem representsPositional_of_binders {lowering : Effect.TermContext}
    {primitives : List Primitive} {globals : List (Reference × Option ℕ)} {names : List String}
    {captured : Environment} {allParameters : List TypeScript.Parameter}
    {arrowBody : TypeScript.Body} {term : Term} {inner : TypeScript.Body}
    (sound : Sound host representation lowering term (Effect.expressionOf inner))
    (evaluatesBody : ∀ environment value,
      Evaluates host environment (Effect.expressionOf inner) value →
        EvaluatesBody host environment arrowBody value)
    (primitivesSub : term.primitives ⊆ primitives) (globalsSub : term.globals ⊆ globals)
    (bodyNamesSub : term.boundNames ⊆ names)
    (assumed : ∀ primitive ∈ primitives, Assumption host representation primitive)
    (named : ∀ global ∈ globals, ∀ scope : Environment, (∀ entry ∈ scope, entry.1 ∈ names) →
      Global host representation lowering (scope ++ captured) global)
    (structured : (∀ reference interpreted,
        interpretation.structure? reference = some interpreted →
        ∀ scope : Environment, (∀ entry ∈ scope, entry.1 ∈ names) →
          Structure host representation lowering (scope ++ captured) reference interpreted) ∧
      ∀ reference ∈ interpretation.bundles, ∀ scope : Environment,
        (∀ entry ∈ scope, entry.1 ∈ names) →
          Bundle host lowering (scope ++ captured) reference)
    (unbound : captured.lookup "undefined" = none) :
    ∀ {binders : List Binder} {remainingParameters : List TypeScript.Parameter}
      {prefixArgs : List Value} {prefixBound : Environment}
      {context : Context} {values : context.Denotation interpretation.types}
      {type : SemanticType}
      {meaning : context.Denotation interpretation.types → type.Denotation interpretation.types},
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
      denotePositionalBinders interpretation.types
        (fun extended codomain ↦ Term.denote interpretation extended term codomain) context
        binders type = some meaning →
      RepresentsPositional host representation (.closure captured allParameters arrowBody)
        prefixArgs type (meaning values)
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _, denoted => by cases denoted
  | [binder], [_], prefixArgs, prefixBound, context, values, type, meaning, bindsPrefix,
    prefixNamed, prefixFree, represented, covered, bindersNamesSub,
    .cons ⟨free, binding, _, bound, paramEq⟩ .nil, denoted => by
    subst paramEq
    cases type <;> try cases denoted
    rename_i domain codomain
    simp only [List.all_cons, List.all_nil, Bool.and_true] at covered
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at bindersNamesSub
    change (if binder.type.all (·.semantic? {} == some domain) then (do
        let ⟨extended, bindValues⟩ ← binder.pattern.extend? interpretation.types domain context
        let bodyValue ← Term.denote interpretation extended term codomain
        return fun values argument ↦ bodyValue (bindValues (argument, values))) else none) =
      some meaning at denoted
    split at denoted
    · obtain ⟨⟨extended, bindValues⟩, extendedFound, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨bodyMeaning, bodyDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      cases denoted
      intro this argument x trailing argumentRepresents
      obtain ⟨boundEnvironment, binds, boundNamed, extendedRepresented⟩ :=
        bind?_of_extend? host representation covered bound extendedFound argumentRepresents
          represented
      have inNames : ∀ scope : Environment, (∀ entry ∈ scope, entry.1 ∈ names) →
          ∀ entry ∈ scope ++ (boundEnvironment ++ prefixBound), entry.1 ∈ names := by
        intro scope inside entry member
        rcases List.mem_append.mp member with inScope | inBoth
        · exact inside entry inScope
        · rcases List.mem_append.mp inBoth with inBound | inPrefix
          · exact bindersNamesSub (boundNamed entry inBound)
          · exact prefixNamed entry inPrefix
      have allFree : ∀ entry ∈ boundEnvironment ++ prefixBound, entry.1 ≠ "undefined" := by
        intro entry member same
        rcases List.mem_append.mp member with inBound | inPrefix
        · exact free (by simpa [same] using boundNamed entry inBound)
        · exact prefixFree entry inPrefix same
      obtain ⟨result, evaluated, represents⟩ := sound primitives globals names
        ((boundEnvironment ++ prefixBound) ++ captured) primitivesSub globalsSub bodyNamesSub
        assumed
        (fun global member scope inside ↦ by
          simpa [List.append_assoc] using named global member _ (inNames scope inside))
        ⟨fun reference interpreted found scope inside ↦ by
          simpa [List.append_assoc] using structured.1 reference interpreted found _
            (inNames scope inside),
         fun reference member scope inside ↦ by
          simpa [List.append_assoc] using structured.2 reference member _
            (inNames scope inside)⟩
        extended (bindValues (x, values)) (by simpa [List.append_assoc] using extendedRepresented)
        ((lookup_append_of_absent allFree).trans unbound) _ _ bodyDenoted
      refine ⟨result, .closure ?_ (evaluatesBody _ _ evaluated), represents⟩
      rw [bindsPrefix (argument :: trailing)]
      simp [bindParameters?, binds]
    · cases denoted
  | binder :: second :: rest, _ :: restParameters, prefixArgs, prefixBound, context, values,
    type, meaning, bindsPrefix, prefixNamed, prefixFree, represented, covered, bindersNamesSub,
    .cons ⟨free, binding, _, bound, paramEq⟩ restLowered, denoted => by
    subst paramEq
    cases type <;> try cases denoted
    rename_i domain restType
    simp only [List.all_cons, Bool.and_eq_true] at covered
    simp only [List.flatMap_cons, List.append_subset] at bindersNamesSub
    change (if binder.type.all (·.semantic? {} == some domain) then (do
        let ⟨extended, bindValues⟩ ← binder.pattern.extend? interpretation.types domain context
        let restValue ← denotePositionalBinders interpretation.types
          (fun extended codomain ↦ Term.denote interpretation extended term codomain) extended
          (second :: rest) restType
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
      refine representsPositional_of_binders sound evaluatesBody primitivesSub globalsSub
        bodyNamesSub assumed named structured unbound (prefixArgs := prefixArgs ++ [argument])
        (prefixBound := boundEnvironment ++ prefixBound) ?_ ?_ ?_
        (by simpa [List.append_assoc] using extendedRepresented)
        (by simpa using covered.2) (by simpa using bindersNamesSub.2)
        restLowered restDenoted
      · intro trailing
        rw [List.append_assoc, List.singleton_append, bindsPrefix (argument :: trailing)]
        simp only [bindParameters?, binds, List.headD_cons, List.tail_cons, Option.bind_eq_bind,
          Option.bind_some, Option.pure_def]
        cases bindParameters? restParameters trailing <;> simp [List.append_assoc]
      · intro entry member
        rcases List.mem_append.mp member with inBound | inPrefix
        · exact bindersNamesSub.1 (boundNamed entry inBound)
        · exact prefixNamed entry inPrefix
      · intro entry member same
        rcases List.mem_append.mp member with inBound | inPrefix
        · exact free (by simpa [same] using boundNamed entry inBound)
        · exact prefixFree entry inPrefix same
    · cases denoted
  | [_], [], _, _, _, _, _, _, _, _, _, _, _, _, shape, _
  | _ :: _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, shape, _ => by cases shape
  | [_], _ :: _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, shape, _ => by
    cases shape with
    | cons _ tail => cases tail

mutual

/-- The expression of the body that the lowering without readers gives a covered term keeps the
meaning of the term. -/
theorem sound_of_lowerBody {lowering : Effect.TermContext} (readers : lowering.readers = []) :
    ∀ (term : Term) (body : TypeScript.Body), term.covered →
      Effect.lowerBody lowering term = .ok body →
      Sound host representation lowering term (Effect.expressionOf body)
  | .bound name, _, _, lowered => by
    simp only [Effect.lowerBody, readers, List.lookup, Option.getD, pure, Except.pure,
      Except.ok.injEq] at lowered
    subst lowered
    intro _ _ _ environment _ _ _ _ _ _ context values represented unbound type meaning denoted
    obtain ⟨⟨found, get⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    dsimp only at denoted
    split at denoted
    · rename_i same
      subst same
      cases denoted
      obtain ⟨bound, boundLooked, represents⟩ := represented name found get looked
      exact ⟨bound, .identifier boundLooked, represents⟩
    · -- A variable of a morphism stands for its function, which the same value represents.
      split at denoted
      · split at denoted
        · rename_i same
          subst same
          cases denoted
          obtain ⟨bound, boundLooked, represents⟩ := represented name _ _ looked
          exact ⟨bound, .identifier boundLooked, represents⟩
        · cases denoted
      · cases denoted
  | .number _, _, _, lowered | .character _, _, _, lowered | .text _, _, _, lowered => by
    simp only [Effect.lowerBody, pure, Except.pure, Except.ok.injEq] at lowered
    subst lowered
    intro _ _ _ environment _ _ _ _ _ _ context values _ _ type meaning denoted
    cases type <;> cases denoted
    exact ⟨_, .literal, rfl⟩
  | .unit, _, _, lowered => by
    simp only [Effect.lowerBody, pure, Except.pure, Except.ok.injEq] at lowered
    subst lowered
    intro _ _ _ environment _ _ _ _ _ _ context values _ unbound type meaning denoted
    cases type <;> cases denoted
    -- The name `undefined` that no binding of the environment shadows is the value itself.
    exact ⟨_, .undefined unbound, rfl⟩
  | .array elements, _, covered, lowered => by
    simp only [Term.covered] at covered
    cases loweredElements : Effect.lowerTerms lowering elements with
    | error _ => simp [Effect.lowerBody, loweredElements, bind, Except.bind] at lowered
    | ok expressions =>
      simp only [Effect.lowerBody, loweredElements, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at lowered
      subst lowered
      have sounds := forall₂_sound_of_lowerTerms readers elements expressions covered
        loweredElements
      intro primitives globals names environment primitivesSub globalsSub namesSub assumed named
        structured context values represented unbound type meaning denoted
      cases type <;> try cases denoted
      obtain ⟨evaluated, evaluatedAll, represents⟩ := evaluatesAll_of_denoteElements host
        representation (forall₂_keeps_of_forall₂_sound host representation assumed named
          structured represented unbound sounds primitivesSub globalsSub namesSub) denoted
      exact ⟨_, .array evaluatedAll, evaluated, rfl, represents⟩
  | .element tuple index, _, covered, lowered => by
    simp only [Term.covered] at covered
    cases loweredTuple : Effect.lowerBody lowering tuple with
    | error _ => simp [Effect.lowerBody, loweredTuple, bind, Except.bind] at lowered
    | ok tupleBody =>
      simp only [Effect.lowerBody, loweredTuple, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at lowered
      subst lowered
      have sound := sound_of_lowerBody readers tuple tupleBody covered loweredTuple
      intro primitives globals names environment primitivesSub globalsSub namesSub assumed named
        structured context values represented unbound type meaning denoted
      rcases index with _ | _ | index
      · obtain ⟨tupleType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        split at denoted
        rotate_left
        · cases denoted
        obtain ⟨tupleMeaning, tupleDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        cases denoted
        obtain ⟨_, evaluated, first, _, rfl, represents, _⟩ := sound primitives globals names
          environment primitivesSub globalsSub namesSub assumed named structured context values
          represented unbound _ _ tupleDenoted
        exact ⟨first, .element (position := 0) evaluated .literal, represents⟩
      · obtain ⟨tupleType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        split at denoted
        rotate_left
        · cases denoted
        obtain ⟨tupleMeaning, tupleDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        cases denoted
        obtain ⟨_, evaluated, _, second, rfl, _, represents⟩ := sound primitives globals names
          environment primitivesSub globalsSub namesSub assumed named structured context values
          represented unbound _ _ tupleDenoted
        exact ⟨second, .element (position := 1) evaluated .literal, represents⟩
      · cases denoted
  | .field whole name, _, covered, lowered => by
    simp only [Term.covered] at covered
    cases loweredWhole : Effect.lowerBody lowering whole with
    | error _ => simp [Effect.lowerBody, loweredWhole, bind, Except.bind] at lowered
    | ok wholeBody =>
      simp only [Effect.lowerBody, loweredWhole, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at lowered
      subst lowered
      have sound := sound_of_lowerBody readers whole wholeBody covered loweredWhole
      intro primitives globals names environment primitivesSub globalsSub namesSub assumed named
        structured context values represented unbound type meaning denoted
      obtain ⟨wholeType, typed, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      cases wholeType <;> try cases denoted
      -- A field of a product that names its fields or of a record is a property of its value.
      case product | recordCons =>
        obtain ⟨⟨found, project⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        obtain ⟨wholeMeaning, wholeDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        split at denoted
        · rename_i same
          subst same
          cases denoted
          obtain ⟨value, evaluated, represents⟩ := sound primitives globals names environment
            primitivesSub globalsSub namesSub assumed named structured context values represented
            unbound _ _ wholeDenoted
          obtain ⟨field, held, fieldRepresents⟩ :=
            property_of_field? host representation looked represents
          exact ⟨field, .member evaluated held, fieldRepresents⟩
        · cases denoted
      rename_i reference
      obtain ⟨interpreted, interpretedFound, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨⟨found, project⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨wholeMeaning, wholeDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      split at denoted
      · rename_i same
        subst same
        cases denoted
        obtain ⟨value, evaluated, represents⟩ := sound primitives globals names environment
          primitivesSub globalsSub namesSub assumed named structured context values represented
          unbound _ _ wholeDenoted
        obtain ⟨fieldsHeld, _⟩ := structured.1 reference interpreted interpretedFound [] (by simp)
        obtain ⟨field, held, fieldRepresents⟩ :=
          fieldsHeld value _ name found project represents looked
        exact ⟨field, .member evaluated held, fieldRepresents⟩
      · cases denoted
  | .pair (some (firstName, secondName)) first second, _, covered, lowered => by
    simp only [Term.covered, Bool.and_eq_true, bne_iff_ne, ne_eq] at covered
    cases loweredFirst : Effect.lowerBody lowering first with
    | error _ => simp [Effect.lowerBody, loweredFirst, bind, Except.bind] at lowered
    | ok firstBody =>
    cases loweredSecond : Effect.lowerBody lowering second with
    | error _ => simp [Effect.lowerBody, loweredFirst, loweredSecond, bind, Except.bind] at lowered
    | ok secondBody =>
      simp only [Effect.lowerBody, loweredFirst, loweredSecond, bind, Except.bind, pure,
        Except.pure, Except.ok.injEq] at lowered
      subst lowered
      have firstSound := sound_of_lowerBody readers first firstBody covered.1.2 loweredFirst
      have secondSound := sound_of_lowerBody readers second secondBody covered.2 loweredSecond
      intro primitives globals names environment primitivesSub globalsSub namesSub assumed named
        structured context values represented unbound type meaning denoted
      simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset]
        at primitivesSub globalsSub namesSub
      cases type <;> try cases denoted
      rename_i typeFields firstType secondType
      change (if some (firstName, secondName) = typeFields then (do
          let firstValue ← Term.denote interpretation context first firstType
          let secondValue ← Term.denote interpretation context second secondType
          return fun values ↦ (firstValue values, secondValue values)) else none) =
        some meaning at denoted
      split at denoted
      · rename_i same
        subst same
        obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        cases denoted
        obtain ⟨firstValue, firstEvaluated, firstRepresents⟩ := firstSound primitives globals
          names environment primitivesSub.1 globalsSub.1 namesSub.1 assumed named structured
          context values represented unbound _ _ firstDenoted
        obtain ⟨secondValue, secondEvaluated, secondRepresents⟩ := secondSound primitives globals
          names environment primitivesSub.2 globalsSub.2 namesSub.2 assumed named structured
          context values represented unbound _ _ secondDenoted
        -- The object holds its two properties by their names, which differ.
        refine ⟨_, .object (.cons firstEvaluated (.cons secondEvaluated .nil)), firstValue,
          secondValue, ?_, ?_, firstRepresents, secondRepresents⟩
        · simp [Host.Property, List.lookup, beq_eq_false_iff_ne.mpr covered.1.1]
        · simp [Host.Property]
      · cases denoted
  | .pair none first second, _, covered, lowered => by
    simp only [Term.covered, Bool.and_eq_true] at covered
    cases loweredFirst : Effect.lowerBody lowering first with
    | error _ => simp [Effect.lowerBody, loweredFirst, bind, Except.bind] at lowered
    | ok firstBody =>
    cases loweredSecond : Effect.lowerBody lowering second with
    | error _ => simp [Effect.lowerBody, loweredFirst, loweredSecond, bind, Except.bind] at lowered
    | ok secondBody =>
      simp only [Effect.lowerBody, loweredFirst, loweredSecond, bind, Except.bind, pure,
        Except.pure, Except.ok.injEq] at lowered
      subst lowered
      have firstSound := sound_of_lowerBody readers first firstBody covered.1 loweredFirst
      have secondSound := sound_of_lowerBody readers second secondBody covered.2
        loweredSecond
      intro primitives globals names environment primitivesSub globalsSub namesSub assumed named
        structured context values represented unbound type meaning denoted
      simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset]
        at primitivesSub globalsSub namesSub
      cases type <;> try cases denoted
      rename_i typeFields _ _
      cases typeFields <;> try cases denoted
      obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨secondMeaning, secondDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      cases denoted
      obtain ⟨firstValue, firstEvaluated, firstRepresents⟩ := firstSound primitives globals names
        environment primitivesSub.1 globalsSub.1 namesSub.1 assumed named structured context
        values represented unbound _ _ firstDenoted
      obtain ⟨secondValue, secondEvaluated, secondRepresents⟩ := secondSound primitives globals
        names environment primitivesSub.2 globalsSub.2 namesSub.2 assumed named structured context
        values represented unbound _ _ secondDenoted
      exact ⟨_, .asConst (.array (.cons firstEvaluated (.cons secondEvaluated .nil))), firstValue,
        secondValue, rfl, firstRepresents, secondRepresents⟩
  | .apply function argument, _, covered, lowered => by
    simp only [Term.covered, Bool.and_eq_true] at covered
    cases loweredFunction : Effect.lowerBody lowering function with
    | error _ => simp [Effect.lowerBody, loweredFunction, bind, Except.bind] at lowered
    | ok functionBody =>
    cases loweredArgument : Effect.lowerBody lowering argument with
    | error _ =>
      simp [Effect.lowerBody, loweredFunction, loweredArgument, bind, Except.bind] at lowered
    | ok argumentBody =>
      simp only [Effect.lowerBody, loweredFunction, loweredArgument, bind, Except.bind, pure,
        Except.pure, Except.ok.injEq] at lowered
      subst lowered
      have functionSound := sound_of_lowerBody readers function functionBody covered.1
        loweredFunction
      have argumentSound := sound_of_lowerBody readers argument argumentBody covered.2
        loweredArgument
      intro primitives globals names environment primitivesSub globalsSub namesSub assumed named
        structured context values represented unbound type meaning denoted
      simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset]
        at primitivesSub globalsSub namesSub
      obtain ⟨functionType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      cases functionType <;> try cases denoted
      -- A function and a morphism are applied alike, a morphism as its function.
      all_goals
        obtain ⟨functionMeaning, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        obtain ⟨argumentMeaning, argumentDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        cases denoted
        obtain ⟨functionValue, functionEvaluated, functionRepresents⟩ := functionSound primitives
          globals names environment primitivesSub.1 globalsSub.1 namesSub.1 assumed named
          structured context values represented unbound _ _ functionDenoted
        obtain ⟨argumentValue, argumentEvaluated, argumentRepresents⟩ := argumentSound primitives
          globals names environment primitivesSub.2 globalsSub.2 namesSub.2 assumed named
          structured context values represented unbound _ _ argumentDenoted
        exact evaluates_call host functionEvaluated (.cons argumentEvaluated .nil) fun this ↦
          functionRepresents this argumentValue _ [] argumentRepresents
  | .applyMorphism arrow argument, _, covered, lowered => by
    simp only [Term.covered, Bool.and_eq_true] at covered
    cases loweredArrow : Effect.lowerBody lowering arrow with
    | error _ => simp [Effect.lowerBody, loweredArrow, bind, Except.bind] at lowered
    | ok arrowBody =>
    cases loweredArgument : Effect.lowerBody lowering argument with
    | error _ =>
      simp [Effect.lowerBody, loweredArrow, loweredArgument, bind, Except.bind] at lowered
    | ok argumentBody =>
      simp only [Effect.lowerBody, loweredArrow, loweredArgument, bind, Except.bind, pure,
        Except.pure, Except.ok.injEq] at lowered
      subst lowered
      have arrowSound := sound_of_lowerBody readers arrow arrowBody covered.1 loweredArrow
      have argumentSound := sound_of_lowerBody readers argument argumentBody covered.2
        loweredArgument
      intro primitives globals names environment primitivesSub globalsSub namesSub assumed named
        structured context values represented unbound type meaning denoted
      simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset]
        at primitivesSub globalsSub namesSub
      obtain ⟨arrowType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      cases arrowType <;> try cases denoted
      obtain ⟨arrowMeaning, arrowDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨argumentMeaning, argumentDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      cases denoted
      obtain ⟨arrowValue, arrowEvaluated, arrowRepresents⟩ := arrowSound primitives
        globals names environment primitivesSub.1 globalsSub.1 namesSub.1 assumed named structured
        context values represented unbound _ _ arrowDenoted
      obtain ⟨argumentValue, argumentEvaluated, argumentRepresents⟩ := argumentSound primitives
        globals names environment primitivesSub.2 globalsSub.2 namesSub.2 assumed named structured
        context values represented unbound _ _ argumentDenoted
      exact evaluates_call host arrowEvaluated (.cons argumentEvaluated .nil) fun this ↦
        arrowRepresents this argumentValue _ [] argumentRepresents
  | .morphism function, body, covered, lowered => by
    simp only [Term.covered] at covered
    simp only [Effect.lowerBody] at lowered
    have sound := sound_of_lowerBody readers function body covered lowered
    intro primitives globals names environment primitivesSub globalsSub namesSub assumed named
      structured context values represented unbound type meaning denoted
    simp only [Term.primitives, Term.globals, Term.boundNames] at primitivesSub globalsSub namesSub
    cases type <;> try cases denoted
    obtain ⟨functionMeaning, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    -- The morphism that a function gives is applied as the function.
    exact sound primitives globals names environment primitivesSub globalsSub namesSub assumed
      named structured context values represented unbound _ _ functionDenoted
  | .lambda binder term _, _, covered, lowered => by
    simp only [Term.covered, Bool.and_eq_true] at covered
    obtain ⟨free, parameters, inner, arrowBody, _, loweredTerm, rfl, evaluatesBody, shape⟩ :=
      lowerBody_lambda host readers lowered
    have sound := sound_of_lowerBody readers term inner covered.2 loweredTerm
    intro primitives globals names environment primitivesSub globalsSub namesSub assumed named
      structured context values represented unbound type meaning denoted
    simp only [Term.boundNames, List.append_subset] at namesSub
    cases type <;> try cases denoted
    rename_i domain codomain
    change (if binder.type.all (·.semantic? {} == some domain) then (do
        let ⟨extended, binding⟩ ← binder.pattern.extend? interpretation.types domain context
        let bodyValue ← Term.denote interpretation extended term codomain
        return fun values argument ↦ bodyValue (binding (argument, values))) else none) =
      some meaning at denoted
    split at denoted
    · obtain ⟨⟨extended, bindValues⟩, extendedFound, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨bodyMeaning, bodyDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      cases denoted
      refine ⟨_, .arrow, ?_⟩
      intro this argument x rest argumentRepresents
      rcases shape with ⟨unitPattern, rfl⟩ | ⟨binding, annotation, bound, rfl⟩
      · rw [unitPattern] at extendedFound
        cases domain <;> cases extendedFound
        obtain ⟨result, evaluated, represents⟩ := sound primitives globals names environment
          primitivesSub globalsSub namesSub.2 assumed named structured context values represented
          unbound _ _ bodyDenoted
        exact ⟨result, .closure rfl (evaluatesBody _ _ evaluated), represents⟩
      · obtain ⟨boundEnvironment, binds, boundNamed, extendedRepresented⟩ :=
          bind?_of_extend? host representation covered.1 bound extendedFound argumentRepresents
            represented
        have inNames : ∀ scope : Environment, (∀ entry ∈ scope, entry.1 ∈ names) →
            ∀ entry ∈ scope ++ boundEnvironment, entry.1 ∈ names :=
          fun scope inside entry inScope ↦ (List.mem_append.mp inScope).elim (inside entry)
            fun inBound ↦ namesSub.1 (boundNamed entry inBound)
        obtain ⟨result, evaluated, represents⟩ := sound primitives globals names
          (boundEnvironment ++ environment) primitivesSub globalsSub namesSub.2 assumed
          (fun global member scope inside ↦ by
            simpa [List.append_assoc] using named global member _ (inNames scope inside))
          ⟨fun reference interpreted found scope inside ↦ by
            simpa [List.append_assoc] using structured.1 reference interpreted found _
              (inNames scope inside),
           fun reference member scope inside ↦ by
            simpa [List.append_assoc] using structured.2 reference member _
              (inNames scope inside)⟩
          extended (bindValues (x, values)) extendedRepresented
          -- The pattern binds no name `undefined`, as the lowering refuses one.
          ((lookup_append_of_absent fun entry member same ↦
            free (by simpa [same] using boundNamed entry member)).trans unbound) _ _ bodyDenoted
        exact ⟨result, .closure (by simp [bindParameters?, binds]) (evaluatesBody _ _ evaluated),
          represents⟩
    · cases denoted
  | .positional first second rest term _, _, covered, lowered => by
    simp only [Term.covered, Bool.and_eq_true] at covered
    obtain ⟨parameters, inner, arrowBody, _, bindersLowered, loweredTerm, rfl, evaluatesBody⟩ :=
      lowerBody_positional host readers lowered
    have sound := sound_of_lowerBody readers term inner covered.2 loweredTerm
    intro primitives globals names environment primitivesSub globalsSub namesSub assumed named
      structured context values represented unbound type meaning denoted
    simp only [Term.boundNames, List.append_subset] at namesSub
    cases type <;> try cases denoted
    rename_i domain restType
    refine ⟨_, .arrow, ?_⟩
    exact representsPositional_of_binders host representation sound evaluatesBody primitivesSub
      globalsSub namesSub.2 assumed named structured unbound (prefixArgs := []) (prefixBound := [])
      (fun trailing ↦ by simp) (by simp) (by simp) represented covered.1 namesSub.1 bindersLowered
      denoted
  | .bind name value term, _, covered, lowered => by
    simp only [Term.covered, Bool.and_eq_true] at covered
    simp only [Effect.lowerBody, filter_readers readers] at lowered
    split at lowered
    · cases lowered
    rename_i free
    cases loweredTerm : Effect.lowerBody lowering term with
    | error _ => simp [loweredTerm, bind, Except.bind] at lowered
    | ok rest =>
    cases loweredValue : Effect.lowerBody lowering value with
    | error _ => simp [loweredTerm, loweredValue, bind, Except.bind] at lowered
    | ok valueBody =>
      simp only [loweredTerm, loweredValue, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at lowered
      subst lowered
      have valueSound := sound_of_lowerBody readers value valueBody covered.1 loweredValue
      have termSound := sound_of_lowerBody readers term rest covered.2 loweredTerm
      intro primitives globals names environment primitivesSub globalsSub namesSub assumed named
        structured context values represented unbound type meaning denoted
      simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset,
        List.cons_subset] at primitivesSub globalsSub namesSub
      obtain ⟨valueType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨valueMeaning, valueDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨termMeaning, termDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      cases denoted
      obtain ⟨bound, valueEvaluated, valueRepresents⟩ := valueSound primitives globals names
        environment primitivesSub.1 globalsSub.1 namesSub.2.1 assumed named structured context
        values represented unbound _ _ valueDenoted
      have inNames : ∀ scope : Environment, (∀ entry ∈ scope, entry.1 ∈ names) →
          ∀ entry ∈ scope ++ [(name, bound)], entry.1 ∈ names :=
        fun scope inside entry inScope ↦ (List.mem_append.mp inScope).elim (inside entry)
          fun inBound ↦ by
            simp only [List.mem_singleton] at inBound
            exact inBound ▸ namesSub.1
      obtain ⟨result, evaluated, represents⟩ := termSound primitives globals names
        ((name, bound) :: environment) primitivesSub.2 globalsSub.2 namesSub.2.2 assumed
        (fun global member scope inside ↦ by
          simpa using named global member _ (inNames scope inside))
        ⟨fun reference interpreted found scope inside ↦ by
          simpa using structured.1 reference interpreted found _ (inNames scope inside),
         fun reference member scope inside ↦ by
          simpa using structured.2 reference member _ (inNames scope inside)⟩
        _ _ (representsContext_cons host representation represented valueRepresents)
        -- The binding binds no name `undefined`, as the lowering refuses one.
        ((lookup_append_of_absent (scope := [(name, bound)]) fun entry member ↦ by
          simp only [List.mem_singleton] at member
          subst member
          exact free).trans unbound) _ _ termDenoted
      exact ⟨result, .callParenthesized (.call (by simp) (by simp) .arrow .nil (.closure rfl
        (.block (.constant valueEvaluated (evaluatesStatements_of_evaluates host evaluated))))),
        represents⟩
  | .construct reference carrier fields, body, covered, lowered => by
    simp only [Term.covered, Bool.and_eq_true, decide_eq_true_eq] at covered
    obtain ⟨properties, constructor, loweredFields, emptyLowered, shape⟩ :=
      lowerBody_construct lowered
    have sounds := forall₂_sound_of_lowerFields readers fields properties covered.2
      loweredFields
    intro primitives globals names environment primitivesSub globalsSub namesSub assumed named
      structured context values represented unbound type meaning denoted
    -- A bundled structure is built at the record of its fields by the constructor of its root,
    -- which gives a value that holds the properties of the object of the fields.
    have recorded : ∀ name record rest
        (recordMeaning : context.Denotation interpretation.types →
          (SemanticType.recordCons name record rest).Denotation interpretation.types),
        (if interpretation.bundles.any fun bundle ↦ decide (bundle = reference) then
          Term.denoteRecord interpretation context fields (.recordCons name record rest)
          else none) = some recordMeaning →
        Computes host representation environment (Effect.expressionOf body)
          (.recordCons name record rest) (recordMeaning values) := by
      intro name record rest meaning recordDenoted
      split at recordDenoted
      · rename_i isBundle
        obtain ⟨bundle, member, same⟩ := List.any_eq_true.mp isBundle
        obtain rfl : bundle = reference := of_decide_eq_true same
        obtain ⟨evaluated, evaluatedProperties, evaluatedNames, representsOf⟩ :=
          evaluatesProperties_of_denoteRecord host representation
            (forall₂_keeps_of_forall₂_sound_fields host representation assumed named structured
              represented unbound sounds primitivesSub globalsSub namesSub) recordDenoted
        obtain ⟨function, functionEvaluated, calls⟩ :=
          structured.2 bundle member [] (by simp) constructor emptyLowered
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
          let fieldValues ← Term.denoteFields interpretation context fields interpreted.fields
          return fun values ↦ interpreted.make (fieldValues values)) else none) =
        some meaning at denoted
      split at denoted
      · rename_i same
        subst same
        obtain ⟨interpreted, found, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        obtain ⟨fieldsMeaning, fieldsDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        cases denoted
        obtain ⟨evaluated, evaluatedProperties, fieldsRepresent⟩ :=
          evaluatesProperties_of_denoteFields host representation
            (forall₂_keeps_of_forall₂_sound_fields host representation assumed named structured
              represented unbound sounds primitivesSub globalsSub namesSub) fieldsDenoted
        obtain ⟨_, called⟩ := structured.1 reference interpreted found [] (by simp)
        cases shape
        obtain ⟨function, functionEvaluated, calls⟩ := called constructor emptyLowered
        exact evaluates_call host functionEvaluated (.cons (.object evaluatedProperties) .nil)
          (calls evaluated _ fieldsRepresent)
      · cases denoted
  | .global reference terms, _, covered, lowered => by
    simp only [Term.covered] at covered
    obtain ⟨expression, expressions, emptyLowered, loweredTerms, rfl⟩ := lowerBody_global lowered
    have sounds := forall₂_sound_of_lowerTerms readers terms expressions covered
      loweredTerms
    intro primitives globals names environment primitivesSub globalsSub namesSub assumed named
      structured context values represented unbound type meaning denoted
    simp only [Term.globals, List.cons_subset] at globalsSub
    obtain ⟨⟨globalType, value⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨function, evaluated, representsFunction⟩ :=
      named _ globalsSub.1 [] (by simp) globalType value expression looked emptyLowered
    have keeps := forall₂_keeps_of_forall₂_sound host representation assumed named structured
      represented unbound sounds primitivesSub globalsSub.2 namesSub
    cases keeps with
    | nil =>
      change (if same : globalType = type then some (same ▸ fun _ ↦ value) else none) =
        some meaning at denoted
      split at denoted
      · rename_i same
        subst same
        cases denoted
        exact ⟨function, evaluated, representsFunction⟩
      · cases denoted
    | cons first rest =>
      obtain ⟨arguments, evaluatedAll, calls⟩ := calls_of_denoteArguments host representation
        (.cons first rest) denoted representsFunction
      exact evaluates_call host evaluated evaluatedAll (by simpa using calls)
  | .call function arguments, _, covered, lowered => by
    cases arguments with
    | nil =>
      -- The fragment covers a declaration that takes type parameters alone, a function without
      -- parameters, which the term calls with no arguments.
      obtain ⟨reference, rfl⟩ : ∃ reference, function = .global reference [] := by
        cases function with
        | global reference callArguments =>
          cases callArguments with
          | nil => exact ⟨reference, rfl⟩
          | cons => simp [Term.covered] at covered
        | _ => simp [Term.covered] at covered
      obtain ⟨expression, emptyLowered⟩ : ∃ expression,
          Effect.lowerBody lowering (.global reference []) = .ok (.expression expression) := by
        simp only [Effect.lowerBody, Effect.lowerTerms, bind, Except.bind, pure, Except.pure,
          List.isEmpty_nil, ite_true]
        cases lowering.module <;> exact ⟨_, rfl⟩
      have called : Effect.lowerBody lowering (.call (.global reference []) []) =
          .ok (.expression (.call expression [])) := by
        rw [show Effect.lowerBody lowering (.call (.global reference []) []) = (do
            return .expression (.call
              (Effect.expressionOf (← Effect.lowerBody lowering (.global reference [])))
              (← Effect.lowerTerms lowering []))) from rfl, emptyLowered]
        rfl
      rw [called] at lowered
      cases lowered
      intro primitives globals names environment primitivesSub globalsSub namesSub assumed named
        structured context values represented unbound type meaning denoted
      simp only [Term.globals, List.cons_subset, List.nil_subset, and_true] at globalsSub
      obtain ⟨functionType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨functionMeaning, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      change (if same : functionType = type then some (same ▸ functionMeaning) else none) =
        some meaning at denoted
      split at denoted
      · rename_i same
        subst same
        cases denoted
        obtain ⟨⟨globalType, value⟩, looked, functionDenoted⟩ :=
          Option.bind_eq_some_iff.mp functionDenoted
        change (if same : globalType = functionType then some (same ▸ fun _ ↦ value) else none) =
          some functionMeaning at functionDenoted
        split at functionDenoted
        · rename_i same
          subst same
          cases functionDenoted
          obtain ⟨function, evaluated, calls⟩ :=
            named _ globalsSub [] (by simp) globalType value expression looked emptyLowered
          exact evaluates_call host evaluated .nil calls
        · cases functionDenoted
      · cases denoted
    | cons first rest =>
      simp only [Term.covered, Bool.and_eq_true] at covered
      cases loweredFunction : Effect.lowerBody lowering function with
      | error _ => simp [Effect.lowerBody, loweredFunction, bind, Except.bind] at lowered
      | ok functionBody =>
      cases loweredArguments : Effect.lowerTerms lowering (first :: rest) with
      | error _ =>
        simp [Effect.lowerBody, loweredFunction, loweredArguments, bind, Except.bind] at lowered
      | ok expressions =>
        simp only [Effect.lowerBody, loweredFunction, loweredArguments, bind, Except.bind, pure,
          Except.pure, Except.ok.injEq] at lowered
        subst lowered
        have functionSound := sound_of_lowerBody readers function functionBody covered.1
          loweredFunction
        have argumentsSound := forall₂_sound_of_lowerTerms readers (first :: rest) expressions
          covered.2 loweredArguments
        intro primitives globals names environment primitivesSub globalsSub namesSub assumed named
          structured context values represented unbound type meaning denoted
        simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset]
          at primitivesSub globalsSub namesSub
        obtain ⟨functionType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        obtain ⟨functionMeaning, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        obtain ⟨functionValue, functionEvaluated, functionRepresents⟩ := functionSound primitives
          globals names environment primitivesSub.1 globalsSub.1 namesSub.1 assumed named structured
          context values represented unbound _ _ functionDenoted
        have keeps := forall₂_keeps_of_forall₂_sound host representation assumed named structured
          represented unbound argumentsSound primitivesSub.2 globalsSub.2 namesSub.2
        have representsPositional :
            RepresentsPositional host representation functionValue [] functionType
              (functionMeaning values) := by
          cases functionType with
          | function domain codomain =>
            exact fun this argument x trailing argumentRepresents ↦
              functionRepresents this argument x trailing argumentRepresents
          | positional domain restType =>
            exact fun argument x argumentRepresents ↦
              functionRepresents argument x argumentRepresents
          | _ => cases rest <;> cases denoted
        obtain ⟨evaluatedArgs, evaluatedAll, calls⟩ := calls_of_denotePositionalArguments host
          representation keeps denoted representsPositional
        exact evaluates_call host functionEvaluated evaluatedAll (by simpa using calls)
  | .primitive primitive terms, body, covered, lowered => by
    cases loweredTerms : Effect.lowerTerms lowering terms with
    | error _ => simp [Effect.lowerBody, loweredTerms, bind, Except.bind] at lowered
    | ok expressions =>
    simp only [Effect.lowerBody, loweredTerms, bind, Except.bind] at lowered
    obtain ⟨expression, writes, rfl⟩ :
        ∃ expression, Writes primitive expressions expression ∧ body = .expression expression := by
      cases ruled : Effect.rule primitive with
      | unavailable _ =>
        simp only [ruled] at lowered
        cases lowered
      | implemented template trust =>
        cases instantiated : template.instantiate expressions with
        | error failure =>
          cases failure <;> simp only [ruled, instantiated] at lowered <;> cases lowered
        | ok expression =>
          simp only [ruled, instantiated, pure, Except.pure, Except.ok.injEq] at lowered
          exact ⟨expression, ⟨template, trust, ruled, instantiated⟩, lowered.symm⟩
    intro primitives globals names environment primitivesSub globalsSub namesSub assumed named
      structured context values represented unbound type meaning denoted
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
      exact assumed _ primitivesSub.1 environment n expression writes
    · have coveredAll : Term.coveredAll terms := by
        cases primitive <;> first | exact absurd rfl literal | exact covered
      have sounds := forall₂_sound_of_lowerTerms readers terms expressions coveredAll
        loweredTerms
      exact keeps_primitive host representation literal (forall₂_keeps_of_forall₂_sound host
        representation assumed named structured represented unbound sounds primitivesSub.2
        globalsSub namesSub) writes (assumed primitive primitivesSub.1) type meaning denoted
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
    subst lowered
    exact .nil
  | term :: rest, _, covered, lowered => by
    simp only [Term.coveredAll, Bool.and_eq_true] at covered
    cases loweredTerm : Effect.lowerBody lowering term with
    | error _ => simp [Effect.lowerTerms, loweredTerm, bind, Except.bind] at lowered
    | ok body =>
    cases loweredRest : Effect.lowerTerms lowering rest with
    | error _ => simp [Effect.lowerTerms, loweredTerm, loweredRest, bind, Except.bind] at lowered
    | ok expressions =>
      simp only [Effect.lowerTerms, loweredTerm, loweredRest, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at lowered
      subst lowered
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
    subst lowered
    exact .nil
  | (name, term) :: rest, _, covered, lowered => by
    simp only [Term.coveredFields, Bool.and_eq_true] at covered
    cases loweredTerm : Effect.lowerBody lowering term with
    | error _ => simp [Effect.lowerFields, loweredTerm, bind, Except.bind] at lowered
    | ok body =>
    cases loweredRest : Effect.lowerFields lowering rest with
    | error _ => simp [Effect.lowerFields, loweredTerm, loweredRest, bind, Except.bind] at lowered
    | ok properties =>
      simp only [Effect.lowerFields, loweredTerm, loweredRest, bind, Except.bind, pure,
        Except.pure, Except.ok.injEq] at lowered
      subst lowered
      exact .cons ⟨_, rfl, sound_of_lowerBody readers term body covered.1 loweredTerm⟩
        (forall₂_sound_of_lowerFields readers rest properties covered.2 loweredRest)

end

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
    List.isEmpty_nil, ite_true] at lowered
  cases module : lowering.module <;>
    simp only [module, Except.ok.injEq, TypeScript.Body.expression.injEq] at lowered <;>
    subst lowered
  · exact .inl ⟨_, rfl⟩
  · unfold Effect.theoryMemberOf
    split
    · rename_i inModule
      refine .inr ⟨_, ?_, @decide_eq_true _ (nameDecEq _ _) (beq_iff_eq.mp inModule), rfl⟩
      split
      · -- The function at the monad that it is written at is the function itself or its form at
        -- the monad of the computations.
        cases lowering.monad with
        | none => simp [Reference.valueNames, Effect.functionReferenceOf]
        | some monad => cases monad <;> simp [Reference.valueNames, Effect.functionReferenceOf]
      · simp [Reference.valueNames]
    · exact .inl ⟨_, rfl⟩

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
  simp only [Effect.lowerBody, Effect.lowerFields, bind, Except.bind, pure, Except.pure] at lowered
  cases module : lowering.module <;>
    simp only [module, Except.ok.injEq, TypeScript.Body.expression.injEq,
      TypeScript.Expression.call.injEq] at lowered <;>
    obtain ⟨rfl, -⟩ := lowered
  · exact .inl ⟨_, rfl⟩
  · unfold Effect.theoryMemberOf
    split
    · rename_i inModule
      refine .inr ⟨_, ?_, @decide_eq_true _ (nameDecEq _ _) (beq_iff_eq.mp inModule), rfl⟩
      split <;> simp [Reference.constructorNames]
    · exact .inl ⟨_, rfl⟩

/-- A name that a file imports, or a name that a scope does not bind, evaluates in an environment
extended by the scope to the value it evaluates to in the environment. -/
theorem evaluates_append {scope environment : Environment} {expression : TypeScript.Expression}
    {value : Value}
    (reads : (∃ symbol, expression = .symbol symbol) ∨
      ∃ name, expression = .identifier name ∧ ∀ entry ∈ scope, entry.1 ≠ name)
    (evaluated : Evaluates host environment expression value) :
    Evaluates host (scope ++ environment) expression value := by
  rcases reads with ⟨symbol, rfl⟩ | ⟨name, rfl, absent⟩
  · cases evaluated
    exact .symbol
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
  -- A name that the term binds captures no name that a declaration reads, so every declaration is
  -- represented in every environment that extends the environment by such names.
  have reads : ∀ scope : Environment, (∀ entry ∈ scope, entry.1 ∈ term.boundNames) →
      ∀ expression, ((∃ symbol, expression = .symbol symbol) ∨
        ∃ name ∈ term.readNames interpretation lowering.module, expression = .identifier name) →
      ∀ value, Evaluates host environment expression value →
        Evaluates host (scope ++ environment) expression value := by
    intro scope inside expression shape value evaluated
    refine evaluates_append host ?_ evaluated
    rcases shape with symbol | ⟨name, read, rfl⟩
    · exact .inl symbol
    · exact .inr ⟨name, rfl, absent_of_captureFree free read inside⟩
  -- The constructor of a structure or of a bundled structure reads a name that the file imports or
  -- one of those names.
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
    (List.Subset.refl _) assumed ?_ ⟨?_, ?_⟩ context values represented unbound type meaning denoted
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

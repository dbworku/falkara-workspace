/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Assumption.Representation
public import Certificate.Lowering.Fragment
public import Semantics.Term
public import Translator.Target.Effect.Term

import all Translator.Target.Effect.Declaration
import all Translator.Target.Effect.Term

/-!
# Sound

The module states what the lowering keeps of a term: what the representation of a declaration of
the theory, of a structure, and of a bundled structure in an environment states, when an expression
keeps the meaning of a term in a context, and when the body that the lowering gives a term does, and
proves how a call, a block, and the rule of a primitive evaluate.

## Implementation Notes

A declaration of the theory is a value of the program around the term, by its name in the module or
by the name that the file imports, so its representation is a hypothesis: the expression that the
lowering gives it evaluates to a value that represents its value, called with as many arguments as
the term gives it at once, and a structure is a value of the host whose fields are its properties,
which the constructor that the lowering calls builds from the object of its fields, the constructor
of its module or, for a bundled structure in a module, its primitive constructor. A bundled
structure is built at the record of its fields by the constructor that the lowering calls, which
gives, on an object of a property for every field, a value that holds every property of the object,
so its representation is a hypothesis as well, which the primitive constructor that the translator
writes meets. A hypothesis holds in the environment of the term. The name of a declaration in the
module is a name that a parameter of the same name would capture, so the theorem takes a term free
of capture, which binds no name that the expression of a declaration may read in its module, a
decision on the term, and the hypotheses then hold in every environment that a binding of the term
extends the environment to.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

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
      | some 0 => Represents host representation (.function .nil type) function value
      | some arity => match type, value with
        | .function domains codomain, value =>
          domains.length = arity ∧
            Represents host representation (.function domains codomain) function value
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

/-- Tells whether a bundled structure of the theory of the distinct names of its fields is
represented in an environment: the constructor that the lowering calls on the object of the fields
of the structure, its primitive constructor, gives, on a literal object of a property for every name
in order and at every value of {lit}`this`, a value that holds every property of the object. -/
def Bundle (lowering : Effect.TermContext) (environment : Environment) (reference : Reference)
    (names : List String) : Prop :=
  ∀ constructor, Effect.lowerBody lowering (.construct reference none []) =
      .ok (.expression (.call constructor [.object []])) →
    ∃ function, Evaluates host environment constructor function ∧
      ∀ values : List (String × Value), values.map (·.1) = names → names.Nodup → ∀ this, ∃ result,
        Calls host function this [.object values.reverse] result ∧
          ∀ entry ∈ values, host.Property result entry.1 entry.2

/-- Tells whether an expression evaluates in an environment to a value that represents the meaning
of a term in a context at its values, at every semantic type at which the term has one. -/
def Keeps (environment : Environment) (context : Context)
    (values : context.Denotation interpretation.types) (term : Term)
    (expression : TypeScript.Expression) : Prop :=
  ∀ type meaning, Term.denote interpretation context term type = some meaning →
    Computes host representation environment expression type (meaning values)

/-- The ambient assumptions held of an environment and its extensions or dead-zone masks by names
in {lit}`names`. -/
structure EnvAssumptions (lowering : Effect.TermContext) (primitives : List Primitive)
    (globals : List (Reference × Option ℕ)) (names : List String)
    (environment : Environment) : Prop where
  /-- Every primitive in {lit}`primitives` satisfies its assumption. -/
  assumed : ∀ primitive ∈ primitives, Assumption host representation primitive
  /-- Every global in {lit}`globals` is represented under any extension and mask by names in
  {lit}`names`. -/
  named : ∀ global ∈ globals, ∀ scope : Environment, ∀ blocked : List String,
    (∀ entry ∈ scope, entry.1 ∈ names) → (∀ b ∈ blocked, b ∈ names) →
    Global host representation lowering (scope ++ mask blocked environment) global
  /-- Every structure of the interpretation is represented under any extension and mask. -/
  structured : ∀ reference interpreted, interpretation.structure? reference = some interpreted →
    ∀ scope : Environment, ∀ blocked : List String,
      (∀ entry ∈ scope, entry.1 ∈ names) → (∀ b ∈ blocked, b ∈ names) →
      Structure host representation lowering (scope ++ mask blocked environment) reference
        interpreted
  /-- Every bundle of the interpretation is represented under any extension and mask. -/
  bundled : ∀ bundle ∈ interpretation.bundles, ∀ scope : Environment, ∀ blocked : List String,
    (∀ entry ∈ scope, entry.1 ∈ names) → (∀ b ∈ blocked, b ∈ names) →
      Bundle host lowering (scope ++ mask blocked environment) bundle.1 bundle.2

/-- Tells whether an expression keeps the meaning of a term under ambient environment
assumptions, where the binders of the term bind names of their own. -/
def Sound (lowering : Effect.TermContext) (term : Term) (expression : TypeScript.Expression) :
    Prop :=
  ∀ primitives globals names environment,
    term.primitives ⊆ primitives → term.globals ⊆ globals → term.boundNames ⊆ names →
    EnvAssumptions host representation lowering primitives globals names environment →
    ∀ context values,
      RepresentsContextOn host representation (fun name ↦ term.mentions name = true) environment
        context values →
      Effect.ownNames (context.map (·.1)) term →
      Keeps host representation environment context values term expression

/-- A monadic bind of {name}`Except` returns {name}`Except.ok` exactly where its first step does
and the rest returns it at the value of the first step. -/
theorem except_bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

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

/-- The expression that gives what a body gives returns, as the statements of a block, the value it
evaluates to. -/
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
        | host notClosure _ _ => exact absurd rfl (notClosure _ _ _)

/-- The rule of a primitive writes the body that it gives as the expression of the primitive. -/
theorem ruleBodyOf_eq {primitive : Primitive} {expressions : List TypeScript.Expression}
    {body : TypeScript.Body} (lowered : Effect.ruleBodyOf primitive expressions = .ok body) :
    ∃ expression, Writes primitive expressions expression ∧ body = .expression expression := by
  unfold Effect.ruleBodyOf at lowered
  cases ruled : Effect.rule primitive with
  | unavailable _ => simp only [ruled] at lowered; cases lowered
  | implemented template trust =>
    cases instantiated : template.instantiate expressions with
    | error failure => cases failure; simp only [ruled, instantiated] at lowered; cases lowered
    | ok expression =>
      simp only [ruled, instantiated, pure, Except.pure, Except.ok.injEq] at lowered
      exact ⟨expression, ⟨template, trust, ruled, instantiated⟩, lowered.symm⟩

/-- The body of an arrow function gives the value that the expression it takes evaluates to. -/
theorem evaluatesBody_of_evaluates {environment : Environment} {value : Value}
    {body : TypeScript.Body}
    (evaluated : Evaluates host environment (Effect.expressionOf body) value) :
    EvaluatesBody host environment body value := by
  cases body with
  | expression => exact .expression evaluated
  | block => exact .block (evaluatesStatements_of_evaluates host evaluated)

/-- The bodies of expressions are expressions. -/
theorem expressionsOf_map (expressions : List TypeScript.Expression) :
    Effect.expressionsOf (expressions.map .expression) = some expressions := by
  induction expressions <;> simp_all [Effect.expressionsOf]

/-- The combination of the bodies of expressions is the expression of the expressions. -/
theorem combine_map (expressions : List TypeScript.Expression)
    (expression : List TypeScript.Expression → TypeScript.Expression) :
    Effect.combine (expressions.map .expression) expression =
      .expression (expression expressions) := by
  simp [Effect.combine, expressionsOf_map]

/-- The application of a primitive to the bodies of expressions is what its rule writes. -/
theorem appliedOf_map (primitive : Primitive) (expressions : List TypeScript.Expression) :
    Effect.appliedOf primitive (expressions.map .expression) =
      Effect.ruleBodyOf primitive expressions := by
  simp [Effect.appliedOf, expressionsOf_map]

/-- The statements that run the return of an expression and then a continuation are those that
the continuation writes at the expression. -/
theorem andThen_expression (continuation : TypeScript.Expression → List TypeScript.Statement)
    (expression : TypeScript.Expression) :
    Effect.andThen continuation (Effect.statementsOf (.expression expression)) =
      continuation expression := by
  simp only [Effect.statementsOf, Effect.andThen]

/-- Tells whether a body that the lowering gives a term keeps its meaning: it is an expression in
the place of an expression, where {lit}`block` fails, every constant that its statements declare is
a name that the term binds, absent from every scope in which the binders of the term bind names of
their own, and the expression that gives what it gives keeps the meaning of the term. -/
def Lowers (lowering : Effect.TermContext) (block : Bool) (term : Term) (body : TypeScript.Body) :
    Prop :=
  (block = false → ∃ expression, body = .expression expression) ∧
    (∀ name ∈ declaredNames (Effect.statementsOf body), name ∈ term.boundNames ∧
      ∀ scope, Effect.ownNames scope term → name ∉ scope) ∧
    Sound host representation lowering term (Effect.expressionOf body)

end Translator.Certificate

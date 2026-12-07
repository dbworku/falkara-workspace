/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.Assumption
public import Translator.Target.Effect.Term

import Batteries.Tactic.SeqFocus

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
theory states. It proves as well that the component that the simplification of the core selects of
a whole built from its components, a field of a structure or of a pair that names its fields or an
element of a tuple, means what the projection means, so that its lowering keeps that meaning.

## Implementation Notes

Of the rewrites of the simplification, the module proves the selection of a component in general,
where every structure of the interpretation gives back the values of the fields of the structure it
builds, as Lean does by the eta rule of structures. The meaning of a term reads the type of each
subterm, and a rewrite may lose the type of a subterm, as of a function whose binders name none. A
rewrite inside a term and every other rewrite rest therefore on the certificate of every
declaration, which the kernel of Lean checks on the simplified body: the function applied at once,
the copy of a value, the binding that no term reads, the binding of projections, the choice between
one term twice, the projection that crosses a choice, and the inlined call of a function of the
theory, whose meaning is the value that the interpretation gives the function rather than its term.

The fragment covers a variable, a natural number below $`2^{53}`, a character, a string of fewer
than $`2^{32}` code points, a list of fewer than $`2^{32}` elements, an element of a pair, a field
of a structure, of a pair that names its fields, and of a record, a pair, one that names its fields
by two distinct names among them, an application of a function and of a morphism, a function by a
pattern without names of fields, the morphism that a function gives, a structure and a bundled
structure of distinct fields, a declaration of the theory, and a primitive, the natural number of a
rational literal as the argument of the literal alone, and the one value of the type of one value,
which the lowering writes as the literal {lit}`undefined`. It covers as well a positional
function of several parameters by patterns without names of fields and the call of a function with
all of its arguments at once, but for the one value of the type of one value alone, which the
lowering writes as a call without arguments, whose value the host may give apart from the call with
{lit}`undefined`, alongside the call without arguments of a declaration that takes type parameters
alone, which the module writes as a function without parameters and whose representation states the
call. In the place of the body of a function, it covers as well a binding, of a value in the place
of an expression, and a choice of which a branch binds a value, the choice between two blocks, which
evaluates the condition that the rule of the choice writes to the value of the branch that it
chooses, so it keeps the meaning that the assumption of the rule gives. In the place of an
expression it leaves both out, as the lowering writes their statements before the expression, in the
block around it, with the statements that follow in each block of a choice. The proofs take a block
as the call of an arrow function without parameters whose body is the block, which gives what the
block gives, though the lowering writes no such call. It leaves out a pattern that names its
fields, as the lowering writes it as a pattern of an object, which the model takes apart only on a
literal object. The meaning leaves out every other term, the integer of a rational literal outside
the literal among them, which means nothing there.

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

namespace Translator.Core

/-- Tells whether a pattern takes no pair apart by the names of its fields. -/
def Pattern.covered : Pattern → Bool
  | .name _ | .unit => true
  | .pair none first second => first.covered && second.covered
  | .pair (some _) _ _ => false

mutual

/-- Tells whether a term lies in the fragment that the certificate covers, in the place of the body
of a function where {lit}`block` holds, which takes a block, and in the place of an expression
otherwise. -/
def Term.covered : Term → (block : Bool) → Bool
  | .bound _, _ | .character _, _ | .unit, _ => true
  | .text value, _ => decide (value.toList.length < 2 ^ 32)
  | .number value, _ => decide (value < 2 ^ 53)
  | .array elements, _ => decide (elements.length < 2 ^ 32) && Term.coveredAll elements
  | .element term _, _ | .field term _, _ | .morphism term, _ => term.covered false
  | .pair none first second, _ | .applyMorphism first second, _ =>
    first.covered false && second.covered false
  | .bind _ value body, block => block && value.covered false && body.covered true
  | .pair (some (firstName, secondName)) first second, _ =>
    firstName != secondName && first.covered false && second.covered false
  | .lambda binders body _, _ => binders.all (·.pattern.covered) && body.covered true
  | .construct _ _ fields, _ => decide (fields.map (·.1)).Nodup && Term.coveredFields fields
  | .global _ arguments, _ => Term.coveredAll arguments
  | .call (.global _ []) [], _ => true
  | .call function (first :: rest), _ =>
    function.covered false && Term.coveredAll (first :: rest)
  | .primitive .booleanCond [condition, whenTrue, whenFalse], block =>
    condition.covered false && whenTrue.covered block && whenFalse.covered block
  | .primitive .rationalLiteral [.natural _], _ => true
  | .primitive .rationalLiteral _, _ => false
  | .primitive _ arguments, _ => Term.coveredAll arguments
  | _, _ => false

/-- Tells whether every term of a list lies in the fragment that the certificate covers. -/
def Term.coveredAll : List Term → Bool
  | [] => true
  | term :: rest => term.covered false && Term.coveredAll rest

/-- Tells whether the value of every field lies in the fragment that the certificate covers. -/
def Term.coveredFields : List (String × Term) → Bool
  | [] => true
  | (_, term) :: rest => term.covered false && Term.coveredFields rest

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
  | .bound _ | .sample _ | .natural _ | .number _ | .numeral .. | .character _ | .text _ | .unit =>
    []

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
  | .bound _ | .sample _ | .natural _ | .number _ | .numeral .. | .character _ | .text _ | .unit =>
    []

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
    (binders.flatMap fun binder ↦ binder.pattern.names) ++ body.boundNames
  | .bind name value body => name :: (value.boundNames ++ body.boundNames)
  | .construct _ _ fields => Term.boundNamesFields fields
  | .bound _ | .sample _ | .natural _ | .number _ | .numeral .. | .character _ | .text _ | .unit =>
    []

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
    ((interpretation.structures.map (·.1) ++ interpretation.bundles.map (·.1)).filter
      inModule).flatMap Reference.constructorNames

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

/-- The expression that gives what a body gives: the expression itself, or the call of an arrow
function without parameters whose body is the block. The proofs alone take the call, as the
lowering writes none. -/
def expressionOf : TypeScript.Body → TypeScript.Expression
  | .expression expression => expression
  | .block statements => .call (.parenthesized (.arrow [] [] .inline none (.block statements))) []

/-- The expression that gives what a body gives returns, as the statements of a block, the value it
evaluates to. -/
theorem evaluatesStatements_of_evaluates {environment : Environment} {value : Value} :
    ∀ {body : TypeScript.Body}, Evaluates host environment (expressionOf body) value →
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
    (evaluated : Evaluates host environment (expressionOf body) value) :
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
    Sound host representation lowering term (expressionOf body)

/-- An expression that keeps the meaning of a term is a body that keeps it in every place. -/
theorem lowers_expression {lowering : Effect.TermContext} {block : Bool} {term : Term}
    {expression : TypeScript.Expression}
    (sound : Sound host representation lowering term expression) :
    Lowers host representation lowering block term (.expression expression) :=
  ⟨fun _ ↦ ⟨_, rfl⟩, fun _ declared ↦ (nomatch declared), sound⟩

/-- A body that keeps the meaning of a term in the place of an expression is an expression that
keeps it. -/
theorem expression_of_lowers {lowering : Effect.TermContext} {term : Term} {body : TypeScript.Body}
    (lowers : Lowers host representation lowering false term body) :
    ∃ expression, body = .expression expression ∧
      Sound host representation lowering term expression := by
  obtain ⟨shape, -, sound⟩ := lowers
  obtain ⟨expression, rfl⟩ := shape rfl
  exact ⟨expression, rfl, sound⟩

/-- Weakening the variable predicate preserves {name}`RepresentsContextOn`. -/
theorem representsContextOn_mono {p q : String → Prop} {environment : Environment}
    {context : Context} {values : context.Denotation interpretation.types}
    (sub : ∀ name, q name → p name)
    (represented : RepresentsContextOn host representation p environment context values) :
    RepresentsContextOn host representation q environment context values :=
  fun name type value needed ↦ represented name type value (sub name needed)

/-- Every environment represents the context without variables. -/
theorem representsContext_nil {environment : Environment} :
    RepresentsContext host representation environment [] () :=
  fun _ _ _ _ looked ↦ by cases looked

/-- An environment that binds a name to a value that represents a value represents the context
that binds the name to the value after a context that the environment represents. -/
theorem representsContext_cons {needed : String → Prop} {environment : Environment}
    {context : Context} {values : context.Denotation interpretation.types} {name : String}
    {type : SemanticType} {value : Value} {x : type.Denotation interpretation.types}
    (represented : RepresentsContextOn host representation needed environment context values)
    (represents : Represents host representation type value x) :
    RepresentsContextOn host representation needed ((name, value) :: environment)
      ((name, type) :: context) (x, values) := by
  intro found foundType get hNeeded looked
  by_cases same : name = found
  · subst same
    simp only [Context.lookup?, ite_true, Option.some.injEq] at looked
    cases looked; exact ⟨value, by simp, represents⟩
  · simp only [Context.lookup?, same, ite_false, Option.map_eq_some_iff] at looked
    obtain ⟨⟨innerType, inner⟩, innerLooked, equal⟩ := looked
    cases equal
    obtain ⟨bound, boundLooked, boundRepresents⟩ :=
      represented found innerType inner hNeeded innerLooked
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

/-- Masking no names leaves an environment unchanged. -/
theorem mask_nil (environment : Environment) : mask [] environment = environment := by
  simp [mask]

/-- Masking an appended environment masks both parts. -/
private theorem mask_append (blocked : List String) (first second : Environment) :
    mask blocked (first ++ second) = mask blocked first ++ mask blocked second :=
  List.filter_append first second

/-- Masking twice masks the union of both name lists. -/
private theorem mask_mask (first second : List String) (environment : Environment) :
    mask first (mask second environment) = mask (first ++ second) environment := by
  simp only [mask, List.filter_filter]
  congr 1; funext entry; simp

/-- Looking up a name outside a dead-zone mask agrees with looking it up in the unmasked
environment. -/
theorem lookup_mask_of_absent {blocked : List String} {name : String} (absent : name ∉ blocked) :
    ∀ {environment : Environment}, (mask blocked environment).lookup name = environment.lookup name
  | [] => rfl
  | (key, value) :: rest => by
    simp only [mask, List.filter_cons]
    by_cases h : key ∈ blocked
    · have hne : (name == key) = false := beq_eq_false_iff_ne.mpr fun same ↦ absent (same ▸ h)
      simp only [List.contains_iff_mem.mpr h, Bool.not_true, List.lookup, hne]
      exact lookup_mask_of_absent absent
    · have hc : blocked.contains key = false :=
        Bool.eq_false_iff.mpr fun hm ↦ h (List.contains_iff_mem.mp hm)
      simp only [hc, Bool.not_false, ↓reduceIte, List.lookup]
      split <;> [rfl; exact lookup_mask_of_absent absent]

/-- Masking names absent from a context preserves {name}`RepresentsContextOn`. -/
theorem representsContext_mask {needed : String → Prop} {environment : Environment}
    {context : Context} {values : context.Denotation interpretation.types} {blocked : List String}
    (represented : RepresentsContextOn host representation needed environment context values)
    (disjoint : ∀ name ∈ blocked, name ∉ context.map (·.1)) :
    RepresentsContextOn host representation needed (mask blocked environment) context values := by
  intro name type get hNeeded looked
  have inCtx : name ∈ context.map (·.1) := by
    clear represented disjoint values hNeeded
    induction context with
    | nil => cases looked
    | cons head tail ih =>
      obtain ⟨bound, _⟩ := head
      by_cases same : bound = name
      · subst same; exact List.mem_cons_self
      · simp only [Context.lookup?, same, ite_false, Option.map_eq_some_iff] at looked
        obtain ⟨⟨_, inner⟩, innerLooked, equal⟩ := looked
        cases equal; exact List.mem_cons_of_mem _ (ih inner innerLooked)
  obtain ⟨bound, boundLooked, boundRep⟩ := represented name type get hNeeded looked
  exact ⟨bound, (lookup_mask_of_absent fun h ↦ disjoint name h inCtx).trans boundLooked, boundRep⟩

/-- Extending an environment by bindings whose names lie in {lit}`names` preserves its ambient
assumptions. -/
theorem EnvAssumptions.extend {lowering primitives globals names environment}
    (env : EnvAssumptions host representation lowering primitives globals names environment)
    {extra : Environment} (inNames : ∀ entry ∈ extra, entry.1 ∈ names) :
    EnvAssumptions host representation lowering primitives globals names (extra ++ environment) :=
  let join := fun (scope : Environment) (blocked : List String)
      (inside : ∀ e ∈ scope, e.1 ∈ names) entry member ↦
    (List.mem_append.mp member).elim (inside entry)
      fun hm ↦ inNames entry (List.mem_of_mem_filter hm)
  ⟨env.assumed,
    fun g m s b hs hb ↦ by
      rw [mask_append, ← List.append_assoc]; exact env.named g m _ b (join s b hs) hb,
    fun r i f s b hs hb ↦ by
      rw [mask_append, ← List.append_assoc]; exact env.structured r i f _ b (join s b hs) hb,
    fun r m s b hs hb ↦ by
      rw [mask_append, ← List.append_assoc]; exact env.bundled r m _ b (join s b hs) hb⟩

/-- Masking names in {lit}`names` preserves ambient assumptions. -/
theorem EnvAssumptions.maskEnv {lowering primitives globals names environment}
    (env : EnvAssumptions host representation lowering primitives globals names environment)
    {blocked : List String} (inNames : ∀ b ∈ blocked, b ∈ names) :
    EnvAssumptions host representation lowering primitives globals names
      (mask blocked environment) :=
  let join := fun (b : List String) (hb : ∀ x ∈ b, x ∈ names) x mx ↦
    (List.mem_append.mp mx).elim (hb x) (inNames x)
  ⟨env.assumed,
    fun g m s b hs hb ↦ by simpa [mask_mask] using env.named g m s _ hs (join b hb),
    fun r i f s b hs hb ↦ by simpa [mask_mask] using env.structured r i f s _ hs (join b hb),
    fun r m s b hs hb ↦ by simpa [mask_mask] using env.bundled r m s _ hs (join b hb)⟩

/-- A pattern without names of fields binds a value that represents a value to names whose
environment, after one that represents a context, represents the context that the pattern
extends it to, at the values that the pattern binds. -/
theorem bind?_of_extend? {needed : String → Prop} :
    ∀ {pattern : Pattern} {binding : TypeScript.Binding} {type : SemanticType} {context : Context}
      {extended : Context}
      {bindValues : type.Denotation interpretation.types × context.Denotation interpretation.types →
        extended.Denotation interpretation.types}
      {environment : Environment} {value : Value} {x : type.Denotation interpretation.types}
      {values : context.Denotation interpretation.types},
    pattern.covered → Effect.bindingOf pattern = .ok binding →
    pattern.extend? interpretation.types type context = some ⟨extended, bindValues⟩ →
    Represents host representation type value x →
    RepresentsContextOn host representation needed environment context values →
    ∃ bound, bind? binding value = some bound ∧
      (∀ entry ∈ bound, entry.1 ∈ pattern.names) ∧
      RepresentsContextOn host representation needed (bound ++ environment) extended
        (bindValues (x, values))
  | .name name, _, _, _, _, _, _, _, _, _, _, bound, extended, represents, represented => by
    simp only [Effect.bindingOf, pure, Except.pure, Except.ok.injEq] at bound
    subst bound
    simp only [Pattern.extend?, Option.some.injEq] at extended
    cases extended
    exact ⟨[(name, _)], rfl, by simp [Pattern.names],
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
        simp only [Pattern.names, List.mem_append] at member ⊢
        exact member.elim (fun named ↦ .inr (secondNamed entry named))
          (fun named ↦ .inl (firstNamed entry named))
    | _ => nomatch extended
  | .pair (some _) _ _, _, _, _, _, _, _, _, _, _, covered, _, _, _, _ => by
    simp [Pattern.covered] at covered

/-- The expressions of the terms of a list that keep their meanings, given ambient environment
assumptions, keep them in an environment that represents a context. -/
theorem forall₂_keeps_of_forall₂_sound
    {lowering primitives globals names environment context values}
    (env : EnvAssumptions host representation lowering primitives globals names environment) :
    ∀ {terms : List Term} {expressions : List TypeScript.Expression},
    RepresentsContextOn host representation (fun n ↦ Term.mentionsAll n terms = true)
      environment context values →
    List.Forall₂ (Sound host representation lowering) terms expressions →
    Term.primitivesAll terms ⊆ primitives → Term.globalsAll terms ⊆ globals →
    Term.boundNamesAll terms ⊆ names →
    Effect.ownNamesAll (context.map (·.1)) terms →
    List.Forall₂ (Keeps host representation environment context values) terms expressions
  | [], [], _, .nil, _, _, _, _ => .nil
  | _ :: _, _ :: _, represented, .cons sound sounds, primitivesSub, globalsSub, namesSub, own => by
    simp only [Term.primitivesAll, Term.globalsAll, Term.boundNamesAll, List.append_subset]
      at primitivesSub globalsSub namesSub
    simp only [Effect.ownNamesAll, Bool.and_eq_true] at own
    exact .cons (sound _ _ _ _ primitivesSub.1 globalsSub.1 namesSub.1 env _ _
        (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentionsAll, h])
          represented) own.1)
      (forall₂_keeps_of_forall₂_sound env
        (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentionsAll, h])
          represented)
        sounds primitivesSub.2 globalsSub.2 namesSub.2 own.2)

/-- The values of the fields of a structure whose expressions keep their meanings keep them in an
environment that represents a context. -/
theorem forall₂_keeps_of_forall₂_sound_fields
    {lowering primitives globals names environment context values}
    (env : EnvAssumptions host representation lowering primitives globals names environment) :
    ∀ {fields : List (String × Term)} {properties : List TypeScript.Property},
    RepresentsContextOn host representation (fun n ↦ Term.mentionsFields n fields = true)
      environment context values →
    List.Forall₂ (fun field property ↦ ∃ expression, property = .mk none field.1 expression ∧
      Sound host representation lowering field.2 expression) fields properties →
    Term.primitivesFields fields ⊆ primitives → Term.globalsFields fields ⊆ globals →
    Term.boundNamesFields fields ⊆ names →
    Effect.ownNamesFields (context.map (·.1)) fields →
    List.Forall₂ (fun field property ↦ ∃ expression, property = .mk none field.1 expression ∧
      Keeps host representation environment context values field.2 expression) fields properties
  | [], [], _, .nil, _, _, _, _ => .nil
  | _ :: _, _ :: _, represented, .cons ⟨expression, equal, sound⟩ sounds, primitivesSub, globalsSub,
    namesSub, own => by
    simp only [Term.primitivesFields, Term.globalsFields, Term.boundNamesFields,
      List.append_subset] at primitivesSub globalsSub namesSub
    simp only [Effect.ownNamesFields, Bool.and_eq_true] at own
    exact .cons ⟨expression, equal,
        sound _ _ _ _ primitivesSub.1 globalsSub.1 namesSub.1 env _ _
          (representsContextOn_mono host representation
            (fun _ h ↦ by simp [Term.mentionsFields, h]) represented) own.1⟩
      (forall₂_keeps_of_forall₂_sound_fields env
        (representsContextOn_mono host representation
          (fun _ h ↦ by simp [Term.mentionsFields, h]) represented)
        sounds primitivesSub.2 globalsSub.2 namesSub.2 own.2)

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

/-- Expressions that evaluate to values are as many as the values. -/
theorem length_eq_of_evaluatesAll {environment : Environment} :
    ∀ {expressions : List TypeScript.Expression} {values : List Value},
    EvaluatesAll host environment expressions values → expressions.length = values.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ rest => congrArg (· + 1) (length_eq_of_evaluatesAll rest)

/-- The expressions that keep the meanings of the arguments of a function evaluate to values
with which a function that represents the function, called after arguments it has, gives a value
that represents the value of the function at the meanings of the arguments. -/
theorem calls_of_denoteApplied {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types} {function : Value} {trailing : Bool} :
    ∀ {terms : List Term} {expressions : List TypeScript.Expression}
      {domains : SemanticTypes} {codomain : SemanticType}
      {functionMeaning : context.Denotation interpretation.types →
        domains.Denotation interpretation.types (codomain.Denotation interpretation.types)}
      {meaning} {accumulated : List Value},
    List.Forall₂ (Keeps host representation environment context values) terms expressions →
    Term.denoteApplied interpretation context terms domains codomain functionMeaning =
      some meaning →
    RepresentsFunction host representation domains trailing function accumulated codomain
      (Represents host representation codomain) (functionMeaning values) →
    ∃ arguments, EvaluatesAll host environment expressions arguments ∧ ∀ this,
      ∃ result, Calls host function this (accumulated ++ arguments) result ∧
        Represents host representation codomain result (meaning values)
  | [], [], .nil, _, _, _, _, .nil, denoted, call => by
    cases denoted
    exact ⟨[], .nil, fun this ↦ by simpa using call this [] (.inr rfl)⟩
  | _ :: _, _ :: _, .cons domain restDomains, _, functionMeaning, _, accumulated,
    .cons keeps keepsRest, denoted, call => by
    obtain ⟨argumentMeaning, argumentDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨argument, evaluated, represents⟩ := keeps domain argumentMeaning argumentDenoted
    obtain ⟨arguments, evaluatedAll, calls⟩ :=
      calls_of_denoteApplied keepsRest denoted (call argument _ represents)
    exact ⟨argument :: arguments, .cons evaluated evaluatedAll,
      by simpa [List.append_assoc] using calls⟩
  | [], [], .cons _ _, _, _, _, _, _, denoted, _
  | _ :: _, _ :: _, .nil, _, _, _, _, _, denoted, _ => by cases denoted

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
    split at denoted <;> [skip; cases denoted]
    rename_i same; subst same
    obtain ⟨firstMeaning, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨restMeaning, restDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    obtain ⟨value, evaluated, represents⟩ := keeps type firstMeaning firstDenoted
    obtain ⟨rest, evaluatedRest, representsRest⟩ :=
      evaluatesProperties_of_denoteFields keepsRest restDenoted
    exact ⟨(name, value) :: rest, .cons evaluated evaluatedRest, rfl, represents, representsRest⟩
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
      obtain ⟨_, _⟩ := names
      obtain ⟨_, _, firstHeld, secondHeld, firstRep, secondRep⟩ := represents
      simp only [SemanticType.field?] at looked
      split at looked
      · rename_i same; subst same; cases looked; exact ⟨_, firstHeld, firstRep⟩
      · split at looked <;> [skip; cases looked]
        rename_i same; subst same; cases looked; exact ⟨_, secondHeld, secondRep⟩
  | recordCons _ _ _ =>
    obtain ⟨⟨_, held, fieldRep⟩, restRep⟩ := represents
    simp only [SemanticType.field?] at looked
    split at looked
    · rename_i same; subst same; cases looked; exact ⟨_, held, fieldRep⟩
    · obtain ⟨⟨_, _⟩, innerLooked, equal⟩ := Option.map_eq_some_iff.mp looked
      cases equal; exact property_of_field? innerLooked restRep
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
      split at denoted <;> [skip; cases denoted]
      rename_i same; subst same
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
    | _ => cases denoted

/-- A context of lowering without readers is itself with its readers filtered. -/
theorem filter_readers {lowering : Effect.TermContext} (readers : lowering.readers = [])
    (keep : String × TypeScript.Expression → Bool) :
    { lowering with readers := lowering.readers.filter keep } = lowering := by
  cases lowering; cases readers; rfl

/-- A list of arguments satisfying {name}`Effect.unitAlone` is {lit}`[.unit]`. -/
private theorem eq_unit_of_unitAlone {terms : List Term} (h : Effect.unitAlone terms = true) :
    terms = [.unit] := by
  cases terms with
  | nil => cases h
  | cons t rest =>
    cases rest with
    | cons _ _ => exact absurd h (by simp [Effect.unitAlone])
    | nil => cases t <;> first | rfl | exact absurd h (by simp [Effect.unitAlone])

/-- The lowering of a declaration of the theory applied to arguments calls the expression of the
declaration with the expressions of the arguments, where it has arguments, or with none where the
argument is the one value of the type of one value alone. -/
theorem lowerBody_global {lowering : Effect.TermContext} {reference : Reference}
    {terms : List Term} {body : TypeScript.Body}
    (lowered : Effect.lowerBody lowering (.global reference terms) = .ok body) :
    ∃ expression,
      Effect.lowerBody lowering (.global reference []) = .ok (.expression expression) ∧
      ((terms = [.unit] ∧ body = .expression (.call expression [])) ∨
        (terms ≠ [.unit] ∧ ∃ bodies, Effect.lowerTerms lowering terms = .ok bodies ∧
          body = Effect.combine bodies fun expressions ↦
            if bodies.isEmpty then expression else .call expression expressions)) := by
  have empty : Effect.lowerBody lowering (.global reference []) = .ok (.expression
      (Effect.memberOf lowering reference (if lowering.functions.contains (reference.module,
          Effect.valueNameOf (Effect.functionReferenceOf lowering.monad reference)) then
        Effect.valueNameOf (Effect.functionReferenceOf lowering.monad reference)
      else Effect.valueNameOf reference))) := by
    simp [Effect.lowerBody, Effect.unitAlone, Effect.lowerTerms, Effect.combine,
      Effect.expressionsOf, bind, Except.bind, pure, Except.pure]
  simp only [Effect.lowerBody] at lowered
  by_cases hUnit : Effect.unitAlone terms
  · obtain rfl := eq_unit_of_unitAlone hUnit
    simp only [Effect.unitAlone, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at lowered
    exact ⟨_, empty, .inl ⟨rfl, lowered.symm⟩⟩
  · simp only [hUnit, Bool.false_eq_true, ↓reduceIte] at lowered
    obtain ⟨bodies, loweredTerms, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered
    exact ⟨_, empty, .inr ⟨fun h ↦ hUnit (by simp [h, Effect.unitAlone]), bodies, loweredTerms,
      lowered.symm⟩⟩

/-- The lowering of a structure gives the call of a constructor on the object of the expressions of
its fields, the constructor that the lowering of the structure without fields calls. -/
theorem lowerBody_construct {lowering : Effect.TermContext} {reference : Reference}
    {carrier : Option TypeTerm} {fields : List (String × Term)} {body : TypeScript.Body}
    (lowered : Effect.lowerBody lowering (.construct reference carrier fields) = .ok body) :
    ∃ bodies constructor, Effect.lowerFields lowering fields = .ok bodies ∧
      Effect.lowerBody lowering (.construct reference none []) =
        .ok (.expression (.call constructor [.object []])) ∧
      body = Effect.combine bodies fun expressions ↦
        .call constructor
          [.object (List.zipWith (.mk none) (fields.map (·.1)) expressions)] := by
  simp only [Effect.lowerBody] at lowered
  obtain ⟨bodies, loweredFields, lowered⟩ := except_bind_eq_ok lowered
  simp only [pure, Except.pure, Except.ok.injEq] at lowered
  exact ⟨bodies, _, loweredFields, by
    simp [Effect.lowerBody, Effect.lowerFields, Effect.combine, Effect.expressionsOf, bind,
      Except.bind, pure, Except.pure], lowered.symm⟩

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
  | [], [], _, .nil, _, _, _, .nil, denoted, computes, writes => by
    cases denoted; exact computes expression (by simpa using writes)
  | _ :: _, _ :: _, _, .cons domain _, _, _, _, .cons keep restKeeps, denoted, computes,
    writes => by
    obtain ⟨argumentMeaning, argumentDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    exact computes_of_denoteApplied restKeeps denoted
      (computes _ _ (keep domain argumentMeaning argumentDenoted))
      (by simpa [List.append_assoc] using writes)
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
  obtain ⟨inferred, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  obtain ⟨⟨domains, operation⟩, signed, denoted⟩ := Option.bind_eq_some_iff.mp denoted
  exact computes_of_denoteApplied host representation keeps denoted
    (assumed inferred type domains operation signed environment) writes

/-- The lowering of the binders of a function succeeds only where every pattern lowers to the
binding of its parameter. -/
theorem lowerBinders_eq {typeContext : Effect.Context} :
    ∀ {binders : List Binder} {parameters : List TypeScript.Parameter},
    Effect.lowerBinders typeContext binders = .ok parameters →
    List.Forall₂ (fun binder parameter ↦ ∃ binding type,
      Effect.bindingOf binder.pattern = .ok binding ∧ parameter = .mk binding type) binders
      parameters
  | [], _, lowered => by
    simp only [Effect.lowerBinders, pure, Except.pure, Except.ok.injEq] at lowered
    subst lowered; exact .nil
  | binder :: rest, _, lowered => by
    simp only [Effect.lowerBinders] at lowered
    split at lowered
    · cases lowered
    obtain ⟨binding, bound, lowered⟩ := except_bind_eq_ok lowered
    obtain ⟨parameters, loweredRest, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    exact .cons ⟨binding, _, bound, rfl⟩ (lowerBinders_eq loweredRest)

/-- The lowering of a function without readers lowers its binders (or takes no parameter for a
single binder of the one value of the type of one value) and gives an arrow function whose body
gives what the expression of the lowered body evaluates to. -/
theorem lowerBody_lambda {lowering : Effect.TermContext} (readers : lowering.readers = [])
    {binders : List Binder} {term : Term} {resultType : Option TypeTerm} {result : TypeScript.Body}
    (lowered : Effect.lowerBody lowering (.lambda binders term resultType) = .ok result) :
    ∃ parameters inner arrowBody returnType,
      ((∃ annotation, binders = [⟨.unit, annotation⟩] ∧ parameters = []) ∨
        List.Forall₂ (fun binder parameter ↦ ∃ binding type,
          Effect.bindingOf binder.pattern = .ok binding ∧ parameter = .mk binding type)
          binders parameters) ∧
      Effect.lowerBody lowering term = .ok inner ∧
      result = .expression (.arrow [] parameters .inline returnType arrowBody) ∧
      (∀ environment value, Evaluates host environment (expressionOf inner) value →
        EvaluatesBody host environment arrowBody value) := by
  simp only [Effect.lowerBody, filter_readers readers] at lowered
  split at lowered
  · simp only [pure, Except.pure, bind, Except.bind] at lowered
    obtain ⟨inner, loweredTerm, lowered⟩ := except_bind_eq_ok lowered
    simp only [Except.ok.injEq] at lowered; subst lowered
    exact ⟨[], inner, _, _, .inl ⟨_, rfl, rfl⟩, loweredTerm, rfl,
      fun _ _ ↦ evaluatesBody_of_evaluates host⟩
  · obtain ⟨parameters, loweredBinders, lowered⟩ := except_bind_eq_ok lowered
    obtain ⟨inner, loweredTerm, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    exact ⟨parameters, inner, _, _, .inr (lowerBinders_eq loweredBinders), loweredTerm, rfl,
      fun _ _ ↦ evaluatesBody_of_evaluates host⟩

mutual

/-- A larger scope imposes a stronger {name}`Effect.ownNames` condition. -/
theorem ownNames_mono : ∀ {term : Term} {s₁ s₂ : List String},
    s₁ ⊆ s₂ → Effect.ownNames s₂ term → Effect.ownNames s₁ term
  | .bound _, _, _, _, _ | .sample _, _, _, _, _ | .natural _, _, _, _, _ | .number _, _, _, _, _
  | .character _, _, _, _, _ | .text _, _, _, _, _ | .unit, _, _, _, _
  | .numeral .., _, _, _, _ => rfl
  | .array ts, _, _, sub, h | .global _ ts, _, _, sub, h | .primitive _ ts, _, _, sub, h =>
    ownNamesAll_mono sub h
  | .element t _, _, _, sub, h => ownNames_mono (term := t) sub h
  | .field t _, _, _, sub, h => ownNames_mono (term := t) sub h
  | .morphism t, _, _, sub, h => ownNames_mono (term := t) sub h
  | .functorMap _ t, _, _, sub, h => ownNames_mono (term := t) sub h
  | .pair _ a b, _, _, sub, h | .applyMorphism a b, _, _, sub, h => by
    simp only [Effect.ownNames, Bool.and_eq_true] at h ⊢
    exact ⟨ownNames_mono sub h.1, ownNames_mono sub h.2⟩
  | .call f args, _, _, sub, h => by
    simp only [Effect.ownNames, Bool.and_eq_true] at h ⊢
    exact ⟨ownNames_mono sub h.1, ownNamesAll_mono sub h.2⟩
  | .lambda binders body _, _, _, sub, h => by
    simp only [Effect.ownNames, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ownNames_mono (fun x hx ↦ (List.mem_append.mp hx).elim
      (List.mem_append_left _) (fun m ↦ List.mem_append_right _ (sub m))) h.2⟩
  | .bind name value body, _, _, sub, h => by
    simp only [Effect.ownNames, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h ⊢
    exact ⟨⟨fun m ↦ h.1.1 (sub m), ownNames_mono sub h.1.2⟩,
      ownNames_mono (List.cons_subset_cons name sub) h.2⟩
  | .construct _ _ fields, _, _, sub, h => ownNamesFields_mono sub h

/-- A larger scope imposes a stronger {name}`Effect.ownNamesAll` condition. -/
theorem ownNamesAll_mono : ∀ {terms : List Term} {s₁ s₂ : List String},
    s₁ ⊆ s₂ → Effect.ownNamesAll s₂ terms → Effect.ownNamesAll s₁ terms
  | [], _, _, _, _ => rfl
  | _ :: _, _, _, sub, h => by
    simp only [Effect.ownNamesAll, Bool.and_eq_true] at h ⊢
    exact ⟨ownNames_mono sub h.1, ownNamesAll_mono sub h.2⟩

/-- A larger scope imposes a stronger {name}`Effect.ownNamesFields` condition. -/
theorem ownNamesFields_mono : ∀ {fields : List (String × Term)} {s₁ s₂ : List String},
    s₁ ⊆ s₂ → Effect.ownNamesFields s₂ fields → Effect.ownNamesFields s₁ fields
  | [], _, _, _, _ => rfl
  | (_, _) :: _, _, _, sub, h => by
    simp only [Effect.ownNamesFields, Bool.and_eq_true] at h ⊢
    exact ⟨ownNames_mono sub h.1, ownNamesFields_mono sub h.2⟩
end

/-- Every name bound by {name}`Pattern.extend?` lies in {name}`Pattern.names` or the original
context. -/
private theorem extend?_names_subset {types : Types} :
    ∀ {pattern : Pattern} {type : SemanticType} {context extended : Context} {f},
    pattern.extend? types type context = some ⟨extended, f⟩ →
    ∀ x ∈ extended.map (·.1), x ∈ pattern.names ∨ x ∈ context.map (·.1)
  | .name bound, _, _, _, _, h, x, hx => by
    simp only [Pattern.extend?, Option.some.injEq] at h; cases h
    simpa [Pattern.names] using hx
  | .pair fields first second, type, context, _, _, h, x, hx => by
    cases type with
    | product tf ft st =>
      simp only [Pattern.extend?, bind, Option.bind] at h
      split at h <;> [skip; cases h]
      cases hf : first.extend? types ft context with
      | none => simp [hf] at h
      | some inner =>
        simp only [hf] at h
        cases hs : second.extend? types st inner.1 with
        | none => simp [hs] at h
        | some outer =>
          simp only [hs, pure, Option.some.injEq] at h; cases h
          rcases extend?_names_subset hs x hx with h2 | hi
          · exact .inl (List.mem_append_right _ h2)
          · exact (extend?_names_subset hf x hi).imp (List.mem_append_left _) id
    | _ => cases h
  | .unit, type, _, _, _, h, _, hx => by
    cases type <;> cases h
    exact .inr hx

/-- A closure whose parameters lower from binders of a function represents the denotation of those
binders over a sound body, after any prefix of parameters already bound. -/
theorem representsFunction_of_binders {lowering : Effect.TermContext}
    {primitives : List Primitive} {globals : List (Reference × Option ℕ)} {names : List String}
    {captured : Environment} {allParameters : List TypeScript.Parameter}
    {arrowBody : TypeScript.Body} {term : Term} {inner : TypeScript.Body}
    (sound : Sound host representation lowering term (expressionOf inner))
    (evaluatesBody : ∀ environment value,
      Evaluates host environment (expressionOf inner) value →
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
      RepresentsContextOn host representation (fun n ↦ term.mentions n = true)
        (prefixBound ++ captured) context values →
      Effect.ownNames ((binders.flatMap fun b ↦ b.pattern.names) ++ context.map (·.1))
        term →
      binders.all (·.pattern.covered) →
      (binders.flatMap fun binder ↦ binder.pattern.names) ⊆ names →
      List.Forall₂ (fun binder parameter ↦ ∃ binding type,
        Effect.bindingOf binder.pattern = .ok binding ∧ parameter = .mk binding type)
        binders remainingParameters →
      denoteBinders interpretation.types
        (fun extended codomain ↦ Term.denote interpretation extended term codomain) context
        binders domains codomain = some meaning →
      RepresentsFunction host representation domains true (.closure captured allParameters
        arrowBody) prefixArgs codomain (Represents host representation codomain) (meaning values)
  | [], [], prefixArgs, prefixBound, context, values, .nil, codomain, meaning, bindsPrefix,
    prefixNamed, represented, own, _, _, .nil, denoted => by
    intro this extra _
    obtain ⟨result, evaluated, represents⟩ := sound _ _ _ _ primitivesSub globalsSub bodyNamesSub
      (env.extend host representation prefixNamed) context values represented
      (by simpa using own) _ _ denoted
    refine ⟨result, .closure ?_ (evaluatesBody _ _ evaluated), represents⟩
    rw [bindsPrefix extra]; simp [bindParameters?]
  | binder :: rest, _ :: restParameters, prefixArgs, prefixBound, context, values,
    .cons domain restDomains, codomain, meaning, bindsPrefix, prefixNamed, represented, own,
    covered, bindersNamesSub, .cons ⟨binding, type, bound, paramEq⟩ restLowered, denoted => by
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
    split at denoted <;> [skip; cases denoted]
    obtain ⟨⟨extended, bindValues⟩, extendedFound, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨restMeaning, restDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    intro argument x argumentRepresents
    obtain ⟨boundEnvironment, binds, boundNamed, extendedRepresented⟩ :=
      bind?_of_extend? host representation covered.1 bound extendedFound argumentRepresents
        represented
    have ownNext : Effect.ownNames
        ((rest.flatMap fun b ↦ b.pattern.names) ++ extended.map (·.1)) term :=
      ownNames_mono (fun y hy ↦ by
        simp only [List.flatMap_cons, List.mem_append] at hy ⊢
        rcases hy with hr | he
        · exact .inl (.inr hr)
        · rcases extend?_names_subset extendedFound y he with hb | hc
          · exact .inl (.inl hb)
          · exact .inr hc) own
    refine representsFunction_of_binders sound evaluatesBody primitivesSub globalsSub
      bodyNamesSub env (prefixArgs := prefixArgs ++ [argument])
      (prefixBound := boundEnvironment ++ prefixBound) ?_ ?_
      (by simpa [List.append_assoc] using extendedRepresented) ownNext
      covered.2 bindersNamesSub.2 restLowered restDenoted
    · intro trailing
      rw [List.append_assoc, List.singleton_append, bindsPrefix (argument :: trailing),
        bindParameters?_cons_of_bind? binds]
      cases bindParameters? restParameters trailing <;> simp [List.append_assoc]
    · intro entry member
      exact (List.mem_append.mp member).elim (fun h ↦ bindersNamesSub.1 (boundNamed entry h))
        (prefixNamed entry)
  | [], [], _, _, _, _, .cons _ _, _, _, _, _, _, _, _, _, _, denoted
  | _ :: _, _ :: _, _, _, _, _, .nil, _, _, _, _, _, _, _, _, _, denoted => by cases denoted
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, _, _, _, shape, _
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, _, _, shape, _ => by cases shape

/-- The lowering of a list of terms lowers its first term and then the rest. -/
theorem lowerTerms_cons {lowering : Effect.TermContext} {term : Term} {rest : List Term}
    {bodies : List TypeScript.Body}
    (lowered : Effect.lowerTerms lowering (term :: rest) = .ok bodies) :
    ∃ body others, Effect.lowerBody lowering term = .ok body ∧
      Effect.lowerTerms lowering rest = .ok others ∧ bodies = body :: others := by
  simp only [Effect.lowerTerms] at lowered
  obtain ⟨body, loweredTerm, lowered⟩ := except_bind_eq_ok lowered
  obtain ⟨others, loweredRest, lowered⟩ := except_bind_eq_ok lowered
  simp only [pure, Except.pure, Except.ok.injEq] at lowered
  exact ⟨body, others, loweredTerm, loweredRest, lowered.symm⟩

/-- Applying a function to {name}`Term.unit` alone means it takes {name}`SemanticType.unit` alone
and evaluates to its value at {lit}`()`. -/
private theorem denoteApplied_unit_eq {context : Context} {domains : SemanticTypes}
    {codomain : SemanticType}
    {f : context.Denotation interpretation.types →
      domains.Denotation interpretation.types (codomain.Denotation interpretation.types)}
    {meaning : context.Denotation interpretation.types → codomain.Denotation interpretation.types}
    (denoted : Term.denoteApplied interpretation context [.unit] domains codomain f =
      some meaning) :
    ∃ h : domains = .cons .unit .nil,
      meaning = fun values ↦ (h ▸ f values) () := by
  cases domains with
  | nil => cases denoted
  | cons domain rest =>
    cases rest with
    | cons _ _ => obtain ⟨_, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
    | nil =>
      obtain ⟨_, uDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
      cases domain <;> cases uDenoted; exact ⟨rfl, rfl⟩

mutual

/-- The body that the lowering without readers gives a covered term keeps the meaning of the term,
in the place of the body of a function where {lit}`block` holds and of an expression otherwise. -/
theorem sound_of_lowerBody {lowering : Effect.TermContext} (readers : lowering.readers = []) :
    ∀ (block : Bool) (term : Term) (body : TypeScript.Body), term.covered block →
      Effect.lowerBody lowering term = .ok body →
      Lowers host representation lowering block term body
  | _, .bound name, _, _, lowered => by
    simp only [Effect.lowerBody, readers, List.lookup, Option.getD, pure, Except.pure,
      Except.ok.injEq] at lowered; subst lowered
    refine lowers_expression host representation ?_
    intro _ _ _ _ _ _ _ _ _ _ represented _ type meaning denoted
    obtain ⟨⟨found, get⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    dsimp only at denoted
    split at denoted
    · rename_i same; subst same; cases denoted
      obtain ⟨bound, boundLooked, represents⟩ :=
        represented name found get (by simp [Term.mentions]) looked
      exact ⟨bound, .identifier boundLooked, represents⟩
    · split at denoted
      · split at denoted
        · rename_i same; subst same; cases denoted
          obtain ⟨bound, boundLooked, represents⟩ :=
            represented name _ _ (by simp [Term.mentions]) looked
          refine ⟨bound, .identifier boundLooked, ?_⟩
          rename_i domain _ _ _
          cases domain with
          | unit =>
            exact ⟨fun argument x ar this extra _ ↦ represents.1 this argument x extra ar,
              represents.2⟩
          | _ =>
            intro argument x argumentRepresents this extra _
            exact represents this argument x extra argumentRepresents
        · cases denoted
      · cases denoted
  | _, .number _, _, covered, lowered => by
    simp only [Term.covered, decide_eq_true_eq] at covered
    simp only [Effect.lowerBody, pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    refine lowers_expression host representation ?_
    intro _ _ _ _ _ _ _ _ _ _ _ _ type meaning denoted
    cases type <;> cases denoted; exact ⟨_, .literal, rfl, covered⟩
  | _, .character _, _, _, lowered => by
    simp only [Effect.lowerBody, pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    refine lowers_expression host representation ?_
    intro _ _ _ _ _ _ _ _ _ _ _ _ type meaning denoted
    cases type <;> cases denoted; exact ⟨_, .literal, rfl⟩
  | _, .text _, _, covered, lowered => by
    simp only [Term.covered, decide_eq_true_eq] at covered
    simp only [Effect.lowerBody, pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    refine lowers_expression host representation ?_
    intro _ _ _ _ _ _ _ _ _ _ _ _ type meaning denoted
    cases type <;> cases denoted; exact ⟨_, .literal, rfl, covered⟩
  | _, .unit, _, _, lowered => by
    simp only [Effect.lowerBody, pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    refine lowers_expression host representation ?_
    intro _ _ _ _ _ _ _ env _ _ _ _ type meaning denoted
    cases type <;> cases denoted; exact ⟨_, .literal, rfl⟩
  | _, .array elements, _, covered, lowered => by
    simp only [Term.covered, Bool.and_eq_true, decide_eq_true_eq] at covered
    simp only [Effect.lowerBody] at lowered
    obtain ⟨bodies, loweredElements, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    obtain ⟨expressions, rfl, sounds⟩ :=
      forall₂_sound_of_lowerTerms readers elements bodies covered.2 loweredElements
    rw [combine_map]; refine lowers_expression host representation ?_
    intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
    cases type <;> try cases denoted
    obtain ⟨evaluated, evaluatedAll, represents⟩ := evaluatesAll_of_denoteElements host
      representation (forall₂_keeps_of_forall₂_sound host representation env represented sounds
        primitivesSub globalsSub namesSub own) denoted
    have counted : evaluated.length < 2 ^ 32 := by
      rw [← length_eq_of_evaluatesAll host evaluatedAll, ← sounds.length_eq]; exact covered.1
    exact ⟨_, .array evaluatedAll, evaluated, rfl, counted, represents⟩
  | _, .element tuple index, _, covered, lowered => by
    simp only [Term.covered] at covered
    simp only [Effect.lowerBody] at lowered
    obtain ⟨tupleBody, loweredTuple, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    obtain ⟨_, rfl, sound⟩ := expression_of_lowers host representation
      (sound_of_lowerBody readers false tuple tupleBody covered loweredTuple)
    refine lowers_expression host representation ?_
    intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
    rcases index with _ | _ | index
    · obtain ⟨_, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      split at denoted <;> [skip; cases denoted]
      obtain ⟨_, tupleDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
      obtain ⟨_, evaluated, first, _, rfl, represents, _⟩ :=
        sound _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own _ _ tupleDenoted
      exact ⟨first, .element (position := 0) evaluated .literal, represents⟩
    · obtain ⟨_, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      split at denoted <;> [skip; cases denoted]
      obtain ⟨_, tupleDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
      obtain ⟨_, evaluated, _, second, rfl, _, represents⟩ :=
        sound _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own _ _ tupleDenoted
      exact ⟨second, .element (position := 1) evaluated .literal, represents⟩
    · cases denoted
  | _, .field whole name, _, covered, lowered => by
    simp only [Term.covered] at covered
    simp only [Effect.lowerBody] at lowered
    obtain ⟨wb, lw, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    obtain ⟨_, rfl, sound⟩ := expression_of_lowers host representation
      (sound_of_lowerBody readers false whole wb covered lw)
    refine lowers_expression host representation ?_
    intro _ _ _ _ pSub gSub nSub env _ _ rep own type meaning denoted
    obtain ⟨wholeType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases wholeType <;> try cases denoted
    case product | recordCons =>
      obtain ⟨⟨_, _⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨_, wd, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      split at denoted <;> [skip; cases denoted]
      rename_i same; subst same; cases denoted
      obtain ⟨_, e, r⟩ := sound _ _ _ _ pSub gSub nSub env _ _ rep own _ _ wd
      obtain ⟨f, h, fr⟩ := property_of_field? host representation looked r
      exact ⟨f, .member e h, fr⟩
    rename_i reference _
    obtain ⟨interp, found, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨⟨_, _⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, wd, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    split at denoted <;> [skip; cases denoted]
    rename_i same; subst same; cases denoted
    obtain ⟨_, e, r⟩ := sound _ _ _ _ pSub gSub nSub env _ _ rep own _ _ wd
    obtain ⟨fieldsHeld, _⟩ := env.structured reference interp found [] [] (by simp) (by simp)
    obtain ⟨f, h, fr⟩ := fieldsHeld _ _ name _ _ r looked
    exact ⟨f, .member e h, fr⟩
  | _, .pair fields first second, _, covered, lowered => by
    rcases fields with _ | ⟨firstName, secondName⟩
    · simp only [Term.covered, Bool.and_eq_true] at covered
      simp only [Effect.lowerBody] at lowered
      obtain ⟨fb, lf, lowered⟩ := except_bind_eq_ok lowered
      obtain ⟨sb, ls, lowered⟩ := except_bind_eq_ok lowered
      simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
      obtain ⟨_, rfl, fs⟩ := expression_of_lowers host representation
        (sound_of_lowerBody readers false first fb covered.1 lf)
      obtain ⟨_, rfl, ss⟩ := expression_of_lowers host representation
        (sound_of_lowerBody readers false second sb covered.2 ls)
      refine lowers_expression host representation ?_
      intro _ _ _ _ pSub gSub nSub env _ _ rep own type meaning denoted
      simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset]
        at pSub gSub nSub
      simp only [Effect.ownNames, Bool.and_eq_true] at own
      cases type <;> try cases denoted
      rename_i tf _ _; cases tf <;> try cases denoted
      obtain ⟨_, fd, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨_, sd, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
      obtain ⟨fv, fe, fr⟩ := fs _ _ _ _ pSub.1 gSub.1 nSub.1 env _ _
        (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h]) rep)
        own.1 _ _ fd
      obtain ⟨sv, se, sr⟩ := ss _ _ _ _ pSub.2 gSub.2 nSub.2 env _ _
        (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h]) rep)
        own.2 _ _ sd
      exact ⟨_, .asConst (.array (.cons fe (.cons se .nil))), fv, sv, rfl, fr, sr⟩
    · simp only [Term.covered, Bool.and_eq_true, bne_iff_ne, ne_eq] at covered
      simp only [Effect.lowerBody] at lowered
      obtain ⟨fb, lf, lowered⟩ := except_bind_eq_ok lowered
      obtain ⟨sb, ls, lowered⟩ := except_bind_eq_ok lowered
      simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
      obtain ⟨_, rfl, fs⟩ := expression_of_lowers host representation
        (sound_of_lowerBody readers false first fb covered.1.2 lf)
      obtain ⟨_, rfl, ss⟩ := expression_of_lowers host representation
        (sound_of_lowerBody readers false second sb covered.2 ls)
      refine lowers_expression host representation ?_
      intro _ _ _ _ pSub gSub nSub env _ _ rep own type meaning denoted
      simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset]
        at pSub gSub nSub
      simp only [Effect.ownNames, Bool.and_eq_true] at own
      cases type <;> try cases denoted
      rename_i tf ft st
      change (if some (firstName, secondName) = tf then (do
          let fv ← Term.denote interpretation _ first ft
          let sv ← Term.denote interpretation _ second st
          return fun values ↦ (fv values, sv values)) else none) = some meaning at denoted
      split at denoted <;> [skip; cases denoted]
      rename_i same; subst same
      obtain ⟨_, fd, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨_, sd, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
      obtain ⟨fv, fe, fr⟩ := fs _ _ _ _ pSub.1 gSub.1 nSub.1 env _ _
        (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h]) rep)
        own.1 _ _ fd
      obtain ⟨sv, se, sr⟩ := ss _ _ _ _ pSub.2 gSub.2 nSub.2 env _ _
        (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h]) rep)
        own.2 _ _ sd
      refine ⟨_, .object (.cons fe (.cons se .nil)), fv, sv, ?_, by simp [Host.Property], fr, sr⟩
      simp [Host.Property, List.lookup, beq_eq_false_iff_ne.mpr covered.1.1]
  | _, .applyMorphism arrow argument, _, covered, lowered => by
    simp only [Term.covered, Bool.and_eq_true] at covered
    simp only [Effect.lowerBody] at lowered
    obtain ⟨arrowBody, loweredArrow, lowered⟩ := except_bind_eq_ok lowered
    obtain ⟨argumentBody, loweredArgument, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    obtain ⟨_, rfl, arrowSound⟩ := expression_of_lowers host representation
      (sound_of_lowerBody readers false arrow arrowBody covered.1 loweredArrow)
    obtain ⟨_, rfl, argumentSound⟩ := expression_of_lowers host representation
      (sound_of_lowerBody readers false argument argumentBody covered.2 loweredArgument)
    refine lowers_expression host representation ?_
    intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
    simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset]
      at primitivesSub globalsSub namesSub
    simp only [Effect.ownNames, Bool.and_eq_true] at own
    obtain ⟨arrowType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases arrowType with
    | morphism domain codomain =>
      obtain ⟨_, arrowDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨_, argumentDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
      obtain ⟨_, arrowEvaluated, arrowRepresents⟩ :=
        arrowSound _ _ _ _ primitivesSub.1 globalsSub.1 namesSub.1 env _ _
          (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h])
            represented) own.1 _ _ arrowDenoted
      obtain ⟨argumentValue, argumentEvaluated, argumentRepresents⟩ :=
        argumentSound _ _ _ _ primitivesSub.2 globalsSub.2 namesSub.2 env _ _
          (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h])
            represented) own.2 _ _ argumentDenoted
      exact evaluates_call host arrowEvaluated (.cons argumentEvaluated .nil) fun this ↦ by
        cases domain <;>
          first
          | exact arrowRepresents.1 this argumentValue _ [] argumentRepresents
          | exact arrowRepresents this argumentValue _ [] argumentRepresents
    | _ => cases denoted
  | _, .morphism function, body, covered, lowered => by
    obtain ⟨_, rfl, sound⟩ := expression_of_lowers host representation
      (sound_of_lowerBody readers false function body covered lowered)
    refine lowers_expression host representation ?_
    intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
    cases type with
    | morphism domain codomain =>
      obtain ⟨_, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
      obtain ⟨value, evaluated, represents⟩ :=
        sound _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own _ _ functionDenoted
      refine ⟨value, evaluated, ?_⟩
      cases domain with
      | unit =>
        exact ⟨fun this argument x rest ar ↦ represents.1 argument x ar this rest (.inl rfl),
          represents.2⟩
      | _ =>
        exact fun this argument x rest ar ↦ represents argument x ar this rest (.inl rfl)
    | _ => cases denoted
  | _, .lambda binders term _, _, covered, lowered => by
    simp only [Term.covered, Bool.and_eq_true] at covered
    obtain ⟨parameters, inner, arrowBody, _, shape, loweredTerm, rfl, evaluatesBody⟩ :=
      lowerBody_lambda host readers lowered
    have sound := (sound_of_lowerBody readers true term inner covered.2 loweredTerm).2.2
    refine lowers_expression host representation ?_
    intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
    simp only [Term.boundNames, List.append_subset] at namesSub
    simp only [Effect.ownNames, Bool.and_eq_true] at own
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
          split at denoted <;> [skip; cases denoted]
          obtain ⟨⟨_, _⟩, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
          obtain ⟨_, rd, _⟩ := Option.bind_eq_some_iff.mp denoted; cases rd
        | nil =>
          change (if annotation.all (·.semantic? {} == some domain) then (do
              let ⟨extended, bindValues⟩ ← Pattern.unit.extend? interpretation.types domain _
              let bodyValue ← Term.denote interpretation extended term codomain
              return fun values argument ↦ bodyValue (bindValues (argument, values))) else none) =
            some meaning at denoted
          split at denoted <;> [skip; cases denoted]
          obtain ⟨⟨_, _⟩, ef, denoted⟩ := Option.bind_eq_some_iff.mp denoted
          obtain ⟨_, bd, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
          cases domain <;> cases ef
          obtain ⟨r, e, rep⟩ := sound _ _ _ _ primitivesSub globalsSub namesSub.2 env _ _
            represented (by simpa [Pattern.names] using own.2) _ _ bd
          exact ⟨fun _ _ _ _ _ _ ↦ ⟨r, .closure rfl (evaluatesBody _ _ e), rep⟩,
            fun _ ↦ ⟨r, .closure rfl (evaluatesBody _ _ e), rep⟩⟩
    · have rf := representsFunction_of_binders host representation sound evaluatesBody primitivesSub
        globalsSub namesSub.2 env (allParameters := parameters) (prefixArgs := [])
        (prefixBound := []) (fun _ ↦ by simp)
        (by simp) represented own.2 covered.1 namesSub.1 bindersLowered denoted
      cases domains with
      | nil => exact rf
      | cons domain restDomains =>
        cases domain <;> cases restDomains <;> try exact rf
        refine ⟨rf, fun this ↦ ?_⟩
        obtain ⟨res, hCall, hRes⟩ := rf .undefined () rfl this [] (.inl rfl)
        cases bindersLowered with
        | nil => cases denoted
        | @cons b _ _ _ hFirst hRest =>
          cases hRest with
          | nil =>
            obtain ⟨binding, _, bound, rfl⟩ := hFirst
            cases hCall with
            | host nc _ => exact absurd rfl (nc _ _ _)
            | closure hBind hBody =>
              refine ⟨res, .closure ?_ hBody, hRes⟩
              cases hp : b.pattern with
              | unit => simp [hp, Effect.bindingOf] at bound
              | name _ =>
                simp only [hp, Effect.bindingOf, pure, Except.pure, Except.ok.injEq] at bound
                subst bound; simpa [bindParameters?] using hBind
              | pair fields _ _ =>
                cases fields <;>
                · simp only [hp, Effect.bindingOf] at bound
                  obtain ⟨_, _, bound⟩ := except_bind_eq_ok bound
                  obtain ⟨_, _, bound⟩ := except_bind_eq_ok bound
                  simp only [pure, Except.pure, Except.ok.injEq] at bound; subst bound
                  simpa [bindParameters?] using hBind
          | @cons b₂ _ l₁ _ _ _ =>
            change (if b.type.all (·.semantic? {} == some .unit) then (do
                let ⟨extended, bindValues⟩ ← b.pattern.extend? interpretation.types .unit _
                let restValue ← denoteBinders interpretation.types
                  (fun extended codomain ↦ Term.denote interpretation extended term codomain)
                  extended (b₂ :: l₁) .nil codomain
                return fun values argument ↦ restValue (bindValues (argument, values)))
              else none) = some meaning at denoted
            split at denoted <;> [skip; cases denoted]
            obtain ⟨⟨_, _⟩, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
            obtain ⟨_, rd, _⟩ := Option.bind_eq_some_iff.mp denoted; cases rd
  | _, .bind name value term, _, covered, lowered => by
    simp only [Term.covered, Bool.and_eq_true] at covered
    obtain ⟨⟨rfl, valueCovered⟩, termCovered⟩ := covered
    simp only [Effect.lowerBody, filter_readers readers] at lowered
    split at lowered <;> [cases lowered; skip]
    obtain ⟨rest, loweredTerm, lowered⟩ := except_bind_eq_ok lowered
    obtain ⟨valueBody, loweredValue, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    obtain ⟨_, rfl, vs⟩ := expression_of_lowers host representation
      (sound_of_lowerBody readers false value valueBody valueCovered loweredValue)
    obtain ⟨-, declared, ts⟩ := sound_of_lowerBody readers _ term rest termCovered loweredTerm
    rw [andThen_expression]
    refine ⟨nofun, fun x member ↦ ?_, ?_⟩
    · change x ∈ declaredNames (.constant none false name none _ :: Effect.statementsOf rest)
        at member
      simp only [declaredNames, List.mem_cons] at member
      simp only [Effect.ownNames, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not]
      rcases member with rfl | member
      · exact ⟨List.mem_cons_self, fun _ own ↦ own.1.1⟩
      · obtain ⟨bound, absent⟩ := declared x member
        exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ bound),
          fun _ own m ↦ absent _ own.2 (List.mem_cons_of_mem _ m)⟩
    intro _ _ _ _ pSub gSub nSub env context _ rep own type meaning denoted
    simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset,
      List.cons_subset] at pSub gSub nSub
    simp only [Effect.ownNames, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at own
    obtain ⟨_, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, vd, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, td, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
    have hNotDup := fun m ↦ (declared name m).2 _ own.2 List.mem_cons_self
    have hBlockedNames : ∀ b ∈ name :: JavaScript.declaredNames (Effect.statementsOf rest), b ∈ _ :=
      List.forall_mem_cons.mpr ⟨nSub.1, fun b hr ↦ nSub.2.2 (declared b hr).1⟩
    have hBlockedCtx : ∀ b ∈ name :: JavaScript.declaredNames (Effect.statementsOf rest),
        b ∉ context.map (·.1) := List.forall_mem_cons.mpr
      ⟨own.1.1, fun b hr mc ↦ (declared b hr).2 _ own.2 (List.mem_cons_of_mem _ mc)⟩
    obtain ⟨bound, ve, vr⟩ := vs _ _ _ _ pSub.1 gSub.1 nSub.2.1
      (env.maskEnv host representation hBlockedNames) _ _
      (representsContext_mask host representation
        (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h]) rep)
        hBlockedCtx) own.1.2 _ _ vd
    have extEnv := env.extend host representation (extra := [(name, bound)])
      (fun _ m ↦ by simp only [List.mem_singleton] at m; exact m ▸ nSub.1)
    obtain ⟨res, e, r⟩ := ts _ _ _ _ pSub.2 gSub.2 nSub.2.2 extEnv _ _
      (representsContext_cons host representation
        (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h]) rep)
        vr) own.2 _ _ td
    exact ⟨res, .callParenthesized (.call (by simp) (by simp) .arrow .nil (.closure rfl
      (.block (.constant hNotDup ve (evaluatesStatements_of_evaluates host e))))), r⟩
  | _, .construct reference carrier fields, _, covered, lowered => by
    simp only [Term.covered, Bool.and_eq_true, decide_eq_true_eq] at covered
    obtain ⟨bodies, constructor, loweredFields, emptyLowered, rfl⟩ := lowerBody_construct lowered
    obtain ⟨expressions, rfl, sounds⟩ :=
      forall₂_sound_of_lowerFields readers fields bodies covered.2 loweredFields
    rw [combine_map]; refine lowers_expression host representation ?_
    intro _ _ _ environment primitivesSub globalsSub namesSub env context values represented own
      type meaning denoted
    have recorded : ∀ name record rest
        (recordMeaning : context.Denotation interpretation.types →
          (SemanticType.recordCons name record rest).Denotation interpretation.types),
        (if interpretation.bundles.any fun bundle ↦
            decide (bundle.1 = reference ∧ bundle.2 = fields.map (·.1)) then
          Term.denoteRecord interpretation context fields (.recordCons name record rest)
          else none) = some recordMeaning →
        Computes host representation environment (.call constructor
          [.object (List.zipWith (TypeScript.Property.mk none) (fields.map (·.1)) expressions)])
          (.recordCons name record rest) (recordMeaning values) := by
      intro name record rest _ recordDenoted
      split at recordDenoted <;> [skip; cases recordDenoted]
      rename_i isBundle
      obtain ⟨bundle, member, same⟩ := List.any_eq_true.mp isBundle
      obtain ⟨rfl, named⟩ := of_decide_eq_true same
      obtain ⟨evaluated, evaluatedProperties, evaluatedNames, representsOf⟩ :=
        evaluatesProperties_of_denoteRecord host representation
          (forall₂_keeps_of_forall₂_sound_fields host representation env represented sounds
            primitivesSub globalsSub namesSub own) recordDenoted
      obtain ⟨_, functionEvaluated, calls⟩ :=
        env.bundled bundle member [] [] (by simp) (by simp) constructor emptyLowered
      simp only [List.nil_append, mask_nil] at functionEvaluated
      refine evaluates_call host functionEvaluated (.cons (.object evaluatedProperties) .nil)
        fun this ↦ ?_
      obtain ⟨result, called, holds⟩ :=
        calls evaluated (evaluatedNames.trans named.symm) (named ▸ covered.1) this
      exact ⟨result, called, representsOf result holds⟩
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
      split at denoted <;> [skip; cases denoted]
      rename_i same; subst same
      obtain ⟨interpreted, found, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨_, fieldsDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
      obtain ⟨evaluated, evaluatedProperties, fieldsRepresent⟩ :=
        evaluatesProperties_of_denoteFields host representation
          (forall₂_keeps_of_forall₂_sound_fields host representation env represented sounds
            primitivesSub globalsSub namesSub own) fieldsDenoted
      obtain ⟨_, called⟩ := env.structured reference interpreted found [] [] (by simp) (by simp)
      obtain ⟨_, functionEvaluated, calls⟩ := called constructor emptyLowered
      simp only [List.nil_append, mask_nil] at functionEvaluated
      exact evaluates_call host functionEvaluated (.cons (.object evaluatedProperties) .nil)
        (calls evaluated _ fieldsRepresent)
  | _, .global reference terms, _, covered, lowered => by
    simp only [Term.covered] at covered
    obtain ⟨expression, emptyLowered, ⟨rfl, rfl⟩ | ⟨_, bodies, loweredTerms, rfl⟩⟩ :=
      lowerBody_global lowered
    · refine lowers_expression host representation ?_
      intro _ _ _ _ _ globalsSub _ env _ _ _ _ type meaning denoted
      simp only [Term.globals, List.cons_subset] at globalsSub
      obtain ⟨⟨globalType, value⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨function, evaluated, representsFunction⟩ :=
        env.named _ globalsSub.1 [] [] (by simp) (by simp) globalType value expression looked
          emptyLowered
      simp only [List.nil_append, mask_nil] at evaluated
      cases globalType with
      | function domains codomain =>
        dsimp only at denoted; split at denoted <;> [skip; cases denoted]
        rename_i same; subst same
        obtain ⟨rfl, rfl⟩ := denoteApplied_unit_eq denoted
        exact evaluates_call host evaluated .nil representsFunction.2.2
      | _ => cases denoted
    · obtain ⟨expressions, rfl, sounds⟩ :=
        forall₂_sound_of_lowerTerms readers terms bodies covered loweredTerms
      rw [combine_map]; refine lowers_expression host representation ?_
      intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
      simp only [Term.globals, List.cons_subset] at globalsSub
      obtain ⟨⟨globalType, value⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨function, evaluated, representsFunction⟩ :=
        env.named _ globalsSub.1 [] [] (by simp) (by simp) globalType value expression looked
          emptyLowered
      simp only [List.nil_append, mask_nil] at evaluated
      have keeps := forall₂_keeps_of_forall₂_sound host representation env represented sounds
        primitivesSub globalsSub.2 namesSub own
      cases keeps with
      | nil =>
        change (if same : globalType = type then some (same ▸ fun _ ↦ value) else none) =
          some meaning at denoted
        split at denoted
        · rename_i same; subst same; cases denoted; exact ⟨function, evaluated, representsFunction⟩
        · cases denoted
      | cons first rest =>
        cases globalType with
        | function domains codomain =>
          dsimp only at denoted
          split at denoted <;> [skip; cases denoted]
          rename_i same; subst same
          obtain ⟨_, representsCall⟩ := representsFunction
          obtain ⟨_, evaluatedAll, calls⟩ := calls_of_denoteApplied host representation
            (.cons first rest) denoted
            (representsFunction_of_represents host representation representsCall)
          exact evaluates_call host evaluated evaluatedAll (by simpa using calls)
        | _ => cases denoted
  | _, .call function arguments, _, covered, lowered => by
    cases arguments with
    | nil =>
      obtain ⟨reference, rfl⟩ : ∃ reference, function = .global reference [] := by
        cases function with
        | global ref args =>
          cases args <;> first | exact ⟨ref, rfl⟩ | simp [Term.covered] at covered
        | _ => simp [Term.covered] at covered
      simp only [Effect.lowerBody, Effect.unitAlone, Bool.false_eq_true, ↓reduceIte,
        Effect.lowerTerms, bind, Except.bind, pure, Except.pure, List.isEmpty_nil,
        Effect.combine, Effect.expressionsOf, Except.ok.injEq] at lowered
      subst lowered
      refine lowers_expression host representation ?_
      have emptyEq : Effect.lowerBody lowering (.global reference []) =
          .ok (.expression (Effect.memberOf lowering reference
            (if lowering.functions.contains (reference.module,
                Effect.valueNameOf (Effect.functionReferenceOf lowering.monad reference)) then
              Effect.valueNameOf (Effect.functionReferenceOf lowering.monad reference)
            else Effect.valueNameOf reference))) := by
        simp [Effect.lowerBody, Effect.unitAlone, Effect.lowerTerms, Effect.combine,
          Effect.expressionsOf, bind, Except.bind, pure, Except.pure]
      intro _ _ _ _ _ globalsSub _ env _ _ _ _ type meaning denoted
      simp only [Term.globals, List.cons_subset, List.nil_subset, and_true] at globalsSub
      obtain ⟨functionType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      obtain ⟨functionMeaning, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
      change (if same : functionType = type then some (same ▸ functionMeaning) else none) =
        some meaning at denoted
      split at denoted <;> [skip; cases denoted]
      rename_i same; subst same; cases denoted
      obtain ⟨⟨globalType, value⟩, looked, functionDenoted⟩ :=
        Option.bind_eq_some_iff.mp functionDenoted
      change (if same : globalType = functionType then some (same ▸ fun _ ↦ value) else none) =
        some functionMeaning at functionDenoted
      split at functionDenoted <;> [skip; cases functionDenoted]
      rename_i same; subst same; cases functionDenoted
      obtain ⟨_, evaluated, calls⟩ :=
        env.named _ globalsSub [] [] (by simp) (by simp) globalType value _ looked emptyEq
      simp only [List.nil_append, mask_nil] at evaluated
      exact evaluates_call host evaluated .nil fun this ↦ by simpa using calls this [] (.inr rfl)
    | cons first rest =>
      simp only [Term.covered, Bool.and_eq_true] at covered
      simp only [Effect.lowerBody] at lowered
      by_cases hUnit : Effect.unitAlone (first :: rest)
      · obtain ⟨rfl, rfl⟩ : first = .unit ∧ rest = [] := by
          have h := eq_unit_of_unitAlone hUnit; exact List.cons.inj h
        simp only [Effect.unitAlone, ↓reduceIte, bind, Except.bind, pure, Except.pure] at lowered
        obtain ⟨functionBody, loweredFunction, lowered⟩ := except_bind_eq_ok lowered
        simp only [Except.ok.injEq] at lowered; subst lowered
        obtain ⟨_, rfl, functionSound⟩ := expression_of_lowers host representation
          (sound_of_lowerBody readers false function functionBody covered.1 loweredFunction)
        refine lowers_expression host representation ?_
        intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
        simp only [Term.primitives, Term.globals, Term.boundNames, Term.primitivesAll,
          Term.globalsAll, Term.boundNamesAll, List.append_nil] at primitivesSub globalsSub namesSub
        simp only [Effect.ownNames, Effect.ownNamesAll, Bool.and_true] at own
        obtain ⟨functionType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        obtain ⟨functionMeaning, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        obtain ⟨_, functionEvaluated, functionRepresents⟩ :=
          functionSound _ _ _ _ primitivesSub globalsSub namesSub env _ _
            (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h])
              represented) own _ _ functionDenoted
        cases functionType with
        | function domains codomain =>
          dsimp only at denoted; split at denoted <;> [skip; cases denoted]
          rename_i same; subst same
          obtain ⟨rfl, rfl⟩ := denoteApplied_unit_eq denoted
          exact evaluates_call host functionEvaluated .nil functionRepresents.2
        | morphism domain codomain =>
          obtain ⟨_, uDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
          cases domain <;> cases uDenoted
          change (if h : codomain = type then some _ else none) = some meaning at denoted
          split at denoted <;> [skip; cases denoted]
          rename_i same; subst same; cases denoted
          exact evaluates_call host functionEvaluated .nil functionRepresents.2
        | _ => cases denoted
      · simp only [hUnit, Bool.false_eq_true, ↓reduceIte] at lowered
        obtain ⟨functionBody, loweredFunction, lowered⟩ := except_bind_eq_ok lowered
        obtain ⟨bodies, loweredArguments, lowered⟩ := except_bind_eq_ok lowered
        simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
        obtain ⟨_, rfl, functionSound⟩ := expression_of_lowers host representation
          (sound_of_lowerBody readers false function functionBody covered.1 loweredFunction)
        obtain ⟨expressions, rfl, argumentsSound⟩ :=
          forall₂_sound_of_lowerTerms readers (first :: rest) bodies covered.2 loweredArguments
        rw [← List.map_cons, combine_map]; refine lowers_expression host representation ?_
        intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
        simp only [Term.primitives, Term.globals, Term.boundNames, List.append_subset]
          at primitivesSub globalsSub namesSub
        simp only [Effect.ownNames, Bool.and_eq_true] at own
        obtain ⟨functionType, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        obtain ⟨functionMeaning, functionDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
        obtain ⟨_, functionEvaluated, functionRepresents⟩ :=
          functionSound _ _ _ _ primitivesSub.1 globalsSub.1 namesSub.1 env _ _
            (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h])
              represented) own.1 _ _ functionDenoted
        have keeps := forall₂_keeps_of_forall₂_sound host representation env
          (representsContextOn_mono host representation (fun _ h ↦ by simp [Term.mentions, h])
            represented)
          argumentsSound primitivesSub.2 globalsSub.2 namesSub.2 own.2
        cases functionType with
        | function domains codomain =>
          dsimp only at denoted
          split at denoted <;> [skip; cases denoted]
          rename_i same; subst same
          obtain ⟨_, evaluatedAll, calls⟩ := calls_of_denoteApplied host representation keeps
            denoted (representsFunction_of_represents host representation functionRepresents)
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
              split at denoted <;> [skip; cases denoted]
              rename_i same; subst same; cases denoted
              obtain ⟨argumentValue, argumentEvaluated, argumentRepresents⟩ :=
                firstKeeps domain argumentMeaning argumentDenoted
              exact evaluates_call host functionEvaluated (.cons argumentEvaluated .nil)
                fun this ↦ by
                  cases domain <;>
                    first
                    | exact functionRepresents.1 this argumentValue _ [] argumentRepresents
                    | exact functionRepresents this argumentValue _ [] argumentRepresents
            | cons => cases denoted
        | _ => cases denoted
  | block, .primitive primitive terms, body, covered, lowered => by
    simp only [Effect.lowerBody] at lowered
    obtain ⟨bodies, loweredTerms, lowered⟩ := except_bind_eq_ok lowered
    by_cases literal : primitive = .rationalLiteral
    · subst literal
      obtain ⟨n, rfl⟩ : ∃ n, terms = [.natural n] := by
        rcases terms with _ | ⟨term, _ | ⟨_, _⟩⟩
        all_goals try cases term
        all_goals simp [Term.covered] at covered ⊢
      simp only [Effect.lowerTerms, Effect.lowerBody, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at loweredTerms
      subst loweredTerms
      obtain ⟨expression, writes, rfl⟩ := ruleBodyOf_eq ((appliedOf_map _ [_]).symm.trans lowered)
      refine lowers_expression host representation ?_
      intro _ _ _ _ primitivesSub _ _ env _ _ _ _ type meaning denoted
      simp only [Term.primitives, List.cons_subset] at primitivesSub
      cases type <;> cases denoted
      exact env.assumed _ primitivesSub.1 _ n expression writes
    have generic : Term.coveredAll terms →
        Lowers host representation lowering block (.primitive primitive terms) body := by
      intro coveredAll
      obtain ⟨expressions, rfl, sounds⟩ :=
        forall₂_sound_of_lowerTerms readers terms bodies coveredAll loweredTerms
      obtain ⟨expression, writes, rfl⟩ := ruleBodyOf_eq ((appliedOf_map _ _).symm.trans lowered)
      refine lowers_expression host representation ?_
      intro _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own type meaning denoted
      simp only [Term.primitives, List.cons_subset] at primitivesSub
      exact keeps_primitive host representation literal (forall₂_keeps_of_forall₂_sound host
        representation env represented sounds primitivesSub.2 globalsSub namesSub own) writes
        (env.assumed primitive primitivesSub.1) type meaning denoted
    by_cases hCond : primitive = .booleanCond
    · subst hCond
      rcases terms with _ | ⟨condition, _ | ⟨whenTrue, _ | ⟨whenFalse, _ | _⟩⟩⟩
      all_goals try exact generic covered
      simp only [Term.covered, Bool.and_eq_true] at covered
      obtain ⟨condBody, _, loweredCond, loweredBranches, rfl⟩ := lowerTerms_cons loweredTerms
      obtain ⟨trueBody, _, loweredTrue, loweredLast, rfl⟩ := lowerTerms_cons loweredBranches
      obtain ⟨falseBody, _, loweredFalse, loweredNone, rfl⟩ := lowerTerms_cons loweredLast
      simp only [Effect.lowerTerms, pure, Except.pure, Except.ok.injEq] at loweredNone
      subst loweredNone
      obtain ⟨condExpression, rfl, condSound⟩ := expression_of_lowers host representation
        (sound_of_lowerBody readers false condition condBody covered.1.1 loweredCond)
      have trueLowers := sound_of_lowerBody readers _ whenTrue trueBody covered.1.2 loweredTrue
      have falseLowers := sound_of_lowerBody readers _ whenFalse falseBody covered.2 loweredFalse
      have sound : ∀ expression, Writes .booleanCond
          [condExpression, expressionOf trueBody, expressionOf falseBody] expression →
          Sound host representation lowering
            (.primitive .booleanCond [condition, whenTrue, whenFalse]) expression := by
        intro _ writes _ _ _ _ primitivesSub globalsSub namesSub env _ _ represented own
        simp only [Term.primitives, Term.primitivesAll, Term.globals, Term.globalsAll,
          Term.boundNames, Term.boundNamesAll, List.append_nil, List.cons_subset,
          List.append_subset] at primitivesSub globalsSub namesSub
        simp only [Effect.ownNames, Effect.ownNamesAll, Bool.and_eq_true, Bool.and_true] at own
        exact keeps_primitive host representation (by decide)
          (.cons (condSound _ _ _ _ primitivesSub.2.1 globalsSub.1 namesSub.1 env _ _
            (representsContextOn_mono host representation
              (fun _ h ↦ by simp [Term.mentions, Term.mentionsAll, h]) represented) own.1)
          (.cons (trueLowers.2.2 _ _ _ _ primitivesSub.2.2.1 globalsSub.2.1 namesSub.2.1 env _ _
            (representsContextOn_mono host representation
              (fun _ h ↦ by simp [Term.mentions, Term.mentionsAll, h]) represented) own.2.1)
          (.cons (falseLowers.2.2 _ _ _ _ primitivesSub.2.2.2 globalsSub.2.2 namesSub.2.2 env _ _
            (representsContextOn_mono host representation
              (fun _ h ↦ by simp [Term.mentions, Term.mentionsAll, h]) represented) own.2.2)
            .nil))) writes (assumption_booleanCond host representation)
      cases trueBody <;> cases falseBody
      · obtain ⟨_, writes, rfl⟩ := ruleBodyOf_eq ((appliedOf_map _ [_, _, _]).symm.trans lowered)
        exact lowers_expression host representation (sound _ writes)
      all_goals
        simp only [Effect.appliedOf, Effect.expressionsOf, Option.map_none, Functor.map, pure,
          Except.pure, Except.ok.injEq] at lowered
        subst lowered
        rw [Effect.choose, andThen_expression]
        refine ⟨fun same ↦ ?_, fun _ declared ↦ (nomatch declared), ?_⟩
        · subst same
          have := And.intro (trueLowers.1 rfl) (falseLowers.1 rfl)
          simp at this
        intro _ _ _ environment primitivesSub globalsSub namesSub env context values represented own
          type meaning denoted
        obtain ⟨v, ev, rep⟩ := sound _ writes_booleanCond _ _ _ environment primitivesSub globalsSub
          namesSub env context values represented own type meaning denoted
        have unmasked : mask (declaredNames []) environment = environment := mask_nil _
        cases ev with
        | conditionalTrue condE branchE | conditionalFalse condE branchE =>
          exact ⟨v, .callParenthesized (.call (by simp) (by simp) .arrow .nil (.closure rfl
            (.block (.ifElse (by simpa only [List.nil_append, unmasked] using condE)
              (by simpa only [List.nil_append, unmasked, cond, Effect.statementsOf] using
                evaluatesStatements_of_evaluates host branchE))))), rep⟩
    · exact generic (by
        cases primitive with
        | booleanCond => exact absurd rfl hCond
        | rationalLiteral => exact absurd rfl literal
        | _ => exact covered)
  | _, .sample _, _, covered, _ | _, .natural _, _, covered, _
  | _, .functorMap _ _, _, covered, _ => by
    simp [Term.covered] at covered

/-- The bodies that the lowering without readers gives covered terms are expressions that keep
their meanings. -/
theorem forall₂_sound_of_lowerTerms {lowering : Effect.TermContext}
    (readers : lowering.readers = []) :
    ∀ (terms : List Term) (bodies : List TypeScript.Body), Term.coveredAll terms →
      Effect.lowerTerms lowering terms = .ok bodies →
      ∃ expressions, bodies = expressions.map .expression ∧
        List.Forall₂ (Sound host representation lowering) terms expressions
  | [], _, _, lowered => by
    simp only [Effect.lowerTerms, pure, Except.pure, Except.ok.injEq] at lowered
    subst lowered; exact ⟨[], rfl, .nil⟩
  | term :: rest, _, covered, lowered => by
    simp only [Term.coveredAll, Bool.and_eq_true] at covered
    obtain ⟨body, bodies, loweredTerm, loweredRest, rfl⟩ := lowerTerms_cons lowered
    obtain ⟨expression, rfl, sound⟩ := expression_of_lowers host representation
      (sound_of_lowerBody readers false term body covered.1 loweredTerm)
    obtain ⟨expressions, rfl, sounds⟩ :=
      forall₂_sound_of_lowerTerms readers rest bodies covered.2 loweredRest
    exact ⟨expression :: expressions, rfl, .cons sound sounds⟩

/-- The bodies that the lowering without readers gives the covered values of the fields of a
structure are expressions whose properties keep their meanings, each by the name of its field. -/
theorem forall₂_sound_of_lowerFields {lowering : Effect.TermContext}
    (readers : lowering.readers = []) :
    ∀ (fields : List (String × Term)) (bodies : List TypeScript.Body),
      Term.coveredFields fields → Effect.lowerFields lowering fields = .ok bodies →
      ∃ expressions, bodies = expressions.map .expression ∧
        List.Forall₂ (fun field property ↦ ∃ expression, property = .mk none field.1 expression ∧
          Sound host representation lowering field.2 expression) fields
          (List.zipWith (TypeScript.Property.mk none) (fields.map (·.1)) expressions)
  | [], _, _, lowered => by
    simp only [Effect.lowerFields, pure, Except.pure, Except.ok.injEq] at lowered
    subst lowered; exact ⟨[], rfl, .nil⟩
  | (_, term) :: rest, _, covered, lowered => by
    simp only [Term.coveredFields, Bool.and_eq_true] at covered
    simp only [Effect.lowerFields] at lowered
    obtain ⟨body, loweredTerm, lowered⟩ := except_bind_eq_ok lowered
    obtain ⟨bodies, loweredRest, lowered⟩ := except_bind_eq_ok lowered
    simp only [pure, Except.pure, Except.ok.injEq] at lowered; subst lowered
    obtain ⟨expression, rfl, sound⟩ := expression_of_lowers host representation
      (sound_of_lowerBody readers false term body covered.1 loweredTerm)
    obtain ⟨expressions, rfl, sounds⟩ :=
      forall₂_sound_of_lowerFields readers rest bodies covered.2 loweredRest
    exact ⟨expression :: expressions, rfl, .cons ⟨_, rfl, sound⟩ sounds⟩

end

include host representation in
/-- Every constant that the statements of the body that the lowering without readers gives a term
covered in the place of the body of a function declare is a name that the term binds, absent from
every scope in which the binders of the term bind names of their own. -/
theorem declaredNames_of_lowerBody {lowering : Effect.TermContext}
    (readers : lowering.readers = []) {term : Term} (covered : term.covered true)
    {body : TypeScript.Body} (lowered : Effect.lowerBody lowering term = .ok body) :
    ∀ name ∈ declaredNames (Effect.statementsOf body), name ∈ term.boundNames ∧
      ∀ scope, Effect.ownNames scope term → name ∉ scope :=
  (sound_of_lowerBody host representation readers true term body covered lowered).2.1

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
  simp only [Effect.lowerBody, Effect.unitAlone, Bool.false_eq_true, ↓reduceIte, Effect.lowerTerms,
    bind, Except.bind, pure, Except.pure, List.isEmpty_nil, Except.ok.injEq, Effect.combine,
    Effect.expressionsOf, TypeScript.Body.expression.injEq] at lowered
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
    Except.ok.injEq, Effect.combine, Effect.expressionsOf, TypeScript.Body.expression.injEq,
    TypeScript.Expression.call.injEq] at lowered
  obtain ⟨rfl, -⟩ := lowered
  exact reads_of_memberOf fun _ h ↦ by simp only [h]; split <;> simp [Reference.constructorNames]

/-- A name that a file imports, or a name absent from both an extension scope and a dead-zone mask,
evaluates in the extended and masked environment to the value it evaluates to in the original
environment. -/
theorem evaluates_append_mask {scope environment : Environment} {blocked : List String}
    {expression : TypeScript.Expression} {value : Value}
    (reads : (∃ symbol, expression = .symbol symbol) ∨
      ∃ name, expression = .identifier name ∧
        (∀ entry ∈ scope, entry.1 ≠ name) ∧ name ∉ blocked)
    (evaluated : Evaluates host environment expression value) :
    Evaluates host (scope ++ mask blocked environment) expression value := by
  rcases reads with ⟨_, rfl⟩ | ⟨_, rfl, absent, unmasked⟩
  · cases evaluated; exact .symbol
  · cases evaluated with
    | identifier looked =>
      exact .identifier ((lookup_append_of_absent absent).trans
        ((lookup_mask_of_absent unmasked).trans looked))

/-- A term free of capture in a module binds no name that the expression of a declaration of the
module among those that it names, or the constructor of a structure or of a bundled structure of the
interpretation, may read in the module. -/
theorem absent_of_captureFree {module : Option Lean.Name} {term : Term}
    (free : term.captureFree interpretation module) {name : String}
    (read : name ∈ term.readNames interpretation module) {bound : String}
    (inside : bound ∈ term.boundNames) : bound ≠ name := by
  intro same
  simp only [Term.captureFree, List.all_eq_true] at free
  have excluded := free bound inside
  rw [same, List.contains_iff_mem.mpr read] at excluded
  exact absurd excluded (by decide)

/-- The globals, structures, and bundles of a term represented in an environment. -/
def TermEnvironment (lowering : Effect.TermContext) (term : Term) (env : Environment) : Prop :=
  (∀ g ∈ term.globals, Global host representation lowering env g) ∧
  (∀ r x, interpretation.structure? r = some x → Structure host representation lowering env r x) ∧
  (∀ b ∈ interpretation.bundles, Bundle host lowering env b.1 b.2)

/-- Extending and masking an environment with names a term does not read preserves its
{name}`TermEnvironment`. -/
theorem extend_environment {lowering : Effect.TermContext} {term : Term}
    {environment scope : Environment} {blocked : List String}
    (absent : ∀ entry ∈ scope, entry.1 ∉ term.readNames interpretation lowering.module)
    (unmasked : ∀ b ∈ blocked, b ∉ term.readNames interpretation lowering.module)
    (env : TermEnvironment host representation lowering term environment) :
    TermEnvironment host representation lowering term (scope ++ mask blocked environment) := by
  have lift : ∀ {e v}, ((∃ s, e = .symbol s) ∨
      ∃ n ∈ term.readNames interpretation lowering.module, e = .identifier n) →
      Evaluates host environment e v → Evaluates host (scope ++ mask blocked environment) e v :=
    fun shape ↦ evaluates_append_mask host (shape.imp id fun ⟨n, r, eq⟩ ↦
      ⟨n, eq, fun _ m h ↦ absent _ m (h ▸ r), fun h ↦ unmasked _ h r⟩)
  have cReads : ∀ ref ∈ interpretation.structures.map (·.1) ++ interpretation.bundles.map (·.1),
      ∀ {c},
      Effect.lowerBody lowering (.construct ref none []) =
        .ok (.expression (.call c [.object []])) →
      (∃ s, c = .symbol s) ∨
        ∃ n ∈ term.readNames interpretation lowering.module, c = .identifier n :=
    fun ref dec _ h ↦ (reads_of_lowerBody_construct h).imp id fun ⟨n, r, im, eq⟩ ↦
      ⟨n, List.mem_append_right _
        (List.mem_flatMap.mpr ⟨ref, List.mem_filter.mpr ⟨dec, im⟩, r⟩), eq⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨ref, _⟩ m gt v expr lk h
    obtain ⟨fn, ev, rep⟩ := env.1 _ m gt v expr lk h
    exact ⟨fn, lift ((reads_of_lowerBody_global h).imp id fun ⟨n, r, im, eq⟩ ↦
      ⟨n, List.mem_append_left _ (List.mem_flatMap.mpr ⟨ref,
        List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_, m, rfl⟩, im⟩, r⟩), eq⟩) ev, rep⟩
  · intro ref interp found
    obtain ⟨fields, constructed⟩ := env.2.1 ref interp found
    refine ⟨fields, fun c h ↦ ?_⟩
    obtain ⟨fn, ev, calls⟩ := constructed c h
    obtain ⟨e, m, ef⟩ := List.exists_of_findSome?_eq_some found
    split at ef <;> [rename_i same; cases ef]
    exact ⟨fn, lift (cReads ref
      (List.mem_append_left _ (List.mem_map.mpr ⟨e, m, same⟩)) h) ev, calls⟩
  · intro bundle m c h
    obtain ⟨fn, ev, calls⟩ := env.2.2 bundle m c h
    exact ⟨fn, lift (cReads bundle.1
      (List.mem_append_right _ (List.mem_map.mpr ⟨bundle, m, rfl⟩)) h) ev, calls⟩

/-- The lowering keeps the meaning of a term: where the lowering without readers gives a term
covered in the place of the body of a function, free of capture, and with binders of their own names
a body, and the term means a value at a semantic type in a context whose variables mentioned by the
term an environment represents, the body gives in the environment a value that represents the
meaning, given
the model of JavaScript, the assumption of the rule of every primitive that the term applies, the
representation in the environment of every declaration of the theory that the term names, at the
number of arguments it gives it, of every structure of the theory, and of every bundled structure.
-/
theorem computes_of_lowerBody {lowering : Effect.TermContext} (readers : lowering.readers = [])
    {term : Term} (covered : term.covered true)
    (free : term.captureFree interpretation lowering.module)
    {body : TypeScript.Body} (lowered : Effect.lowerBody lowering term = .ok body)
    {environment : Environment}
    (assumed : ∀ primitive ∈ term.primitives, Assumption host representation primitive)
    (named : ∀ global ∈ term.globals, Global host representation lowering environment global)
    (structured : ∀ reference interpreted,
      interpretation.structure? reference = some interpreted →
        Structure host representation lowering environment reference interpreted)
    (bundled : ∀ bundle ∈ interpretation.bundles,
      Bundle host lowering environment bundle.1 bundle.2)
    {context : Context} {values : context.Denotation interpretation.types}
    {needed : String → Prop}
    (represented : RepresentsContextOn host representation needed environment context values)
    (own : Effect.ownNames (context.map (·.1)) term)
    {type : SemanticType} {meaning : context.Denotation interpretation.types →
      type.Denotation interpretation.types}
    (denoted : Term.denote interpretation context term type = some meaning)
    (used : ∀ name, term.mentions name = true → needed name := by intro _ _; trivial) :
    ∃ value, EvaluatesBody host environment body value ∧
      Represents host representation type value (meaning values) :=
  have ext := fun scope blocked inside hb ↦
    extend_environment host representation (scope := scope) (blocked := blocked)
      (fun e m r ↦ absent_of_captureFree free r (inside e m) rfl)
      (fun b mb r ↦ absent_of_captureFree free r (hb b mb) rfl)
      ⟨named, structured, bundled⟩
  Exists.imp (fun _ computed ↦ ⟨evaluatesBody_of_evaluates host computed.1, computed.2⟩)
    ((sound_of_lowerBody host representation readers true term body covered lowered).2.2
    term.primitives
    term.globals term.boundNames environment (List.Subset.refl _) (List.Subset.refl _)
    (List.Subset.refl _)
    ⟨assumed, fun g mg s b i hb ↦ (ext s b i hb).1 g mg,
      fun r x fx s b i hb ↦ (ext s b i hb).2.1 r x fx,
      fun r mr s b i hb ↦ (ext s b i hb).2.2 r mr⟩
    context values (representsContextOn_mono host representation used represented) own type meaning
    denoted)

/-- The values of the fields of a structure that terms mean hold, in the place of the first field of
a name, the value that the first term of the name means. -/
theorem exists_denote_of_denoteFields {context : Context} :
    ∀ {fields : List (String × Term)} {declared : Context}
      {values : context.Denotation interpretation.types → declared.Denotation interpretation.types}
      {name : String} {type : SemanticType}
      {project : declared.Denotation interpretation.types → type.Denotation interpretation.types}
      {term : Term},
    Term.denoteFields interpretation context fields declared = some values →
    declared.lookup? interpretation.types name = some ⟨type, project⟩ →
    fields.lookup name = some term →
    ∃ value, Term.denote interpretation context term type = some value ∧
      ∀ v, project (values v) = value v
  | [], _, _, _, _, _, _, _, _, found => nomatch found
  | (_, _) :: _, [], _, _, _, _, _, denoted, _, _ => by simp [Term.denoteFields] at denoted
  | (given, first) :: rest, (declared, firstType) :: fields, values, name, type, project, term,
      denoted, looked, found => by
    change (if given = declared then (do
        let firstValue ← Term.denote interpretation context first firstType
        let restValue ← Term.denoteFields interpretation context rest fields
        return fun values ↦ (firstValue values, restValue values)) else none) =
      some _ at denoted
    split at denoted <;> [rename_i same; cases denoted]
    subst same
    obtain ⟨firstValue, firstDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨restValue, restDenoted, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases denoted
    simp only [Context.lookup?, List.lookup] at looked found
    split at looked
    · rename_i same
      subst same
      simp only [beq_self_eq_true, Option.some.injEq] at found
      cases looked; subst found
      exact ⟨firstValue, firstDenoted, fun _ ↦ rfl⟩
    · rename_i other
      obtain ⟨⟨_, _⟩, innerLooked, equal⟩ := Option.map_eq_some_iff.mp looked
      cases equal
      simp only [beq_eq_false_iff_ne.mpr (Ne.symm other)] at found
      obtain ⟨value, denotedValue, projected⟩ :=
        exists_denote_of_denoteFields restDenoted innerLooked found
      exact ⟨value, denotedValue, fun _ ↦ projected _⟩

/-- A field of a structure or of a pair that names its fields, and an element of a tuple, built from
its components means what its component means, where every structure of the interpretation gives
back the values of the fields of the structure it builds. -/
theorem denote_of_select {context : Context} {term selected : Term} {type : SemanticType}
    {meaning : context.Denotation interpretation.types → type.Denotation interpretation.types}
    (lawful : ∀ reference interpreted, interpretation.structure? reference = some interpreted →
      ∀ values, interpreted.project (interpreted.make values) = values)
    (selects : term.select? = some selected)
    (denoted : Term.denote interpretation context term type = some meaning) :
    Term.denote interpretation context selected type = some meaning := by
  unfold Term.select? at selects
  split at selects
  · rename_i reference carrier fields name
    obtain ⟨wholeType, typed, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    cases carrier <;> [skip; cases typed]
    cases typed
    obtain ⟨interpreted, found, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨⟨_, _⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, built, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    split at denoted <;> [rename_i same; cases denoted]
    subst same; cases denoted
    change (if reference = reference then (do
        let interpreted ← interpretation.structure? reference
        let fieldValues ← Term.denoteFields interpretation _ fields interpreted.fields
        return fun values ↦ interpreted.make (fieldValues values)) else none) = some _ at built
    simp only [↓reduceIte] at built
    obtain ⟨_, again, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨values, fieldsDenoted, built⟩ := Option.bind_eq_some_iff.mp built
    cases found.symm.trans again; cases built
    obtain ⟨value, denotedValue, projected⟩ := exists_denote_of_denoteFields
      (by exact fieldsDenoted) looked selects
    rw [denotedValue]
    congr; funext v
    simp only [lawful _ _ found, projected]
  · rename_i first second firstValue secondValue name
    obtain ⟨_, typed, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨firstType, _, typed⟩ := Option.bind_eq_some_iff.mp typed
    obtain ⟨secondType, _, typed⟩ := Option.bind_eq_some_iff.mp typed
    cases typed
    obtain ⟨⟨_, _⟩, looked, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    obtain ⟨_, built, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    split at denoted <;> [rename_i same; cases denoted]
    subst same; cases denoted
    change (if some (first, second) = some (first, second) then (do
        let firstMeaning ← Term.denote interpretation _ firstValue firstType
        let secondMeaning ← Term.denote interpretation _ secondValue secondType
        return fun values ↦ (firstMeaning values, secondMeaning values)) else none) =
      some _ at built
    simp only [↓reduceIte] at built
    obtain ⟨_, firstDenoted, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, secondDenoted, built⟩ := Option.bind_eq_some_iff.mp built
    cases built
    simp only [SemanticType.field?] at looked
    split at looked
    · rename_i same; cases looked
      simp only [same, ite_true, Option.some.injEq] at selects; subst selects; exact firstDenoted
    · rename_i other; split at looked <;> [rename_i same; cases looked]
      cases looked
      simp only [other, same, ite_true, ite_false, Option.some.injEq] at selects
      subst selects; exact secondDenoted
  all_goals cases selects
  all_goals
    obtain ⟨_, _, denoted⟩ := Option.bind_eq_some_iff.mp denoted
    split at denoted <;> [skip; cases denoted]
    obtain ⟨_, built, denoted⟩ := Option.bind_eq_some_iff.mp denoted; cases denoted
    obtain ⟨_, firstDenoted, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, secondDenoted, built⟩ := Option.bind_eq_some_iff.mp built
    cases built
    first | exact firstDenoted | exact secondDenoted

/-- The lowering keeps the meaning of a field or an element of a whole built from its components:
where the lowering without readers gives the component a body, as {name}`computes_of_lowerBody`
takes it, the body gives a value that represents the meaning of the field or the element, where
every structure of the interpretation gives back the values of the fields of
the structure it builds. -/
theorem computes_of_lowerBody_of_select {lowering : Effect.TermContext}
    (readers : lowering.readers = []) {term selected : Term}
    (selects : term.select? = some selected)
    (lawful : ∀ reference interpreted, interpretation.structure? reference = some interpreted →
      ∀ values, interpreted.project (interpreted.make values) = values)
    (covered : selected.covered true)
    (free : selected.captureFree interpretation lowering.module)
    {body : TypeScript.Body} (lowered : Effect.lowerBody lowering selected = .ok body)
    {environment : Environment}
    (assumed : ∀ primitive ∈ selected.primitives, Assumption host representation primitive)
    (named : ∀ global ∈ selected.globals, Global host representation lowering environment global)
    (structured : ∀ reference interpreted,
      interpretation.structure? reference = some interpreted →
        Structure host representation lowering environment reference interpreted)
    (bundled : ∀ bundle ∈ interpretation.bundles,
      Bundle host lowering environment bundle.1 bundle.2)
    {context : Context} {values : context.Denotation interpretation.types}
    (represented : RepresentsContext host representation environment context values)
    (own : Effect.ownNames (context.map (·.1)) selected)
    {type : SemanticType} {meaning : context.Denotation interpretation.types →
      type.Denotation interpretation.types}
    (denoted : Term.denote interpretation context term type = some meaning) :
    ∃ value, EvaluatesBody host environment body value ∧
      Represents host representation type value (meaning values) :=
  computes_of_lowerBody host representation readers covered free lowered assumed named structured
    bundled represented own (denote_of_select lawful selects denoted)

end Translator.Certificate

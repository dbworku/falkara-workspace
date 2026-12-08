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

## Scope

The module proves how the names that the binders of a term bind of their own grow with a scope, and
how a context that an environment represents and the assumptions held of an environment carry over
to an environment extended by bindings and masked by the constants of a block.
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

/-- Tells whether an environment represents every declaration of the theory of a list, every
structure of the theory, and every bundled structure. -/
def Declarations (lowering : Effect.TermContext) (globals : List (Reference × Option ℕ))
    (environment : Environment) : Prop :=
  (∀ global ∈ globals, Global host representation lowering environment global) ∧
    (∀ reference interpreted, interpretation.structure? reference = some interpreted →
      Structure host representation lowering environment reference interpreted) ∧
    ∀ bundle ∈ interpretation.bundles, Bundle host lowering environment bundle.1 bundle.2

/-- Tells whether every primitive of a list satisfies its assumption and an environment, extended by
bindings of names of a list and with names of the list masked, represents the declarations of the
theory of a list. -/
structure EnvAssumptions (lowering : Effect.TermContext) (primitives : List Primitive)
    (globals : List (Reference × Option ℕ)) (names : List String)
    (environment : Environment) : Prop where
  /-- Every primitive of the list satisfies its assumption. -/
  assumed : ∀ primitive ∈ primitives, Assumption host representation primitive
  /-- The environment, extended and masked by names of the list, represents the declarations. -/
  declared : ∀ (scope : Environment) (blocked : List String), (∀ entry ∈ scope, entry.1 ∈ names) →
    (∀ name ∈ blocked, name ∈ names) →
    Declarations host representation lowering globals (scope ++ mask blocked environment)

/-- Tells whether an expression keeps the meaning of a term in every environment that meets the
assumptions of the term, where the binders of the term bind names of their own. -/
def Sound (lowering : Effect.TermContext) (term : Term) (expression : TypeScript.Expression) :
    Prop :=
  ∀ environment, EnvAssumptions host representation lowering term.primitives term.globals
      term.boundNames environment →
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
  | .unary _ _ | .conditional _ _ _ =>
    obtain ⟨result, called, holds⟩ := calls .undefined
    exact ⟨result, .call (by simp) (by simp) evaluated evalArgs called, holds⟩

/-- The expression that gives what a body gives returns, as the statements of a block, the value it
evaluates to. -/
theorem evaluatesStatements_of_evaluates {environment : Environment} {value : Value} :
    ∀ {body : TypeScript.Body}, Evaluates host environment (Effect.expressionOf body) value →
      EvaluatesStatements host environment (Effect.statementsOf body) value
  | .expression _, evaluated =>
    .return (by simpa [declaredNames, mask_nil, Effect.expressionOf] using evaluated)
  | .block _, .call _ notParenthesized .. => absurd rfl (notParenthesized _)
  | .block _, .callParenthesized (.call _ _ .arrow .nil (.closure rfl (.block evaluated))) =>
    evaluated
  | .block _, .callParenthesized (.call _ _ .arrow .nil (.host notClosure ..)) =>
    absurd rfl (notClosure _ _ _)

/-- The rule of a primitive writes the body that it gives as the expression of the primitive. -/
theorem ruleBodyOf_eq {primitive : Primitive} {expressions : List TypeScript.Expression}
    {body : TypeScript.Body} (lowered : Effect.ruleBodyOf primitive expressions = .ok body) :
    ∃ expression, Writes primitive expressions expression ∧ body = .expression expression := by
  unfold Effect.ruleBodyOf at lowered
  split at lowered <;> (try split at lowered) <;> cases lowered
  exact ⟨_, ⟨_, _, ‹_›, ‹_›⟩, rfl⟩

/-- The body of an arrow function gives the value that the expression it takes evaluates to. -/
theorem evaluatesBody_of_evaluates {environment : Environment} {value : Value}
    {body : TypeScript.Body}
    (evaluated : Evaluates host environment (Effect.expressionOf body) value) :
    EvaluatesBody host environment body value := by
  cases body
  exacts [.expression evaluated, .block (evaluatesStatements_of_evaluates host evaluated)]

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

namespace Translator.Certificate

open Core hiding Value
open JavaScript

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- The same names before a list and before a larger list give a larger list. -/
private theorem append_subset_append {front s₁ s₂ : List String} (sub : s₁ ⊆ s₂) :
    front ++ s₁ ⊆ front ++ s₂ :=
  List.append_subset.mpr
    ⟨List.subset_append_left _ _, List.Subset.trans sub (List.subset_append_right _ _)⟩

mutual

/-- A larger scope imposes a stronger {name}`Effect.ownNames` condition. -/
theorem ownNames_mono : ∀ {term : Term} {s₁ s₂ : List String},
    s₁ ⊆ s₂ → Effect.ownNames s₂ term → Effect.ownNames s₁ term
  | .bound _, _, _, _, _ | .sample _, _, _, _, _ | .natural _, _, _, _, _ | .number _, _, _, _, _
  | .character _, _, _, _, _ | .text _, _, _, _, _ | .unit, _, _, _, _
  | .numeral .., _, _, _, _ => rfl
  | .array ts, _, _, sub, h | .global _ ts, _, _, sub, h => ownNamesAll_mono sub h
  | .primitive _ ts, _, _, sub, h => by
    simp only [Effect.ownNames] at h ⊢
    split at h
    · simpa [*] using ownNamesEach_mono sub h
    · simpa [*] using ownNamesAll_mono sub h
  | .element t _, _, _, sub, h | .field t _, _, _, sub, h | .morphism t, _, _, sub, h
  | .functorMap _ t, _, _, sub, h => ownNames_mono (term := t) sub h
  | .pair _ a b, _, _, sub, h | .applyMorphism a b, _, _, sub, h => by
    simp only [Effect.ownNames, Bool.and_eq_true] at h ⊢
    exact ⟨ownNames_mono sub h.1, ownNames_mono (append_subset_append sub) h.2⟩
  | .call f args, _, _, sub, h => by
    simp only [Effect.ownNames, Bool.and_eq_true] at h ⊢
    exact ⟨ownNames_mono sub h.1, ownNamesAll_mono (append_subset_append sub) h.2⟩
  | .lambda binders body _, _, _, sub, h => by
    simp only [Effect.ownNames, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ownNames_mono (append_subset_append sub) h.2⟩
  | .bind name value body, _, _, sub, h => by
    simp only [Effect.ownNames, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h ⊢
    exact ⟨⟨fun m ↦ h.1.1 (append_subset_append sub m), ownNames_mono sub h.1.2⟩,
      ownNames_mono (List.cons_subset_cons name (append_subset_append sub)) h.2⟩
  | .construct _ _ fields, _, _, sub, h => ownNamesFields_mono sub h

/-- A larger scope imposes a stronger {name}`Effect.ownNamesAll` condition. -/
theorem ownNamesAll_mono : ∀ {terms : List Term} {s₁ s₂ : List String},
    s₁ ⊆ s₂ → Effect.ownNamesAll s₂ terms → Effect.ownNamesAll s₁ terms
  | [], _, _, _, _ => rfl
  | _ :: _, _, _, sub, h => by
    simp only [Effect.ownNamesAll, Bool.and_eq_true] at h ⊢
    exact ⟨ownNames_mono sub h.1, ownNamesAll_mono (append_subset_append sub) h.2⟩

/-- A larger scope imposes a stronger {name}`Effect.ownNamesEach` condition. -/
theorem ownNamesEach_mono : ∀ {terms : List Term} {s₁ s₂ : List String},
    s₁ ⊆ s₂ → Effect.ownNamesEach s₂ terms → Effect.ownNamesEach s₁ terms
  | [], _, _, _, _ => rfl
  | _ :: _, _, _, sub, h => by
    simp only [Effect.ownNamesEach, Bool.and_eq_true] at h ⊢
    exact ⟨ownNames_mono sub h.1, ownNamesEach_mono sub h.2⟩

/-- A larger scope imposes a stronger {name}`Effect.ownNamesFields` condition. -/
theorem ownNamesFields_mono : ∀ {fields : List (String × Term)} {s₁ s₂ : List String},
    s₁ ⊆ s₂ → Effect.ownNamesFields s₂ fields → Effect.ownNamesFields s₁ fields
  | [], _, _, _, _ => rfl
  | (_, _) :: _, _, _, sub, h => by
    simp only [Effect.ownNamesFields, Bool.and_eq_true] at h ⊢
    exact ⟨ownNames_mono sub h.1, ownNamesFields_mono (append_subset_append sub) h.2⟩
end

/-- Terms that bind names of their own, each apart from those before it, bind names of their own,
each in a block of its own. -/
theorem ownNamesEach_of_ownNamesAll : ∀ {terms : List Term} {scope : List String},
    Effect.ownNamesAll scope terms → Effect.ownNamesEach scope terms
  | [], _, _ => rfl
  | _ :: _, _, h => by
    simp only [Effect.ownNamesAll, Effect.ownNamesEach, Bool.and_eq_true] at h ⊢
    exact ⟨h.1, ownNamesEach_of_ownNamesAll (ownNamesAll_mono (List.subset_append_right _ _) h.2)⟩

/-- The arguments of a primitive whose binders bind names of their own bind names of their own,
each in a block of its own. -/
theorem ownNamesEach_of_primitive {scope : List String} {primitive : Primitive}
    {terms : List Term} (own : Effect.ownNames scope (.primitive primitive terms)) :
    Effect.ownNamesEach scope terms := by
  simp only [Effect.ownNames] at own
  split at own
  · exact own
  · exact ownNamesEach_of_ownNamesAll own

/-- A scope imposes no stronger condition than the same scope after names before it. -/
theorem ownNames_append {front scope : List String} {term : Term} :
    Effect.ownNames (front ++ scope) term → Effect.ownNames scope term :=
  ownNames_mono (List.subset_append_right _ _)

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

/-- Proves that a subterm of a term applies, names, binds, or mentions no more than the term. -/
macro "subterm" : tactic => `(tactic| (intro _ _; simp_all [Term.primitives, Term.primitivesAll,
  Term.primitivesFields, Term.globals, Term.globalsAll, Term.globalsFields, Term.boundNames,
  Term.boundNamesAll, Term.boundNamesFields, Term.mentions, Term.mentionsAll, Term.mentionsFields]))

/-- An environment that represents the variables of a context that a term mentions represents those
that a subterm of the term mentions. -/
theorem RepresentsContextOn.sub {host : Host} {representation : Representation interpretation}
    {p q : String → Prop} {environment : Environment} {context : Context}
    {values : context.Denotation interpretation.types}
    (represented : RepresentsContextOn host representation p environment context values)
    (sub : ∀ name, q name → p name := by subterm) :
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
    obtain ⟨⟨innerType, inner⟩, innerLooked, ⟨⟩⟩ := looked
    obtain ⟨bound, boundLooked, boundRepresents⟩ :=
      represented found innerType inner hNeeded innerLooked
    exact ⟨bound, by simp [List.lookup, boundLooked, beq_eq_false_iff_ne.mpr (Ne.symm same)],
      boundRepresents⟩

/-- Masking an appended environment masks both parts. -/
private theorem mask_append (blocked : List String) (first second : Environment) :
    mask blocked (first ++ second) = mask blocked first ++ mask blocked second :=
  List.filter_append first second

/-- Masking twice masks the union of both name lists. -/
private theorem mask_mask (first second : List String) (environment : Environment) :
    mask first (mask second environment) = mask (first ++ second) environment := by
  simp only [mask, List.filter_filter]
  congr 1; funext entry; simp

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
        obtain ⟨⟨_, inner⟩, innerLooked, ⟨⟩⟩ := looked
        exact List.mem_cons_of_mem _ (ih inner innerLooked)
  obtain ⟨bound, boundLooked, boundRep⟩ := represented name type get hNeeded looked
  exact ⟨bound, (lookup_mask_of_absent fun h ↦ disjoint name h inCtx).trans boundLooked, boundRep⟩

/-- The assumptions of a term hold of every subterm of the term. -/
theorem EnvAssumptions.sub {host : Host} {representation : Representation interpretation}
    {lowering : Effect.TermContext} {primitives primitives' : List Primitive}
    {globals globals' : List (Reference × Option ℕ)} {names names' : List String}
    {environment : Environment}
    (env : EnvAssumptions host representation lowering primitives globals names environment)
    (primitivesSub : primitives' ⊆ primitives := by subterm)
    (globalsSub : globals' ⊆ globals := by subterm) (namesSub : names' ⊆ names := by subterm) :
    EnvAssumptions host representation lowering primitives' globals' names' environment :=
  ⟨fun primitive member ↦ env.assumed primitive (primitivesSub member),
    fun scope blocked inside hb ↦ (env.declared scope blocked (fun entry member ↦
      namesSub (inside entry member)) fun name member ↦ namesSub (hb name member)).imp
      (fun named global member ↦ named global (globalsSub member)) id⟩

/-- An environment that meets assumptions represents their declarations. -/
theorem EnvAssumptions.declarations {lowering primitives globals names environment}
    (env : EnvAssumptions host representation lowering primitives globals names environment) :
    Declarations host representation lowering globals environment := by
  simpa [mask_nil] using env.declared [] [] (by simp) (by simp)

/-- Extending an environment by bindings of names of a list keeps the assumptions over the list. -/
theorem EnvAssumptions.extend {lowering primitives globals names environment}
    (env : EnvAssumptions host representation lowering primitives globals names environment)
    {extra : Environment} (inNames : ∀ entry ∈ extra, entry.1 ∈ names) :
    EnvAssumptions host representation lowering primitives globals names (extra ++ environment) :=
  ⟨env.assumed, fun scope blocked inside hb ↦ by
    rw [mask_append, ← List.append_assoc]
    exact env.declared _ blocked (by grind [mask]) hb⟩

/-- Masking names of a list keeps the assumptions over the list. -/
theorem EnvAssumptions.maskEnv {lowering primitives globals names environment}
    (env : EnvAssumptions host representation lowering primitives globals names environment)
    {blocked : List String} (inNames : ∀ b ∈ blocked, b ∈ names) :
    EnvAssumptions host representation lowering primitives globals names
      (mask blocked environment) :=
  ⟨env.assumed, fun scope b inside hb ↦ by
    simpa [mask_mask] using env.declared scope _ inside fun x mx ↦
      (List.mem_append.mp mx).elim (hb x) (inNames x)⟩

end Translator.Certificate

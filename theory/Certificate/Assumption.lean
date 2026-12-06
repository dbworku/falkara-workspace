/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Binding.Effect.Rules
public import Certificate.JavaScript
public import Mathlib.Data.Rat.Init
public import Semantics.Term

import all Binding.Effect.Rules
import all TypeScript.Template

/-!
# Assumption

The module defines what a value of JavaScript represents: the value of Lean of a semantic type of
the covered fragment that it stands for, the data of Effect and the structures of the theory by a
representation that the assumptions constrain and the rest by their values in JavaScript, and, for
every primitive, the assumption of its rule of Effect as a proposition: that the expression that its
template takes at the expressions of the arguments evaluates to a value that represents the meaning
of the primitive at the values that those expressions represent. The module proves the assumption of
every rule whose template is an operator, a literal, or a call of a built-in object of JavaScript
from the model alone, but for the sum and the product of two natural numbers, which may lie beyond
$`2^{53}` where the numbers lie below it, and the string of a string followed by a character, which
may hold $`2^{32}` code points where the string holds fewer, and derives
{name}`Translator.Core.Primitive.rationalQuotient` from its component assumptions.

## Implementation Notes

A rational number, an option, a sum, and a structure are values of the host, as Effect makes them
and the model never looks into them, so what they represent is a relation that the representation
gives, the option and the sum by the values that they hold, and every other type of the covered
fragment is represented by the values of JavaScript that the translator writes for it: a boolean, a
natural number as a number, a string, a character as the string of its code point, the one value of
the type of one value as {lit}`undefined`, a list as an array, and a pair without names as an array
of two elements. A natural number is represented only below $`2^{53}`, where JavaScript holds every
natural number exactly, a list only below $`2^{32}` elements, the bound of the length of an array of
JavaScript, which keeps the length of a list below $`2^{53}` as well, and a string only below
$`2^{32}` code points, so that the array of its characters is an array of JavaScript. A pair that
names its fields and a record are represented by every value whose properties of those names
represent the fields, whatever else it holds, as the lowering writes them as objects and a
constructor of a kind of system may give a value of its own. A type parameter and a computation are
represented as the representation gives, a computation by a relation that lifts what represents its
values, as the model of JavaScript holds no runtime of Effect. A stream, a sequence, a resumption,
and a stream or a resumption in a monad are values of the host that the host observes by their
prefixes alone: every prefix that the host takes of the value, or that a computation of the host
collects, represents the prefix of the meaning, as a value of the host is observed and never
compared whole. What represents a stream and a sequence is a value of the host by the relation as
well, as a function that a stream pipes into tells the stream apart from {lit}`undefined`.

A function is represented by every value whose call, with any value of {lit}`this` and any further
arguments after its parameters, gives a value that represents the value of the function at values
that its arguments represent, as a function of Effect calls a function that it is given with
further arguments, such as the index of an element, and an arrow function ignores them. A function
of the theory that takes several parameters is called with all its arguments at once, which a
representation of a call states apart.

An assumption speaks of the expressions of the arguments and of the meaning of a primitive that
{name}`Translator.Core.Primitive.denote` gives, via {name}`Translator.Core.Primitive.signature?`, so
it states the sentence of its rule in the terms of the meaning of the core, and holds of every
semantic type that the primitive takes, and of none for a primitive that the meaning leaves out. An
assumption of an operation of a monad, and of a stream or a resumption in a monad, speaks of the
monad of the interpretation and its instance, whichever they are, so what a computation of Effect is
lies in the representation alone, which lifts what represents the values of a computation.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

/-- The values of the host that represent the data of Effect, the structures of the theory, the type
parameters, and the computations, and what the host observes of a stream and of a resumption. -/
structure Representation (interpretation : Interpretation) where
  /-- The rational number of Lean that a value represents. -/
  rational : Value → ℚ → Prop
  /-- The option of values that a value holds. -/
  option : Value → Option Value → Prop
  /-- The sum of values that a value holds, the failure of a result as the left summand. -/
  result : Value → Value ⊕ Value → Prop
  /-- The structure of the theory that a value represents. -/
  structures : (reference : Reference) → Value → interpretation.types.named reference → Prop
  /-- The value of a type parameter that a value represents, by the name of the parameter. -/
  parameters : (name : String) → Value → interpretation.types.parameters name → Prop
  /-- The computation that a value represents, given what represents the values that it gives. -/
  monadic : {α : Type} → (Value → α → Prop) → Value → interpretation.types.monad α → Prop
  /-- The values that the first elements of a stream that a value is are, or that a value collects
  of one, by their count. -/
  takes : Value → ℕ → List Value → Prop
  /-- The computation that collects the first elements of a stream in a monad that a value is, by
  their count. -/
  collects : Value → ℕ → Value → Prop
  /-- The outputs, and the result where it is reached, of the first steps of a resumption that a
  value is or that a value collects, by their count. -/
  steps : Value → ℕ → List Value → Option Value → Prop

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

mutual

/-- Tells whether a value of JavaScript represents a value of Lean of a semantic type. -/
def Represents : (type : SemanticType) → Value → type.Denotation interpretation.types → Prop
  | .rational, value, x => representation.rational value x
  | .string, value, x => value = .string x ∧ x.toList.length < 2 ^ 32
  | .boolean, value, x => value = .boolean x
  | .unit, value, _ => value = .undefined
  | .character, value, x => value = .string (String.singleton x)
  | .natural, value, x => value = .number x ∧ @LT.lt ℕ _ x (2 ^ 53)
  | .named reference, value, x => representation.structures reference value x
  | .option item, value, x =>
    ∃ inner, representation.option value inner ∧ Option.Rel (Represents item) inner x
  | .array item, value, x =>
    ∃ elements, value = .array elements ∧ elements.length < 2 ^ 32 ∧
      List.Forall₂ (Represents item) elements x
  | .product none first second, value, x =>
    ∃ firstValue secondValue, value = .array [firstValue, secondValue] ∧
      Represents first firstValue x.1 ∧ Represents second secondValue x.2
  | .sum left right, value, x =>
    ∃ inner, representation.result value inner ∧
      Sum.LiftRel (Represents left) (Represents right) inner x
  | .function (.cons .unit .nil) codomain, value, f =>
    RepresentsFunction (.cons .unit .nil) true value [] codomain (Represents codomain) f ∧
      ∀ this, ∃ result, Calls host value this [] result ∧ Represents codomain result (f ())
  | .function domains codomain, value, f =>
    RepresentsFunction domains true value [] codomain (Represents codomain) f
  | .parameter name, value, x => representation.parameters name value x
  | .stream item, value, x => (∃ identity, value = .host identity) ∧ ∀ count, ∃ elements,
    representation.takes value count elements ∧
      List.Forall₂ (Represents item) elements (Stream'.take count x)
  | .sequence item, value, x => (∃ identity, value = .host identity) ∧ ∀ count, ∃ elements,
    representation.takes value count elements ∧
      List.Forall₂ (Represents item) elements (Stream'.Seq.take count x)
  | .resumption item result, value, x => ∀ count, ∃ outputs ending,
    representation.steps value count outputs ending ∧
      List.Forall₂ (Represents item) outputs (x.take count).1 ∧
      Option.Rel (Represents result) ending (x.take count).2
  | .product (some (firstName, secondName)) first second, value, x =>
    ∃ firstValue secondValue, host.Property value firstName firstValue ∧
      host.Property value secondName secondValue ∧
      Represents first firstValue x.1 ∧ Represents second secondValue x.2
  | .morphism .unit codomain, value, f =>
    (∀ this argument x rest, Represents .unit argument x →
      ∃ result, Calls host value this (argument :: rest) result ∧
        Represents codomain result (CategoryTheory.ConcreteCategory.hom f x)) ∧
    ∀ this, ∃ result, Calls host value this [] result ∧
      Represents codomain result (CategoryTheory.ConcreteCategory.hom f ())
  | .morphism domain codomain, value, f =>
    ∀ this argument x rest, Represents domain argument x →
      ∃ result, Calls host value this (argument :: rest) result ∧
        Represents codomain result (CategoryTheory.ConcreteCategory.hom f x)
  | .monadic item, value, x => representation.monadic (Represents item) value x
  | .monadicStream item, value, x => ∀ count, ∃ effect,
    representation.collects value count effect ∧
      representation.monadic (fun outcome collected ↦ ∃ elements,
        representation.takes outcome count elements ∧
          List.Forall₂ (Represents item) elements collected) effect (x count)
  | .monadicResumption item result, value, x => ∀ count, ∃ effect,
    representation.collects value count effect ∧
      representation.monadic (fun outcome collected ↦ ∃ outputs ending,
        representation.steps outcome count outputs ending ∧
          List.Forall₂ (Represents item) outputs collected.1 ∧
          Option.Rel (Represents result) ending collected.2) effect (x count)
  | .recordNil, _, _ => True
  | .recordCons name type rest, value, x =>
    (∃ field, host.Property value name field ∧ Represents type field x.1) ∧
      Represents rest value x.2
termination_by structural type => type

/-- Tells whether a function, called with arguments accumulated so far and then the remaining
parameters and any trailing arguments where {lit}`trailing` holds, gives a value that satisfies
{lit}`representsResult`. -/
def RepresentsFunction :
    (domains : SemanticTypes) → Bool → Value → List Value →
    (codomain : SemanticType) → (Value → codomain.Denotation interpretation.types → Prop) →
    domains.Denotation interpretation.types (codomain.Denotation interpretation.types) → Prop
  | .nil, trailing, value, arguments, _, representsResult, x =>
    ∀ this extra, (trailing = true ∨ extra = []) →
      ∃ result, Calls host value this (arguments ++ extra) result ∧ representsResult result x
  | .cons domain rest, trailing, value, arguments, codomain, representsResult, f =>
    ∀ argument x, Represents domain argument x →
      RepresentsFunction rest trailing value (arguments ++ [argument]) codomain
        representsResult (f x)
termination_by structural domains => domains

end

/-- Every value representing a function satisfies {name}`RepresentsFunction`. -/
theorem representsFunction_of_represents {domains : SemanticTypes} {codomain : SemanticType}
    {value : Value}
    {f : domains.Denotation interpretation.types (codomain.Denotation interpretation.types)}
    (represented : Represents host representation (.function domains codomain) value f) :
    RepresentsFunction host representation domains true value [] codomain
      (Represents host representation codomain) f := by
  cases domains with
  | nil => exact represented
  | cons domain rest =>
    cases domain <;> cases rest <;> first | exact represented.1 | exact represented

/-- Tells whether an expression evaluates in an environment to a value that represents a value of
Lean of a semantic type. -/
def Computes (environment : Environment) (expression : TypeScript.Expression) (type : SemanticType)
    (x : type.Denotation interpretation.types) : Prop :=
  ∃ value, Evaluates host environment expression value ∧ Represents host representation type value x

/-- Tells whether an environment binds every variable of a context satisfying {lit}`needed` to a
value that represents its value. -/
def RepresentsContextOn (needed : String → Prop) (environment : Environment) (context : Context)
    (values : context.Denotation interpretation.types) : Prop :=
  ∀ name type value, needed name →
    context.lookup? interpretation.types name = some ⟨type, value⟩ →
    ∃ bound, environment.lookup name = some bound ∧
      Represents host representation type bound (value values)

/-- Tells whether an environment binds every variable of a context to a value that represents its
value. -/
abbrev RepresentsContext (environment : Environment) (context : Context)
    (values : context.Denotation interpretation.types) : Prop :=
  RepresentsContextOn host representation (fun _ ↦ True) environment context values

/-- Tells whether the properties of an object, in order, represent the values of the fields of a
structure, each by the name of its field. -/
def RepresentsFields : List (String × Value) → (fields : Context) →
    fields.Denotation interpretation.types → Prop
  | [], [], _ => True
  | (name, value) :: values, (field, type) :: fields, x =>
    name = field ∧ Represents host representation type value x.1 ∧
      RepresentsFields values fields x.2
  | _, _, _ => False

/-- Tells whether the rule of Effect writes the application of a primitive to the expressions of
its arguments as an expression. -/
def Writes (primitive : Primitive) (arguments : List TypeScript.Expression)
    (expression : TypeScript.Expression) : Prop :=
  ∃ template trust, Effect.rule primitive = .implemented template trust ∧
    template.instantiate arguments = .ok expression

/-- Tells whether the expression that the rule of Effect writes for a primitive at arguments
extending {lit}`accumulated` computes the meaning of an operation at the values that the arguments
compute. -/
def ComputesOp (primitive : Primitive) (environment : Environment) :
    (domains : SemanticTypes) → (codomain : SemanticType) →
    domains.Denotation interpretation.types (codomain.Denotation interpretation.types) →
    List TypeScript.Expression → Prop
  | .nil, codomain, result, accumulated =>
    ∀ expression, Writes primitive accumulated expression →
      Computes host representation environment expression codomain result
  | .cons domain rest, codomain, f, accumulated =>
    ∀ argument x, Computes host representation environment argument domain x →
      ComputesOp primitive environment rest codomain (f x) (accumulated ++ [argument])

/-- The assumption of the rule of Effect of a primitive: the expression that it writes evaluates to
a value that represents the meaning of the primitive at the values that the expressions of its
arguments represent, at every semantic type that it takes. -/
def Assumption (primitive : Primitive) : Prop :=
  if primitive = .rationalLiteral then
    ∀ environment (n : ℕ) expression,
      Writes .rationalLiteral [.literal (.bigInt n)] expression →
      Computes host representation environment expression .rational
        ((Primitive.denote.{0} .rationalLiteral).down n)
  else ∀ inferred type domains operation,
    primitive.signature? interpretation inferred type = some ⟨domains, operation⟩ →
    ∀ environment, ComputesOp host representation primitive environment domains type operation []

/-- Extracts the instantiated expression from a {name}`Writes` witness for an implemented rule. -/
private theorem writes_eq {primitive : Primitive} {template : TypeScript.Template}
    {trust : Target.Trust} {arguments : List TypeScript.Expression}
    {expression : TypeScript.Expression}
    (ruled : Effect.rule primitive = .implemented template trust)
    (writes : Writes primitive arguments expression) :
    template.instantiate arguments = .ok expression := by
  obtain ⟨_, _, same, instantiated⟩ := writes
  rw [ruled, Target.Rule.implemented.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  exact instantiated

/-- The rule of the boolean that holds writes {lit}`true`, so its assumption holds in the model. -/
theorem assumption_booleanTrue : Assumption host representation .booleanTrue := by
  intro i t _ _ h _; cases i <;> cases t <;> cases h
  intro _ w; cases writes_eq (primitive := .booleanTrue) rfl w; exact ⟨_, .literal, rfl⟩

/-- The rule of the boolean that does not hold writes {lit}`false`, so its assumption holds. -/
theorem assumption_booleanFalse : Assumption host representation .booleanFalse := by
  intro i t _ _ h _; cases i <;> cases t <;> cases h
  intro _ w; cases writes_eq (primitive := .booleanFalse) rfl w; exact ⟨_, .literal, rfl⟩

/-- A binary boolean primitive whose lowered template evaluates to its denotation satisfies its
assumption. -/
private theorem assumption_bool2 {primitive : Primitive} (f : Bool → Bool → Bool)
    (eval : ∀ {env lx rx} (x y : Bool),
      Evaluates host env lx (.boolean x) → Evaluates host env rx (.boolean y) →
      ∀ expr, Writes primitive [lx, rx] expr → Evaluates host env expr (.boolean (f x y)))
    (notLit : primitive ≠ .rationalLiteral := by decide)
    (sig : ∀ inferred type, primitive.signature? interpretation inferred type =
      match inferred, type with
      | [], .boolean => some ⟨.ofList [.boolean, .boolean], f⟩
      | _, _ => none := by intro i t; cases i <;> cases t <;> rfl) :
    Assumption host representation primitive := by
  simp only [Assumption, notLit, ↓reduceIte]
  intro i t _ _ h _; rw [sig] at h; cases i <;> cases t <;> cases h
  intro _ x ⟨_, le, lr⟩ _ y ⟨_, re, rr⟩ _ w
  obtain rfl := lr; obtain rfl := rr
  exact ⟨_, eval x y le re _ w, rfl⟩

/-- The rule of boolean conjunction writes {lit}`&&`, so its assumption holds in the model. -/
theorem assumption_booleanAnd : Assumption host representation .booleanAnd :=
  assumption_bool2 host representation (· && ·) fun x _ le re _ w ↦ by
    cases writes_eq (primitive := .booleanAnd) rfl w
    cases x
    · exact .andFalse le
    · exact .andTrue le re

/-- The rule of boolean disjunction writes {lit}`||`, so its assumption holds in the model. -/
theorem assumption_booleanOr : Assumption host representation .booleanOr :=
  assumption_bool2 host representation (· || ·) fun x _ le re _ w ↦ by
    cases writes_eq (primitive := .booleanOr) rfl w
    cases x
    · exact .orFalse le re
    · exact .orTrue le

/-- The rule of conditional choice writes the condition of its arguments. -/
theorem writes_booleanCond {condition whenTrue whenFalse : TypeScript.Expression} :
    Writes .booleanCond [condition, whenTrue, whenFalse]
      (.conditional condition whenTrue whenFalse) :=
  ⟨_, _, rfl, rfl⟩

/-- The rule of conditional choice writes {lit}`? :`, so its assumption holds in the model. -/
theorem assumption_booleanCond : Assumption host representation .booleanCond := by
  intro i _ _ _ h _; cases i <;> cases h
  intro _ c ⟨_, ce, cr⟩ _ _ ⟨_, te, tr⟩ _ _ ⟨_, fe, fr⟩ _ w
  cases writes_eq (primitive := .booleanCond) rfl w; obtain rfl := cr
  cases c; · exact ⟨_, .conditionalFalse ce fe, fr⟩
  · exact ⟨_, .conditionalTrue ce te, tr⟩

/-- The rule of boolean negation writes {lit}`!`, so its assumption holds in the model. -/
theorem assumption_booleanNot : Assumption host representation .booleanNot := by
  intro i t _ _ h _; cases i <;> cases t <;> cases h
  intro _ _ ⟨_, e, r⟩ _ w
  cases writes_eq (primitive := .booleanNot) rfl w; obtain rfl := r; exact ⟨_, .not e, rfl⟩

/-- The rule of material implication writes {lit}`!a || b`, so its assumption holds in the model. -/
theorem assumption_booleanImplies : Assumption host representation .booleanImplies :=
  assumption_bool2 host representation (· ⇨ ·) fun x y le re _ w ↦ by
    cases writes_eq (primitive := .booleanImplies) rfl w
    cases x <;> cases y <;> first | exact .orTrue (.not le) | exact .orFalse (.not le) re

/-- A binary comparison primitive whose operator matches its denotation in JavaScript satisfies its
assumption. -/
private theorem assumption_compare {primitive : Primitive} (domain : SemanticType)
    (operator : TypeScript.BinaryOperator)
    (f : domain.Denotation interpretation.types → domain.Denotation interpretation.types → Bool)
    (agrees : ∀ (x y : domain.Denotation interpretation.types) lv rv,
      Represents host representation domain lv x → Represents host representation domain rv y →
      JavaScript.compare? operator lv rv = some (f x y))
    (notLit : primitive ≠ .rationalLiteral := by decide)
    (ruled : ∃ trust, Effect.rule primitive =
      .implemented (.binary operator (.argument 0) (.argument 1)) trust := by exact ⟨_, rfl⟩)
    (sig : ∀ inferred type, primitive.signature? interpretation inferred type =
      match inferred, type with
      | [], .boolean => some ⟨.ofList [domain, domain], f⟩
      | _, _ => none := by intro i t; cases i <;> cases t <;> rfl) :
    Assumption host representation primitive := by
  simp only [Assumption, notLit, ↓reduceIte]
  intro i t _ _ h _; rw [sig] at h; cases i <;> cases t <;> cases h
  intro _ x ⟨lv, le, lr⟩ _ y ⟨rv, re, rr⟩ _ w
  obtain ⟨_, r⟩ := ruled; cases writes_eq r w
  exact ⟨_, .compare le re (agrees x y lv rv lr rr), rfl⟩

/-- The rule of boolean exclusive or writes {lit}`!==`, so its assumption holds in the model. -/
theorem assumption_booleanExclusiveOr : Assumption host representation .booleanExclusiveOr :=
  assumption_compare host representation .boolean .strictNotEquals (symmDiff : Bool → Bool → Bool)
    fun (x y : Bool) _ _ lr rr ↦ by obtain rfl := lr; obtain rfl := rr; cases x <;> cases y <;> rfl

/-- The rule of boolean equivalence writes {lit}`===`, so its assumption holds in the model. -/
theorem assumption_booleanEquivalent : Assumption host representation .booleanEquivalent :=
  assumption_compare host representation .boolean .strictEquals (bihimp : Bool → Bool → Bool)
    fun (x y : Bool) _ _ lr rr ↦ by obtain rfl := lr; obtain rfl := rr; cases x <;> cases y <;> rfl

/-- The rule of boolean difference writes {lit}`a && !b`, so its assumption holds in the model. -/
theorem assumption_booleanDifference : Assumption host representation .booleanDifference :=
  assumption_bool2 host representation (· \ ·) fun x y le re _ w ↦ by
    cases writes_eq (primitive := .booleanDifference) rfl w
    cases x <;> cases y <;> first | exact .andFalse le | exact .andTrue le (.not re)

/-- The rule of natural number order writes {lit}`<=`, so its assumption holds in the model. -/
theorem assumption_naturalLessEqual : Assumption host representation .naturalLessEqual :=
  assumption_compare host representation .natural .lessEqual (fun (a b : ℕ) ↦ decide (a ≤ b))
    fun (_ _ : ℕ) _ _ lr rr ↦ by obtain ⟨rfl, _⟩ := lr; obtain ⟨rfl, _⟩ := rr; rfl

/-- The rule of the strict order of the natural numbers writes {lit}`<`, so its assumption holds
in the model. -/
theorem assumption_naturalLessThan : Assumption host representation .naturalLessThan :=
  assumption_compare host representation .natural .lessThan (fun (a b : ℕ) ↦ decide (a < b))
    fun (_ _ : ℕ) _ _ lr rr ↦ by obtain ⟨rfl, _⟩ := lr; obtain ⟨rfl, _⟩ := rr; rfl

/-- The rule of the equality of the natural numbers writes {lit}`===`, so its assumption holds in
the model. -/
theorem assumption_naturalEquals : Assumption host representation .naturalEquals :=
  assumption_compare host representation .natural .strictEquals (fun (a b : ℕ) ↦ decide (a = b))
    fun (_ _ : ℕ) _ _ lr rr ↦ by
      obtain ⟨rfl, _⟩ := lr; obtain ⟨rfl, _⟩ := rr
      simp [compare?, strictlyEqual?, Bool.beq_eq_decide_eq]

/-- The rule of the inequality of the natural numbers writes {lit}`!==`, so its assumption holds
in the model. -/
theorem assumption_naturalNotEquals : Assumption host representation .naturalNotEquals :=
  assumption_compare host representation .natural .strictNotEquals (fun (a b : ℕ) ↦ decide (a ≠ b))
    fun (_ _ : ℕ) _ _ lr rr ↦ by
      obtain ⟨rfl, _⟩ := lr; obtain ⟨rfl, _⟩ := rr
      simp [compare?, strictlyEqual?, Bool.beq_eq_decide_eq]

/-- The rule of the truncated difference of two natural numbers writes {lit}`b <= a ? a - b : 0`,
so its assumption holds in the model. -/
theorem assumption_naturalSub : Assumption host representation .naturalSub := by
  intro i t _ _ h _; cases i <;> cases t <;> cases h
  intro _ (x : ℕ) ⟨_, le, rfl, xb⟩ _ (y : ℕ) ⟨_, re, rfl, yb⟩ _ w
  cases writes_eq (primitive := .naturalSub) rfl w
  have bounded : x - y < 2 ^ 53 := lt_of_le_of_lt (Nat.sub_le x y) xb
  by_cases order : y ≤ x
  · exact ⟨_, .conditionalTrue (.compare re le (by simp [compare?, order]))
      (.arithmetic le re (by simp [arithmetic?, order]) xb yb bounded), rfl, bounded⟩
  · exact ⟨_, .conditionalFalse (.compare re le (by simp [compare?, order])) .literal,
      by simp [Value.ofLiteral, Primitive.denote, Nat.sub_eq_zero_of_le (Nat.le_of_not_le order)],
      bounded⟩

/-- The rule of the remainder of two natural numbers writes {lit}`b === 0 ? a : a % b`, so its
assumption holds in the model. -/
theorem assumption_naturalMod : Assumption host representation .naturalMod := by
  intro i t _ _ h _; cases i <;> cases t <;> cases h
  intro _ (x : ℕ) ⟨_, le, rfl, xb⟩ _ (y : ℕ) ⟨_, re, rfl, yb⟩ _ w
  cases writes_eq (primitive := .naturalMod) rfl w
  by_cases zero : y = 0
  · subst zero
    exact ⟨_, .conditionalTrue (.compare re .literal (by simp [compare?, strictlyEqual?,
      Value.ofLiteral])) le, by simp [Primitive.denote], by simpa [Primitive.denote] using xb⟩
  · have bounded : x % y < 2 ^ 53 := lt_of_le_of_lt (Nat.mod_le x y) xb
    exact ⟨_, .conditionalFalse (.compare re .literal (by simp [compare?, strictlyEqual?,
      Value.ofLiteral, zero])) (.arithmetic le re (by simp [arithmetic?, zero]) xb yb bounded),
      rfl, bounded⟩

/-- A binary {lit}`globalThis.Math` primitive on natural numbers below $`2^{53}` satisfies its
assumption. -/
private theorem assumption_math2 {primitive : Primitive} (method : String) (intrinsic : Intrinsic)
    (f : ℕ → ℕ → ℕ)
    (prop : host.Property (.intrinsic .math) method (.intrinsic intrinsic))
    (call : ∀ {x y : ℕ}, x < 2 ^ 53 → y < 2 ^ 53 →
      Calls host (.intrinsic intrinsic) (.intrinsic .math) [.number x, .number y] (.number (f x y))
        ∧ f x y < 2 ^ 53)
    (notLit : primitive ≠ .rationalLiteral := by decide)
    (ruled : ∃ trust, Effect.rule primitive =
      .implemented (.method (.symbol (.global "Math")) method [.argument 0, .argument 1]) trust :=
      by exact ⟨_, rfl⟩)
    (sig : ∀ inferred type, primitive.signature? interpretation inferred type =
      match inferred, type with
      | [], .natural => some ⟨.ofList [.natural, .natural], f⟩
      | _, _ => none := by intro i t; cases i <;> cases t <;> rfl) :
    Assumption host representation primitive := by
  simp only [Assumption, notLit, ↓reduceIte]
  intro i t _ _ h _; rw [sig] at h; cases i <;> cases t <;> cases h
  intro _ (x : ℕ) ⟨_, le, rfl, xb⟩ _ (y : ℕ) ⟨_, re, rfl, yb⟩ _ w
  obtain ⟨_, r⟩ := ruled; cases writes_eq r w
  obtain ⟨called, bounded⟩ := call xb yb
  exact ⟨_, .method .symbol prop (.cons le (.cons re .nil)) called, rfl, bounded⟩

/-- The rule of the lesser of two natural numbers writes {lit}`globalThis.Math.min(a, b)`, so its
assumption holds in the model. -/
theorem assumption_naturalMin : Assumption host representation .naturalMin :=
  assumption_math2 host representation "min" .mathMin min rfl fun xb yb ↦
    ⟨.mathMin xb yb, (Nat.min_le_left _ _).trans_lt xb⟩

/-- The rule of the greater of two natural numbers writes {lit}`globalThis.Math.max(a, b)`, so its
assumption holds in the model. -/
theorem assumption_naturalMax : Assumption host representation .naturalMax :=
  assumption_math2 host representation "max" .mathMax max rfl fun xb yb ↦
    ⟨.mathMax xb yb, Nat.max_lt.mpr ⟨xb, yb⟩⟩

/-- The rule of character equality writes {lit}`===`, so its assumption holds in the model. -/
theorem assumption_characterEquals : Assumption host representation .characterEquals :=
  assumption_compare host representation .character .strictEquals (fun (a b : Char) ↦ a == b)
    fun (_ _ : Char) _ _ lr rr ↦ by
      obtain rfl := lr; obtain rfl := rr
      simp [compare?, strictlyEqual?, String.singleton_inj]

/-- The rule of character inequality writes {lit}`!==`, so its assumption holds in the model. -/
theorem assumption_characterNotEquals : Assumption host representation .characterNotEquals :=
  assumption_compare host representation .character .strictNotEquals (fun (a b : Char) ↦ a != b)
    fun (_ _ : Char) _ _ lr rr ↦ by
      obtain rfl := lr; obtain rfl := rr
      simp [compare?, strictlyEqual?, bne, String.singleton_inj]

/-- The rule of the total quotient of two rational numbers composes {name}`Primitive.optionGetD`,
{name}`Primitive.rationalDivide`, and {name}`Primitive.rationalLiteral`, so its assumption follows
from theirs. -/
theorem assumption_rationalQuotient
    (getD : Assumption host representation .optionGetD)
    (divide : Assumption host representation .rationalDivide)
    (literal : Assumption host representation .rationalLiteral) :
    Assumption host representation .rationalQuotient := by
  intro i t _ _ h env; cases i <;> cases t <;> cases h
  intro _ (x : ℚ) lc _ (y : ℚ) rc _ w; cases writes_eq (primitive := .rationalQuotient) rfl w
  have divC := divide [] (.option .rational) _ _ rfl env _ x lc _ y rc _ ⟨_, _, rfl, rfl⟩
  have zeroC := literal env 0 _ ⟨_, _, rfl, rfl⟩
  have total : Primitive.denote.{0} .optionGetD _ ((Primitive.denote.{0} .rationalDivide).down x y)
      ((Primitive.denote.{0} .rationalLiteral).down 0) =
      (Primitive.denote.{0} .rationalQuotient).down x y := by
    change (Rat.div? x y).getD ((0 : ℕ) : Rat) = (x / y : Rat)
    unfold Rat.div?; split <;> simp [*, Rat.div_def, Rat.inv_def]
  exact total ▸ getD [] .rational _ _ rfl env _ _ divC _ _ zeroC _ ⟨_, _, rfl, rfl⟩

/-- The rule of array length writes {lit}`xs.length`, so its assumption holds directly from
{name}`Host.Property`. -/
theorem assumption_arrayLength : Assumption host representation .arrayLength := by
  intro i t _ _ h _
  rcases i with _ | ⟨_, _ | _⟩ <;> cases t <;> cases h
  intro _ xs ⟨_, e, r⟩ _ w
  cases writes_eq (primitive := .arrayLength) rfl w
  obtain ⟨vs, rfl, bound, all⟩ := r
  refine ⟨.number vs.length, .member e rfl, congrArg Value.number all.length_eq, ?_⟩
  change xs.length < 2 ^ 53
  rw [← all.length_eq]
  exact lt_trans bound (Nat.pow_lt_pow_right (by decide) (by decide))

/-- A callback that represents a function into the booleans gives, at the elements that represent
a list, whether the function holds of every element. -/
private theorem every_of_forall₂ {item : SemanticType} {callback whole : Value}
    {p : item.Denotation interpretation.types → Bool}
    (called : ∀ argument x, Represents host representation item argument x → ∀ extra,
      Calls host callback .undefined (argument :: extra) (.boolean (p x))) :
    ∀ {index : ℕ} {values : List Value} {xs : List (item.Denotation interpretation.types)},
      List.Forall₂ (Represents host representation item) values xs →
      Every host callback whole index values (xs.all p)
  | _, [], [], .nil => .nil
  | index, value :: _, x :: _, .cons represents rest => by
    cases holds : p x
    · simpa [holds] using
        Every.stop (rest := _) (holds ▸ called value x represents [.number index, whole])
    · simpa [holds] using
        Every.next (holds ▸ called value x represents [.number index, whole])
          (every_of_forall₂ called rest)

/-- A callback that represents a function gives, at the elements that represent a list, values
that represent the map of the function over the list. -/
private theorem maps_of_forall₂ {domain codomain : SemanticType} {callback whole : Value}
    {f : domain.Denotation interpretation.types → codomain.Denotation interpretation.types}
    (called : ∀ argument x, Represents host representation domain argument x → ∀ extra,
      ∃ result, Calls host callback .undefined (argument :: extra) result ∧
        Represents host representation codomain result (f x)) :
    ∀ {index : ℕ} {values : List Value} {xs : List (domain.Denotation interpretation.types)},
      List.Forall₂ (Represents host representation domain) values xs →
      ∃ results, Maps host callback whole index values results ∧
        results.length = values.length ∧
        List.Forall₂ (Represents host representation codomain) results (xs.map f)
  | _, [], [], .nil => ⟨[], .nil, rfl, .nil⟩
  | index, value :: _, x :: _, .cons represents rest => by
    obtain ⟨result, call, resultRepresents⟩ := called value x represents [.number index, whole]
    obtain ⟨results, maps, length, all⟩ := maps_of_forall₂ called rest
    exact ⟨result :: results, .cons call maps, by simp [length], .cons resultRepresents all⟩

/-- A value representing a unary predicate evaluates to its boolean on any represented argument and
trailing arguments. -/
private theorem calls_predicate {item : SemanticType} {callback : Value}
    {p : item.Denotation interpretation.types → Bool}
    (represented : Represents host representation (.unary item .boolean) callback p) :
    ∀ argument x, Represents host representation item argument x → ∀ extra,
      Calls host callback .undefined (argument :: extra) (.boolean (p x)) :=
  fun argument x represents extra ↦ by
    obtain ⟨_, call, rfl⟩ := (representsFunction_of_represents host representation represented)
      argument x represents .undefined extra (.inl rfl)
    simpa using call

/-- The rule of the test of every element of a list writes {lit}`xs.every(p)`, so its assumption
holds in the model. -/
theorem assumption_arrayEvery : Assumption host representation .arrayEvery := by
  intro i t _ _ h _
  rcases i with _ | ⟨item, _ | _⟩ <;> cases t <;> cases h
  intro _ xs ⟨_, listed, listRepresents⟩ _ p ⟨_, predicate, predicateRepresents⟩ _ w
  cases writes_eq (primitive := .arrayEvery) rfl w
  obtain ⟨values, rfl, _, all⟩ := listRepresents
  exact ⟨_, .method listed rfl (.cons predicate .nil) (.arrayEvery
    (every_of_forall₂ host representation
      (calls_predicate host representation predicateRepresents) all)), rfl⟩


/-- An array whose elements represent a list holds a value that represents a value where the list
contains it, as the strict equality of the value and every element is the equality of Lean. -/
private theorem includes?_of_forall₂ {α : Type} {_ : BEq α} {represents : Value → α → Prop}
    {target : Value} {x : α}
    (compared : ∀ value y, represents value y → strictlyEqual? target value = some (x == y)) :
    ∀ {values : List Value} {xs : List α}, List.Forall₂ represents values xs →
      includes? target values = some (xs.contains x)
  | [], [], .nil => rfl
  | value :: _, y :: _, .cons represented rest => by
    simp only [includes?, compared value y represented, Option.bind_eq_bind, Option.bind_some,
      List.contains_cons, includes?_of_forall₂ compared rest]
    cases x == y <;> rfl

/-- Two strings of one code point each are equal where the code points are. -/
private theorem singleton_beq_singleton (first second : Char) :
    (String.singleton first == String.singleton second) = (first == second) := by
  rw [Bool.eq_iff_iff]; simp [String.singleton_inj]

/-- The rule of the membership of a value in a list writes {lit}`xs.includes(x)`, so its assumption
holds in the model. -/
theorem assumption_arrayContains : Assumption host representation .arrayContains := by
  intro i t _ _ h _
  rcases i with _ | ⟨item, _ | _⟩ <;> cases t <;> try cases h
  cases item <;> cases h
  all_goals
    intro _ xs ⟨_, listed, listRepresents⟩ _ x ⟨target, targeted, targetRepresents⟩ _ w
    cases writes_eq (primitive := .arrayContains) rfl w
    obtain ⟨values, rfl, _, all⟩ := listRepresents
    refine ⟨_, .method listed rfl (.cons targeted .nil) (.arrayIncludes
      (includes?_of_forall₂ (fun value y represented ↦ ?_) all)), rfl⟩
  · obtain ⟨rfl, _⟩ := targetRepresents; obtain ⟨rfl, _⟩ := represented; rfl
  · obtain rfl := targetRepresents; obtain rfl := represented; rfl
  · obtain rfl := targetRepresents; obtain rfl := represented
    exact congrArg some (singleton_beq_singleton x y)
  · obtain ⟨rfl, _⟩ := targetRepresents; obtain ⟨rfl, _⟩ := represented; rfl

/-- The rule of the map of a function over a list writes {lit}`xs.map(f)`, so its assumption holds
in the model. -/
theorem assumption_arrayMap : Assumption host representation .arrayMap := by
  intro i t _ _ h _
  rcases i with _ | ⟨domain, _ | _⟩ <;> cases t <;> cases h
  intro _ f ⟨_, mapped, functionRepresents⟩ _ xs ⟨_, listed, listRepresents⟩ _ w
  cases writes_eq (primitive := .arrayMap) rfl w
  obtain ⟨values, rfl, bound, all⟩ := listRepresents
  obtain ⟨results, maps, length, resultsRepresent⟩ := maps_of_forall₂ host representation
    (callback := _) (whole := .array values) (index := 0)
    (fun argument x represents extra ↦ by
      simpa using (representsFunction_of_represents host representation functionRepresents)
        argument x represents .undefined extra (.inl rfl)) all
  refine ⟨_, .method listed rfl (.cons mapped .nil) (.arrayMap bound maps), results, rfl, ?_,
    resultsRepresent⟩
  rw [length]; exact bound

/-- A callback that represents a function of two parameters gives, from a value that represents an
initial value on, at the elements that represent a list, a value that represents the left fold of
the function over the list from the initial value. -/
private theorem reduces_of_forall₂ {accumulator item : SemanticType} {callback whole : Value}
    {f : accumulator.Denotation interpretation.types → item.Denotation interpretation.types →
      accumulator.Denotation interpretation.types}
    (called : ∀ before y, Represents host representation accumulator before y →
      ∀ argument x, Represents host representation item argument x → ∀ extra,
        ∃ result, Calls host callback .undefined (before :: argument :: extra) result ∧
          Represents host representation accumulator result (f y x)) :
    ∀ {index : ℕ} {initial : Value} {y : accumulator.Denotation interpretation.types}
      {values : List Value} {xs : List (item.Denotation interpretation.types)},
      Represents host representation accumulator initial y →
      List.Forall₂ (Represents host representation item) values xs →
      ∃ result, Reduces host callback whole index initial values result ∧
        Represents host representation accumulator result (xs.foldl f y)
  | _, _, _, [], [], represented, .nil => ⟨_, .nil, represented⟩
  | index, initial, y, value :: _, x :: _, represented, .cons elementRepresents rest => by
    obtain ⟨next, call, nextRepresents⟩ :=
      called initial y represented value x elementRepresents [.number index, whole]
    obtain ⟨result, reduces, resultRepresents⟩ := reduces_of_forall₂ called nextRepresents rest
    exact ⟨result, .cons call reduces, resultRepresents⟩

/-- The rule of the left fold of a list writes {lit}`xs.reduce(f, a)`, so its assumption holds in
the model. -/
theorem assumption_arrayFoldl : Assumption host representation .arrayFoldl := by
  intro i t _ _ h _
  rcases i with _ | ⟨item, _ | _⟩ <;> cases h
  intro _ f ⟨_, folded, functionRepresents⟩ _ y ⟨_, initialized, initialRepresents⟩
    _ xs ⟨_, listed, listRepresents⟩ _ w
  cases writes_eq (primitive := .arrayFoldl) rfl w
  obtain ⟨values, rfl, _, all⟩ := listRepresents
  obtain ⟨result, reduces, resultRepresents⟩ := reduces_of_forall₂ host representation
    (whole := .array values) (index := 0)
    (fun before y represents argument x argumentRepresents extra ↦ by
      simpa using (representsFunction_of_represents host representation functionRepresents)
        before y represents argument x argumentRepresents .undefined extra (.inl rfl))
    initialRepresents all
  exact ⟨result, .method listed rfl (.cons folded (.cons initialized .nil)) (.arrayReduce reduces),
    resultRepresents⟩

/-- The strings of one code point each, joined, are the string of the code points. -/
private theorem intercalate_singleton (characters : List Char) :
    "".intercalate (characters.map String.singleton) = String.ofList characters := by
  apply String.ext
  simp only [String.toList_intercalate, List.map_map, String.toList_ofList]
  induction characters with
  | nil => rfl
  | cons _ rest _ => cases rest <;> simp_all [List.intercalate]

/-- The array of the strings of the code points of the elements of a list of characters. -/
private theorem stringsOf?_of_forall₂ : ∀ {values : List Value} {characters : List Char},
    List.Forall₂ (fun value c ↦ value = .string (String.singleton c)) values characters →
    stringsOf? values = some (characters.map String.singleton)
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons rfl rest => by simp [stringsOf?, stringsOf?_of_forall₂ rest]

/-- The rule of the string of a list of characters writes {lit}`cs.join('')`, so its assumption
holds in the model. -/
theorem assumption_stringOfCharacters : Assumption host representation .stringOfCharacters := by
  intro i t _ _ h _; cases i <;> cases t <;> cases h
  intro _ (cs : List Char) ⟨_, listed, listRepresents⟩ _ w
  cases writes_eq (primitive := .stringOfCharacters) rfl w
  obtain ⟨values, rfl, bound, all⟩ := listRepresents
  exact ⟨_, .method listed rfl (.cons .literal .nil) (.arrayJoin (stringsOf?_of_forall₂ all)),
    congrArg JavaScript.Value.string (intercalate_singleton cs),
    by simpa [Primitive.denote] using all.length_eq ▸ bound⟩

/-- The rule of the characters of a string writes {lit}`globalThis.Array.from(s)`, so its
assumption holds in the model. -/
theorem assumption_stringCharacters : Assumption host representation .stringCharacters := by
  intro i t _ _ h _
  rcases i with _ | _ <;> try cases h
  cases t with
  | array item =>
    cases item <;> cases h
    intro _ s ⟨_, stringed, rfl, bound⟩ _ w
    cases writes_eq (primitive := .stringCharacters) rfl w
    exact ⟨_, .method .symbol rfl (.cons stringed .nil) (.arrayFrom bound), _, rfl,
      by simpa using bound, List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr fun _ _ ↦ rfl)⟩
  | _ => cases h


/-- The code units of UTF-16 of a character from {lit}`a` to {lit}`z`, and beyond the order of
{lit}`a` and of {lit}`z` otherwise: whether {lit}`'a' <= c` and {lit}`c <= 'z'` hold of the string
of a character. -/
private theorem compare?_letter (character : Char) :
    compare? .lessEqual (.string "a") (.string (String.singleton character)) =
        some (decide (97 ≤ character.toNat)) ∧
      (97 ≤ character.toNat → compare? .lessEqual (.string (String.singleton character))
        (.string "z") = some (decide (character.toNat ≤ 122))) := by
  have units : codeUnitsOf (String.singleton character) =
      if character.toNat < 0x10000 then [character.toNat]
      else [0xD800 + (character.toNat - 0x10000) / 0x400,
        0xDC00 + (character.toNat - 0x10000) % 0x400] := by
    simp [codeUnitsOf]
  simp only [compare?, units, Option.some.injEq, decide_eq_decide]
  constructor
  · split <;> (rw [show codeUnitsOf "a" = [97] from rfl, List.cons_le_cons_iff]; simp; omega)
  · intro _
    split <;> (rw [show codeUnitsOf "z" = [122] from rfl, List.cons_le_cons_iff]; simp; omega)

/-- The capital of a character other than a letter from {lit}`a` to {lit}`z` is the character. -/
private theorem toUpper_of_not_letter {character : Char}
    (outside : ¬(97 ≤ character.toNat ∧ character.toNat ≤ 122)) :
    character.toUpper = character := by
  unfold Char.toUpper
  refine dite_eq_right_iff.mpr fun inside ↦ absurd ?_ outside
  exact ⟨UInt32.le_iff_toNat_le.mp inside.1, UInt32.le_iff_toNat_le.mp inside.2⟩

/-- The rule of the capital of a character writes
{lit}`'a' <= c && c <= 'z' ? c.toUpperCase() : c`, so its assumption holds in the model. -/
theorem assumption_characterToUpper : Assumption host representation .characterToUpper := by
  intro i t _ _ h _; cases i <;> cases t <;> cases h
  intro _ (c : Char) ⟨_, evaluated, represents⟩ _ w
  cases writes_eq (primitive := .characterToUpper) rfl w
  obtain rfl := represents
  obtain ⟨atLeast, atMost⟩ := compare?_letter c
  have unchanged : ¬(97 ≤ c.toNat ∧ c.toNat ≤ 122) →
      JavaScript.Value.string (String.singleton c) = .string (String.singleton c.toUpper) :=
    fun outside ↦ by rw [toUpper_of_not_letter outside]
  by_cases lower : 97 ≤ c.toNat
  · by_cases upper : c.toNat ≤ 122
    · refine ⟨_, .conditionalTrue (.andTrue (.compare .literal evaluated
        (atLeast.trans (by simp [lower]))) (.compare evaluated .literal
          ((atMost lower).trans (by simp [upper]))))
        (.method evaluated rfl .nil (.stringToUpperCase (by simp; omega))), ?_⟩
      change _ = JavaScript.Value.string (String.singleton c.toUpper)
      congr 1; apply String.ext; simp [String.toList_map]
    · exact ⟨_, .conditionalFalse (.andTrue (.compare .literal evaluated
        (atLeast.trans (by simp [lower]))) (.compare evaluated .literal
          ((atMost lower).trans (by simp [upper])))) evaluated, unchanged (by omega)⟩
  · exact ⟨_, .conditionalFalse (.andFalse (.compare .literal evaluated
      (atLeast.trans (by simp [lower])))) evaluated, unchanged (by omega)⟩

/-- A callback that negates a predicate failing somewhere on a list finds the length of the prefix
of the elements of which the predicate holds, and the elements that represent the list up to that
index represent the prefix. -/
private theorem findsIndex_of_forall₂ {item : SemanticType} {callback whole : Value}
    {p : item.Denotation interpretation.types → Bool}
    (called : ∀ argument x, Represents host representation item argument x → ∀ extra,
      Calls host callback .undefined (argument :: extra) (.boolean (!p x))) :
    ∀ {index : ℕ} {values : List Value} {xs : List (item.Denotation interpretation.types)},
      List.Forall₂ (Represents host representation item) values xs → xs.all p = false →
      ∃ found, FindsIndex host callback whole index values (index + found) ∧
        List.Forall₂ (Represents host representation item) (values.take found) (xs.takeWhile p)
  | _, _, _, .nil, failed => by simp at failed
  | index, value :: _, x :: _, .cons represents rest, failed => by
    cases holds : p x
    · refine ⟨0, ?_, by simp [holds]⟩
      simpa using FindsIndex.found (rest := _)
        (by simpa [holds] using called value x represents [.number index, whole])
    · obtain ⟨found, foundRest, prefixRepresents⟩ :=
        findsIndex_of_forall₂ (index := index + 1) (whole := whole) called rest
          (by simpa [holds] using failed)
      exact ⟨found + 1, .next
        (by simpa [holds] using called value x represents [.number index, whole])
        (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using foundRest),
        by simpa [holds] using List.Forall₂.cons represents prefixRepresents⟩

/-- The prefix of a list of whose elements a predicate holds throughout is the list. -/
private theorem takeWhile_of_all {α : Type} {p : α → Bool} :
    ∀ {xs : List α}, xs.all p = true → xs.takeWhile p = xs
  | [], _ => rfl
  | _ :: _, holds => by
    simp only [List.all_cons, Bool.and_eq_true] at holds
    simp [List.takeWhile, holds.1, takeWhile_of_all holds.2]

/-- The rule of the prefix of a list of whose elements a predicate holds calls its closed
{lit}`every`, {lit}`slice`, and {lit}`findIndex` helper, so its assumption holds in the model. -/
theorem assumption_arrayTakeWhile : Assumption host representation .arrayTakeWhile := by
  intro i t _ _ h env
  rcases i with _ | _ <;> cases t <;> cases h
  rename_i item
  intro _ p ⟨predVal, predicate, predicateRepresents⟩ _ xs ⟨_, listed, listRepresents⟩ _ w
  cases writes_eq (primitive := .arrayTakeWhile) rfl w
  obtain ⟨values, rfl, bound, all⟩ := listRepresents
  have called := calls_predicate host representation predicateRepresents
  let innerEnv : Environment := [("predicate", predVal), ("values", .array values)] ++ env
  have valsEval : Evaluates host innerEnv (.identifier "values") (.array values) := .identifier rfl
  have every : Evaluates host innerEnv
      (.call (.member (.identifier "values") "every") [.identifier "predicate"])
      (.boolean ((xs : List _).all p)) :=
    .method valsEval rfl (.cons (.identifier rfl) .nil)
      (.arrayEvery (every_of_forall₂ host representation (index := 0) called all))
  have wrap : ∀ {body result}, Evaluates host innerEnv body result →
      Evaluates host env (.call (.arrow [.mk .inferred "A" none none]
        [.mk (.identifier "values") (some (.reference (.identifier "ReadonlyArray")
          [.reference (.identifier "A") []])),
         .mk (.identifier "predicate") (some (.function []
          [.mk (.identifier "value") (some (.reference (.identifier "A") []))]
          (.keyword .boolean)))] .inline none (.expression body)) [_, _]) result :=
    fun evalBody ↦
      .call (fun _ _ h ↦ nomatch h) (fun _ h ↦ nomatch h) .arrow
        (.cons listed (.cons predicate .nil))
        (.closure (bound := [("predicate", predVal), ("values", .array values)])
          (by simp [bindParameters?, bind?]) (.expression evalBody))
  cases holds : (xs : List _).all p
  · have negated : ∀ argument x, Represents host representation item argument x → ∀ extra,
        Calls host (.closure innerEnv [.mk (.identifier "value") none]
          (.expression (.not (.call (.identifier "predicate") [.identifier "value"]))))
          .undefined (argument :: extra) (.boolean (!p x)) :=
      fun argument x represents _ ↦
        .closure (bound := [("value", argument)]) (by simp [bindParameters?, bind?])
          (.expression (.not (.call (fun _ _ h ↦ nomatch h) (fun _ h ↦ nomatch h)
            (.identifier rfl) (.cons (.identifier rfl) .nil) (called argument x represents []))))
    obtain ⟨found, foundIdx, prefixRepresents⟩ :=
      findsIndex_of_forall₂ host representation (index := 0) (whole := .array values)
        negated all holds
    refine ⟨_, wrap (.conditionalFalse (holds ▸ every) (.method valsEval rfl
      (.cons .literal (.cons (.method valsEval rfl (.cons .arrow .nil)
        (.arrayFindIndex (by simpa using foundIdx))) .nil)) (.arraySlice bound))),
      _, rfl, by simpa using (List.length_take_le' found values).trans_lt bound,
      by simpa [Primitive.denote] using prefixRepresents⟩
  · exact ⟨_, wrap (.conditionalTrue (holds ▸ every) valsEval), values, rfl, bound,
      by simpa [Primitive.denote, takeWhile_of_all holds] using all⟩

/-- Gives the primitives whose assumptions the certificate proves directly from the JavaScript
model. -/
def provedPrimitives : List Primitive :=
  [.booleanTrue, .booleanFalse, .booleanAnd, .booleanNot, .naturalLessEqual, .characterEquals,
    .characterNotEquals, .booleanOr, .booleanCond, .booleanImplies, .booleanExclusiveOr,
    .booleanEquivalent, .booleanDifference, .arrayLength, .naturalEquals, .naturalNotEquals,
    .naturalLessThan, .naturalSub, .naturalMin, .naturalMax, .arrayEvery, .arrayContains,
    .arrayMap, .stringOfCharacters, .characterToUpper, .stringCharacters, .arrayTakeWhile,
    .arrayFoldl, .naturalMod]

/-- Every primitive in {name}`provedPrimitives` satisfies its assumption in the JavaScript model. -/
theorem assumption_of_proved {primitive : Primitive} (h : primitive ∈ provedPrimitives) :
    Assumption host representation primitive := by
  simp only [provedPrimitives, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [assumption_booleanTrue host representation, assumption_booleanFalse host representation,
    assumption_booleanAnd host representation, assumption_booleanNot host representation,
    assumption_naturalLessEqual host representation, assumption_characterEquals host representation,
    assumption_characterNotEquals host representation, assumption_booleanOr host representation,
    assumption_booleanCond host representation, assumption_booleanImplies host representation,
    assumption_booleanExclusiveOr host representation,
    assumption_booleanEquivalent host representation,
    assumption_booleanDifference host representation, assumption_arrayLength host representation,
    assumption_naturalEquals host representation, assumption_naturalNotEquals host representation,
    assumption_naturalLessThan host representation, assumption_naturalSub host representation,
    assumption_naturalMin host representation, assumption_naturalMax host representation,
    assumption_arrayEvery host representation, assumption_arrayContains host representation,
    assumption_arrayMap host representation, assumption_stringOfCharacters host representation,
    assumption_characterToUpper host representation,
    assumption_stringCharacters host representation,
    assumption_arrayTakeWhile host representation, assumption_arrayFoldl host representation,
    assumption_naturalMod host representation]

/-- Gives the primitives whose assumptions the assumption of a primitive follows from: the three
that the rule of the total quotient of two rational numbers composes, and the primitive itself
otherwise. -/
def grounds : Primitive → List Primitive
  | .rationalQuotient => [.optionGetD, .rationalDivide, .rationalLiteral]
  | primitive => [primitive]

/-- A primitive satisfies its assumption wherever every primitive that it rests on and whose
assumption the model does not prove satisfies its own. -/
theorem assumption_of_grounds {primitive : Primitive}
    (grounded : ∀ ground ∈ grounds primitive, ground ∉ provedPrimitives →
      Assumption host representation ground) :
    Assumption host representation primitive := by
  have holds : ∀ ground ∈ grounds primitive, Assumption host representation ground :=
    fun ground member ↦ if proved : ground ∈ provedPrimitives then
      assumption_of_proved host representation proved else grounded ground member proved
  cases primitive
  case rationalQuotient =>
    exact assumption_rationalQuotient host representation (holds _ (by simp [grounds]))
      (holds _ (by simp [grounds])) (holds _ (by simp [grounds]))
  all_goals exact holds _ (by simp [grounds])

end Translator.Certificate

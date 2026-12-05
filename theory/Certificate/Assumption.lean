/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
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
every primitive of the covered fragment, the assumption of its rule of Effect as a proposition:
that the expression that its template takes at the expressions of the arguments evaluates to a
value that represents the meaning of the primitive at the values that those expressions represent.
The module proves the assumption of every rule whose template is an operator or a literal of
JavaScript from the model alone, and derives {name}`Translator.Core.Primitive.rationalQuotient`
from its component assumptions.

## Implementation Notes

A rational number, an option, a sum, and a structure are values of the host, as Effect makes them
and the model never looks into them, so what they represent is a relation that the representation
gives, the option and the sum by the values that they hold, and every other type of the covered
fragment is represented by the values of JavaScript that the translator writes for it: a boolean, a
natural number as a number, a string, a character as the string of its code point, the one value
of the type of one value as {lit}`undefined`, a list as an array, and a pair without names as an
array of two elements. A pair that names its fields and a record are represented by every value
whose properties of those names represent the fields, whatever else it holds, as the lowering writes
them as objects and a constructor of a kind of system may give a value of its own. A type parameter
and a computation are represented as the representation gives, a computation by a relation that
lifts what represents its values, as the model of JavaScript holds no runtime of Effect. A stream, a
sequence, a resumption, and a stream or a resumption in a monad are values of the host that the
host observes by their prefixes alone: every prefix that the host takes of the value, or that a
computation of the host collects, represents the prefix of the meaning, as a value of the host is
observed and never compared whole. What represents a stream and a sequence is a value of the host by
the relation as well, as a function that a stream pipes into tells the stream apart from
{lit}`undefined`.

A function is represented by every value whose call, with any value of {lit}`this` and any further
arguments after its parameters, gives a value that represents the value of the function at values
that its arguments represent, as a function of Effect calls a function that it is given with
further arguments, such as the index of an element, and an arrow function ignores them. A function
of the theory that takes several parameters is called with all its arguments at once, which a
representation of a call states apart.

An assumption speaks of the expressions of the arguments and of the meaning of a primitive that
{name}`Translator.Core.Primitive.denote` gives, via {name}`Translator.Core.Primitive.signature?`,
so it states the sentence of its rule in the terms of the meaning of the core, and holds of every
semantic type that the primitive takes. An assumption of an operation of a monad, and of a stream
or a resumption in a monad, speaks of the monad of the interpretation and its instance, whichever
they are, so what a computation of Effect is lies in the representation alone, which lifts what
represents the values of a computation.

A primitive outside the covered fragment has no assumption that would hold, as no value represents
its meaning, so its assumption is the proposition that is false.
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
  | .string, value, x => value = .string x
  | .boolean, value, x => value = .boolean x
  | .unit, value, _ => value = .undefined
  | .character, value, x => value = .string (String.singleton x)
  | .natural, value, x => value = .number x
  | .named reference, value, x => representation.structures reference value x
  | .option item, value, x =>
    ∃ inner, representation.option value inner ∧ Option.Rel (Represents item) inner x
  | .array item, value, x =>
    ∃ elements, value = .array elements ∧ List.Forall₂ (Represents item) elements x
  | .product none first second, value, x =>
    ∃ firstValue secondValue, value = .array [firstValue, secondValue] ∧
      Represents first firstValue x.1 ∧ Represents second secondValue x.2
  | .sum left right, value, x =>
    ∃ inner, representation.result value inner ∧
      Sum.LiftRel (Represents left) (Represents right) inner x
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
parameters (and any trailing arguments where {lit}`trailing` holds), gives a value that satisfies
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

/-- Tells whether an expression evaluates in an environment to a value that represents a value of
Lean of a semantic type. -/
def Computes (environment : Environment) (expression : TypeScript.Expression) (type : SemanticType)
    (x : type.Denotation interpretation.types) : Prop :=
  ∃ value, Evaluates host environment expression value ∧ Represents host representation type value x

/-- Tells whether an environment binds every variable of a context to a value that represents its
value. -/
def RepresentsContext (environment : Environment) (context : Context)
    (values : context.Denotation interpretation.types) : Prop :=
  ∀ name type value, context.lookup? interpretation.types name = some ⟨type, value⟩ →
    ∃ bound, environment.lookup name = some bound ∧
      Represents host representation type bound (value values)

/-- Tells whether the properties of an object, in order, represent the values of the fields of a
structure, each by the name of its field. -/
def RepresentsFields : List (String × Value) → (fields : Context) →
    fields.Denotation interpretation.types → Prop
  | [], [], _ => True
  | (name, value) :: values, (field, type) :: fields, x =>
    name = field ∧ Represents host representation type value x.1 ∧
      RepresentsFields values fields x.2
  | _, _, _ => False

/-- Tells whether a function, called with all of its arguments at once (without trailing
arguments) and any value of {lit}`this`, gives a value that represents the value of a function of
Lean at the values that the arguments represent. -/
abbrev RepresentsCall (function : Value) (domains : SemanticTypes) (codomain : SemanticType)
    (f : domains.Denotation interpretation.types (codomain.Denotation interpretation.types)) :
    Prop :=
  RepresentsFunction host representation domains false function [] codomain
    (Represents host representation codomain) f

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
  else if primitive.covered then
    ∀ inferred type domains operation,
      primitive.signature? interpretation inferred type = some ⟨domains, operation⟩ →
      ∀ environment, ComputesOp host representation primitive environment domains type
        operation []
  else False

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

/-- The rule of the boolean that holds writes the literal {lit}`true`, so its assumption holds in
the model. -/
theorem assumption_booleanTrue : Assumption host representation .booleanTrue := by
  intro inferred type domains operation h environment
  cases inferred <;> cases type <;> cases h
  intro expr writes
  have inst := writes_eq (primitive := .booleanTrue) rfl writes
  cases inst; exact ⟨_, .literal, rfl⟩

/-- The rule of the boolean that does not hold writes the literal {lit}`false`, so its assumption
holds in the model. -/
theorem assumption_booleanFalse : Assumption host representation .booleanFalse := by
  intro inferred type domains operation h environment
  cases inferred <;> cases type <;> cases h
  intro expr writes
  have inst := writes_eq (primitive := .booleanFalse) rfl writes
  cases inst; exact ⟨_, .literal, rfl⟩

/-- The rule of the conjunction of two booleans writes {lit}`&&`, so its assumption holds in the
model. -/
theorem assumption_booleanAnd : Assumption host representation .booleanAnd := by
  intro inferred type domains operation h environment
  cases inferred <;> cases type <;> cases h
  intro left x ⟨lVal, lEval, lRep⟩ right y ⟨rVal, rEval, rRep⟩ expr writes
  have inst := writes_eq (primitive := .booleanAnd) rfl writes
  cases inst; obtain rfl : lVal = .boolean x := lRep
  cases x
  · exact ⟨_, .andFalse lEval, rfl⟩
  · exact ⟨_, .andTrue lEval rEval, rRep⟩

/-- The rule of the disjunction of two booleans writes {lit}`||`, so its assumption holds in the
model. -/
theorem assumption_booleanOr : Assumption host representation .booleanOr := by
  intro inferred type domains operation h environment
  cases inferred <;> cases type <;> cases h
  intro left x ⟨lVal, lEval, lRep⟩ right y ⟨rVal, rEval, rRep⟩ expr writes
  have inst := writes_eq (primitive := .booleanOr) rfl writes
  cases inst; obtain rfl : lVal = .boolean x := lRep
  cases x
  · exact ⟨_, .orFalse lEval rEval, rRep⟩
  · exact ⟨_, .orTrue lEval, rfl⟩

/-- The rule of the choice of two values by a boolean writes {lit}`? :`, so its assumption holds in
the model. -/
theorem assumption_booleanCond : Assumption host representation .booleanCond := by
  intro inferred type domains operation h environment
  cases inferred <;> cases h
  intro cond c ⟨cVal, cEval, cRep⟩ whenTrue x ⟨tVal, tEval, tRep⟩ whenFalse y ⟨fVal, fEval, fRep⟩
    expr writes
  have inst := writes_eq (primitive := .booleanCond) rfl writes
  cases inst; obtain rfl : cVal = .boolean c := cRep
  cases c
  · exact ⟨_, .conditionalFalse cEval fEval, fRep⟩
  · exact ⟨_, .conditionalTrue cEval tEval, tRep⟩

/-- The rule of the negation of a boolean writes {lit}`!`, so its assumption holds in the model. -/
theorem assumption_booleanNot : Assumption host representation .booleanNot := by
  intro inferred type domains operation h environment
  cases inferred <;> cases type <;> cases h
  intro boolean x ⟨value, eval, rep⟩ expr writes
  have inst := writes_eq (primitive := .booleanNot) rfl writes
  cases inst; obtain rfl : value = .boolean x := rep
  exact ⟨_, .not eval, rfl⟩

/-- The rule of the material implication of two booleans writes {lit}`!a || b`, so its assumption
holds in the model. -/
theorem assumption_booleanImplies : Assumption host representation .booleanImplies := by
  intro inferred type domains operation h environment
  cases inferred <;> cases type <;> cases h
  intro left x ⟨lVal, lEval, lRep⟩ right y ⟨rVal, rEval, rRep⟩ expr writes
  have inst := writes_eq (primitive := .booleanImplies) rfl writes
  cases inst; obtain rfl : lVal = .boolean x := lRep; obtain rfl : rVal = .boolean y := rRep
  cases x
  · exact ⟨_, .orTrue (.not lEval), congrArg JavaScript.Value.boolean (by cases y <;> decide)⟩
  · exact ⟨_, .orFalse (.not lEval) rEval,
      congrArg JavaScript.Value.boolean (by cases y <;> decide)⟩

/-- A binary comparison operator whose result in JavaScript matches its denotation computes the
operation. -/
private theorem computesOp_compare {primitive : Primitive} {domain : SemanticType}
    {operator : TypeScript.BinaryOperator}
    {f : domain.Denotation interpretation.types → domain.Denotation interpretation.types → Bool}
    {environment : Environment}
    (ruled : ∃ trust, Effect.rule primitive =
      .implemented (.binary operator (.argument 0) (.argument 1)) trust)
    (agrees : ∀ (x y : domain.Denotation interpretation.types) lv rv,
      Represents host representation domain lv x → Represents host representation domain rv y →
      JavaScript.compare? operator lv rv = some (f x y)) :
    ComputesOp host representation primitive environment (.ofList [domain, domain]) .boolean f
      [] := by
  intro left x ⟨lVal, lEval, lRep⟩ right y ⟨rVal, rEval, rRep⟩ expr writes
  obtain ⟨_, r⟩ := ruled
  have inst := writes_eq r writes
  cases inst
  exact ⟨_, .compare lEval rEval (agrees x y lVal rVal lRep rRep), rfl⟩

/-- The rule of the exclusive or of two booleans writes {lit}`!==`, so its assumption holds in the
model. -/
theorem assumption_booleanExclusiveOr : Assumption host representation .booleanExclusiveOr := by
  intro inferred type domains operation h environment
  cases inferred <;> cases type <;> cases h
  exact computesOp_compare host representation ⟨_, rfl⟩ fun (x y : Bool) _ _ lRep rRep ↦ by
    obtain rfl := lRep; obtain rfl := rRep; cases x <;> cases y <;> rfl

/-- The rule of the equivalence of two booleans writes {lit}`===`, so its assumption holds in the
model. -/
theorem assumption_booleanEquivalent : Assumption host representation .booleanEquivalent := by
  intro inferred type domains operation h environment
  cases inferred <;> cases type <;> cases h
  exact computesOp_compare host representation ⟨_, rfl⟩ fun (x y : Bool) _ _ lRep rRep ↦ by
    obtain rfl := lRep; obtain rfl := rRep; cases x <;> cases y <;> rfl

/-- The rule of the difference of two booleans writes {lit}`a && !b`, so its assumption holds in
the model. -/
theorem assumption_booleanDifference : Assumption host representation .booleanDifference := by
  intro inferred type domains operation h environment
  cases inferred <;> cases type <;> cases h
  intro left x ⟨leftValue, leftEvaluates, leftRepresents⟩ right y
    ⟨rightValue, rightEvaluates, rightRepresents⟩ expression writes
  have instantiated := writes_eq (primitive := .booleanDifference) rfl writes
  cases instantiated
  obtain rfl : leftValue = .boolean x := leftRepresents
  obtain rfl : rightValue = .boolean y := rightRepresents
  cases x
  · exact ⟨_, .andFalse leftEvaluates, congrArg JavaScript.Value.boolean (by cases y <;> decide)⟩
  · exact ⟨_, .andTrue leftEvaluates (.not rightEvaluates),
      congrArg JavaScript.Value.boolean (by cases y <;> decide)⟩

/-- The rule of the order of two natural numbers writes {lit}`<=`, so its assumption holds in the
model. -/
theorem assumption_naturalLessEqual : Assumption host representation .naturalLessEqual := by
  intro inferred type domains operation h environment
  cases inferred <;> cases type <;> cases h
  exact computesOp_compare host representation ⟨_, rfl⟩ fun _ _ _ _ lRep rRep ↦ by
    obtain rfl := lRep; obtain rfl := rRep; rfl

/-- The rule of the equality of two characters writes {lit}`===`, so its assumption holds in the
model. -/
theorem assumption_characterEquals : Assumption host representation .characterEquals := by
  intro inferred type domains operation h environment
  cases inferred <;> cases type <;> cases h
  exact computesOp_compare host representation ⟨_, rfl⟩ fun (x y : Char) _ _ lRep rRep ↦ by
    obtain rfl := lRep; obtain rfl := rRep
    change some (String.singleton x == String.singleton y) = some (x == y)
    simp [String.singleton_inj]

/-- The rule of the inequality of two characters writes {lit}`!==`, so its assumption holds in the
model. -/
theorem assumption_characterNotEquals : Assumption host representation .characterNotEquals := by
  intro inferred type domains operation h environment
  cases inferred <;> cases type <;> cases h
  exact computesOp_compare host representation ⟨_, rfl⟩ fun (x y : Char) _ _ lRep rRep ↦ by
    obtain rfl := lRep; obtain rfl := rRep
    change some (!(String.singleton x == String.singleton y)) = some (x != y)
    by_cases same : x = y
    · simp [same]
    · have differ : String.singleton x ≠ String.singleton y := fun eq ↦
        same (String.singleton_inj.mp eq)
      rw [beq_eq_false_iff_ne.mpr differ, bne_iff_ne.mpr same]; rfl

/-- The rule of the total quotient of two rational numbers composes {name}`Primitive.optionGetD`,
{name}`Primitive.rationalDivide`, and {name}`Primitive.rationalLiteral`, so its assumption follows
from theirs. -/
theorem assumption_rationalQuotient
    (getD : Assumption host representation .optionGetD)
    (divide : Assumption host representation .rationalDivide)
    (literal : Assumption host representation .rationalLiteral) :
    Assumption host representation .rationalQuotient := by
  intro inferred type domains operation h environment
  cases inferred <;> cases type <;> cases h
  intro left (x : ℚ) leftComputes right (y : ℚ) rightComputes expr writes
  have inst := writes_eq (primitive := .rationalQuotient) rfl writes
  cases inst
  have divComputes := divide [] (.option .rational) _ _ rfl environment left x leftComputes
    right y rightComputes _ ⟨_, _, rfl, rfl⟩
  have zeroComputes := literal environment 0 _ ⟨_, _, rfl, rfl⟩
  have total : Primitive.denote.{0} .optionGetD _ ((Primitive.denote.{0} .rationalDivide).down x y)
      ((Primitive.denote.{0} .rationalLiteral).down 0) =
      (Primitive.denote.{0} .rationalQuotient).down x y := by
    change (Rat.div? x y).getD ((0 : ℕ) : Rat) = (x / y : Rat)
    unfold Rat.div?
    split <;> simp [*, Rat.div_def, Rat.inv_def]
  exact total ▸ getD [] .rational _ _ rfl environment _ _ divComputes _ _ zeroComputes _
    ⟨_, _, rfl, rfl⟩

end Translator.Certificate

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

The module defines what a value of JavaScript represents: the value of Lean of a simple type that
it stands for, the data of Effect and the structures of the theory by a representation that the
assumptions constrain and the rest by their values in JavaScript, and, for every primitive of the
simple fragment, the assumption of its rule of Effect as a proposition: that the expression that
its template takes at the expressions of the arguments evaluates to a value that represents the
meaning of the primitive at the values that those expressions represent. The module proves the
assumption of every rule whose template is an operator or a literal of JavaScript from the model
alone.

## Implementation Notes

A rational number, an option, a sum, and a structure are values of the host, as Effect makes them
and the model never looks into them, so what they represent is a relation that the representation
gives, the option and the sum by the values that they hold, and every other simple type is
represented by the values of JavaScript that the translator writes for it: a boolean, a natural
number as a number, a string, a character as the string of its code point, the one value of the
type of one value as `undefined`, a list as an array, and a pair as an array of two elements.

A function is represented by every value whose call, with any value of `this` and any further
arguments after its first, gives a value that represents the value of the function at a value that
its first argument represents, as a function of Effect calls a function that it is given with
further arguments, such as the index of an element, and an arrow function ignores them. A function
of the theory that takes several parameters is called with all its arguments at once, which a
representation of a call states apart.

An assumption speaks of the expressions of the arguments rather than of their values, as the
template of a rule may merge an argument that is an arrow function into a function of two
parameters, a change of the syntax of the argument rather than of its value. An assumption speaks
of the meaning of a primitive that `Primitive.denote` gives, so it states the sentence of its rule
in the terms of the meaning of the core, and holds of every simple type that the primitive takes.

A primitive outside the simple fragment has no assumption that would hold, as no term that names it
has a meaning, so its assumption is the proposition that is false.
-/

@[expose] public section

namespace Translator.Certificate

open Core hiding Value
open JavaScript

/-- The values of the host that represent the data of Effect and the structures of the theory. -/
structure Representation (interpretation : Interpretation) where
  /-- The rational number of Lean that a value represents. -/
  rational : Value → ℚ → Prop
  /-- The option of values that a value holds. -/
  option : Value → Option Value → Prop
  /-- The sum of values that a value holds, the failure of a result as the left summand. -/
  result : Value → Value ⊕ Value → Prop
  /-- The structure of the theory that a value represents. -/
  structures : (reference : Reference) → Value → interpretation.types reference → Prop

variable {interpretation : Interpretation} (host : Host)
  (representation : Representation interpretation)

/-- Tells whether a value of JavaScript represents a value of Lean of a simple type. -/
def Represents : (type : SimpleType) → Value → type.Denotation interpretation.types → Prop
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
  | .product first second, value, x =>
    ∃ firstValue secondValue, value = .array [firstValue, secondValue] ∧
      Represents first firstValue x.1 ∧ Represents second secondValue x.2
  | .sum left right, value, x =>
    ∃ inner, representation.result value inner ∧
      Sum.LiftRel (Represents left) (Represents right) inner x
  | .function domain codomain, value, f =>
    ∀ this argument x rest, Represents domain argument x →
      ∃ result, Calls host value this (argument :: rest) result ∧ Represents codomain result (f x)

/-- Tells whether an expression evaluates in an environment to a value that represents a value of
Lean of a simple type. -/
def Computes (environment : Environment) (expression : TypeScript.Expression) (type : SimpleType)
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

/-- Tells whether a function, called with arguments and then with as many more as the arity, with
any value of `this`, gives a value that represents the value of a function of Lean at the values
that the further arguments represent. -/
def RepresentsCall (function : Value) (arguments : List Value) :
    ℕ → (type : SimpleType) → type.Denotation interpretation.types → Prop
  | 0, type, x => ∀ this, ∃ result, Calls host function this arguments result ∧
    Represents host representation type result x
  | arity + 1, .function domain codomain, f => ∀ argument x,
    Represents host representation domain argument x →
      RepresentsCall function (arguments ++ [argument]) arity codomain (f x)
  | _ + 1, _, _ => False

/-- Tells whether the rule of Effect writes the application of a primitive to the expressions of
its arguments as an expression. -/
def Writes (primitive : Primitive) (arguments : List TypeScript.Expression)
    (expression : TypeScript.Expression) : Prop :=
  ∃ template trust, Effect.rule primitive = .implemented template trust ∧
    template.instantiate arguments = .ok expression

/-- The assumption of the rule of Effect of a primitive: the expression that it writes evaluates to
a value that represents the meaning of the primitive at the values that the expressions of its
arguments represent, at every simple type that it takes. -/
def Assumption : Primitive → Prop
  | .rationalLiteral => ∀ environment (n : ℕ) expression,
    Writes .rationalLiteral [.literal (.bigInt n)] expression →
    Computes host representation environment expression .rational
      ((Primitive.denote.{0} .rationalLiteral).down n)
  | .rationalNegate => ∀ environment rational x expression,
    Computes host representation environment rational .rational x →
    Writes .rationalNegate [rational] expression →
    Computes host representation environment expression .rational
      ((Primitive.denote.{0} .rationalNegate).down x)
  | .rationalAdd => ∀ environment left right x y expression,
    Computes host representation environment left .rational x →
    Computes host representation environment right .rational y →
    Writes .rationalAdd [left, right] expression →
    Computes host representation environment expression .rational
      ((Primitive.denote.{0} .rationalAdd).down x y)
  | .rationalSubtract => ∀ environment left right x y expression,
    Computes host representation environment left .rational x →
    Computes host representation environment right .rational y →
    Writes .rationalSubtract [left, right] expression →
    Computes host representation environment expression .rational
      ((Primitive.denote.{0} .rationalSubtract).down x y)
  | .rationalMultiply => ∀ environment left right x y expression,
    Computes host representation environment left .rational x →
    Computes host representation environment right .rational y →
    Writes .rationalMultiply [left, right] expression →
    Computes host representation environment expression .rational
      ((Primitive.denote.{0} .rationalMultiply).down x y)
  | .rationalDivide => ∀ environment left right x y expression,
    Computes host representation environment left .rational x →
    Computes host representation environment right .rational y →
    Writes .rationalDivide [left, right] expression →
    Computes host representation environment expression (.option .rational)
      ((Primitive.denote.{0} .rationalDivide).down x y)
  | .optionSome => ∀ item environment value x expression,
    Computes host representation environment value item x →
    Writes .optionSome [value] expression →
    Computes host representation environment expression (.option item)
      (Primitive.denote.{0} .optionSome _ x)
  | .optionNone => ∀ item environment expression,
    Writes .optionNone [] expression →
    Computes host representation environment expression (.option item)
      (Primitive.denote.{0} .optionNone (item.Denotation interpretation.types))
  | .optionMap => ∀ domain codomain environment function option f o expression,
    Computes host representation environment function (.function domain codomain) f →
    Computes host representation environment option (.option domain) o →
    Writes .optionMap [function, option] expression →
    Computes host representation environment expression (.option codomain)
      (Primitive.denote.{0} .optionMap _ _ f o)
  | .optionMap₂ => ∀ first second codomain environment function left right f x y expression,
    Computes host representation environment function
      (.function first (.function second codomain)) f →
    Computes host representation environment left (.option first) x →
    Computes host representation environment right (.option second) y →
    Writes .optionMap₂ [function, left, right] expression →
    Computes host representation environment expression (.option codomain)
      (Primitive.denote.{0} .optionMap₂ _ _ _ f x y)
  | .optionGetD => ∀ type environment option default o x expression,
    Computes host representation environment option (.option type) o →
    Computes host representation environment default type x →
    Writes .optionGetD [option, default] expression →
    Computes host representation environment expression type
      (Primitive.denote.{0} .optionGetD _ o x)
  | .optionAny => ∀ item environment predicate option p o expression,
    Computes host representation environment predicate (.function item .boolean) p →
    Computes host representation environment option (.option item) o →
    Writes .optionAny [predicate, option] expression →
    Computes host representation environment expression .boolean
      (Primitive.denote.{0} .optionAny _ p o)
  | .sumLeft => ∀ left right environment value x expression,
    Computes host representation environment value left x →
    Writes .sumLeft [value] expression →
    Computes host representation environment expression (.sum left right)
      (Primitive.denote.{0} .sumLeft _ (right.Denotation interpretation.types) x)
  | .sumRight => ∀ left right environment value x expression,
    Computes host representation environment value right x →
    Writes .sumRight [value] expression →
    Computes host representation environment expression (.sum left right)
      (Primitive.denote.{0} .sumRight (left.Denotation interpretation.types) _ x)
  | .sumGetRight => ∀ left right environment sum s expression,
    Computes host representation environment sum (.sum left right) s →
    Writes .sumGetRight [sum] expression →
    Computes host representation environment expression (.option right)
      (Primitive.denote.{0} .sumGetRight _ _ s)
  | .sumMap => ∀ left domain codomain environment function sum f s expression,
    Computes host representation environment function (.function domain codomain) f →
    Computes host representation environment sum (.sum left domain) s →
    Writes .sumMap [function, sum] expression →
    Computes host representation environment expression (.sum left codomain)
      (Primitive.denote.{0} .sumMap _ _ _ f s)
  | .booleanTrue => ∀ environment expression,
    Writes .booleanTrue [] expression →
    Computes host representation environment expression .boolean
      (Primitive.denote.{0} .booleanTrue).down
  | .booleanFalse => ∀ environment expression,
    Writes .booleanFalse [] expression →
    Computes host representation environment expression .boolean
      (Primitive.denote.{0} .booleanFalse).down
  | .booleanAnd => ∀ environment left right x y expression,
    Computes host representation environment left .boolean x →
    Computes host representation environment right .boolean y →
    Writes .booleanAnd [left, right] expression →
    Computes host representation environment expression .boolean
      ((Primitive.denote.{0} .booleanAnd).down x y)
  | .booleanNot => ∀ environment boolean x expression,
    Computes host representation environment boolean .boolean x →
    Writes .booleanNot [boolean] expression →
    Computes host representation environment expression .boolean
      ((Primitive.denote.{0} .booleanNot).down x)
  | .naturalLessEqual => ∀ environment left right x y expression,
    Computes host representation environment left .natural x →
    Computes host representation environment right .natural y →
    Writes .naturalLessEqual [left, right] expression →
    Computes host representation environment expression .boolean
      (@decide ((Primitive.denote.{0} .naturalLessEqual).down x y) (Nat.decLe x y))
  | .stringCharacters => ∀ environment string x expression,
    Computes host representation environment string .string x →
    Writes .stringCharacters [string] expression →
    Computes host representation environment expression (.array .character)
      ((Primitive.denote.{0} .stringCharacters).down x)
  | .stringOfCharacters => ∀ environment characters x expression,
    Computes host representation environment characters (.array .character) x →
    Writes .stringOfCharacters [characters] expression →
    Computes host representation environment expression .string
      ((Primitive.denote.{0} .stringOfCharacters).down x)
  | .characterToUpper => ∀ environment letter x expression,
    Computes host representation environment letter .character x →
    Writes .characterToUpper [letter] expression →
    Computes host representation environment expression .character
      ((Primitive.denote.{0} .characterToUpper).down x)
  | .characterEquals => ∀ environment left right x y expression,
    Computes host representation environment left .character x →
    Computes host representation environment right .character y →
    Writes .characterEquals [left, right] expression →
    Computes host representation environment expression .boolean
      ((Primitive.denote.{0} .characterEquals).down x y)
  | .characterNotEquals => ∀ environment left right x y expression,
    Computes host representation environment left .character x →
    Computes host representation environment right .character y →
    Writes .characterNotEquals [left, right] expression →
    Computes host representation environment expression .boolean
      ((Primitive.denote.{0} .characterNotEquals).down x y)
  | .arrayLength => ∀ item environment list xs expression,
    Computes host representation environment list (.array item) xs →
    Writes .arrayLength [list] expression →
    Computes host representation environment expression .natural
      (Primitive.denote.{0} .arrayLength _ xs)
  | .arrayEvery => ∀ item environment list predicate xs p expression,
    Computes host representation environment list (.array item) xs →
    Computes host representation environment predicate (.function item .boolean) p →
    Writes .arrayEvery [list, predicate] expression →
    Computes host representation environment expression .boolean
      (Primitive.denote.{0} .arrayEvery _ xs p)
  | .arrayContains => ∀ item (equality : BEq (item.Denotation interpretation.types)),
    item.equality? interpretation.types = some equality →
    ∀ environment list value xs x expression,
    Computes host representation environment list (.array item) xs →
    Computes host representation environment value item x →
    Writes .arrayContains [list, value] expression →
    Computes host representation environment expression .boolean
      (letI := equality; Primitive.denote.{0} .arrayContains (item.Denotation interpretation.types)
        xs x)
  | .arrayHead => ∀ item environment list xs expression,
    Computes host representation environment list (.array item) xs →
    Writes .arrayHead [list] expression →
    Computes host representation environment expression (.option item)
      (Primitive.denote.{0} .arrayHead _ xs)
  | .arrayLast => ∀ item environment list xs expression,
    Computes host representation environment list (.array item) xs →
    Writes .arrayLast [list] expression →
    Computes host representation environment expression (.option item)
      (Primitive.denote.{0} .arrayLast _ xs)
  | .arrayTakeWhile => ∀ item environment predicate list p xs expression,
    Computes host representation environment predicate (.function item .boolean) p →
    Computes host representation environment list (.array item) xs →
    Writes .arrayTakeWhile [predicate, list] expression →
    Computes host representation environment expression (.array item)
      (Primitive.denote.{0} .arrayTakeWhile _ p xs)
  | .arrayMap => ∀ domain codomain environment function list f xs expression,
    Computes host representation environment function (.function domain codomain) f →
    Computes host representation environment list (.array domain) xs →
    Writes .arrayMap [function, list] expression →
    Computes host representation environment expression (.array codomain)
      (Primitive.denote.{0} .arrayMap _ _ f xs)
  | .streamMap | .sequenceMap | .streamZip | .streamCons | .streamTail | .sequenceDestruct
  | .streamConst | .sequenceNil | .sequenceCons | .streamUnfold | .sequenceUnfold
  | .streamMapAccum | .streamScan | .monadPure | .monadMap | .monadBind | .computationFail
  | .monadicStreamUnfold | .monadicStreamUnfoldOption | .monadicStreamMapAccum
  | .monadicStreamScan | .monadicStreamMap | .resumptionUnfold | .monadicResumptionUnfold
  | .monadMap₂ | .resumptionOutputs | .monadicResumptionOutputs => False

/-- The rule of the boolean that holds writes the literal `true`, so its assumption holds in the
model. -/
theorem assumption_booleanTrue : Assumption host representation .booleanTrue := by
  intro environment expression ⟨template, trust, ruled, instantiated⟩
  simp only [Effect.rule, Target.Rule.implemented.injEq] at ruled
  obtain ⟨rfl, rfl⟩ := ruled
  cases instantiated
  exact ⟨_, .literal, rfl⟩

/-- The rule of the boolean that does not hold writes the literal `false`, so its assumption holds
in the model. -/
theorem assumption_booleanFalse : Assumption host representation .booleanFalse := by
  intro environment expression ⟨template, trust, ruled, instantiated⟩
  simp only [Effect.rule, Target.Rule.implemented.injEq] at ruled
  obtain ⟨rfl, rfl⟩ := ruled
  cases instantiated
  exact ⟨_, .literal, rfl⟩

/-- The rule of the conjunction of two booleans writes `&&`, so its assumption holds in the
model. -/
theorem assumption_booleanAnd : Assumption host representation .booleanAnd := by
  intro environment left right x y expression ⟨leftValue, leftEvaluates, leftRepresents⟩
    ⟨rightValue, rightEvaluates, rightRepresents⟩ ⟨template, trust, ruled, instantiated⟩
  simp only [Effect.rule, Target.Rule.implemented.injEq] at ruled
  obtain ⟨rfl, rfl⟩ := ruled
  cases instantiated
  obtain rfl : leftValue = .boolean x := leftRepresents
  cases x
  · exact ⟨_, .andFalse leftEvaluates, rfl⟩
  · exact ⟨_, .andTrue leftEvaluates rightEvaluates, rightRepresents⟩

/-- The rule of the negation of a boolean writes `!`, so its assumption holds in the model. -/
theorem assumption_booleanNot : Assumption host representation .booleanNot := by
  intro environment boolean x expression ⟨value, evaluates, represents⟩
    ⟨template, trust, ruled, instantiated⟩
  simp only [Effect.rule, Target.Rule.implemented.injEq] at ruled
  obtain ⟨rfl, rfl⟩ := ruled
  cases instantiated
  obtain rfl : value = .boolean x := represents
  exact ⟨_, .not evaluates, rfl⟩

/-- The rule of the order of two natural numbers writes `<=`, so its assumption holds in the
model. -/
theorem assumption_naturalLessEqual : Assumption host representation .naturalLessEqual := by
  intro environment left right x y expression ⟨leftValue, leftEvaluates, leftRepresents⟩
    ⟨rightValue, rightEvaluates, rightRepresents⟩ ⟨template, trust, ruled, instantiated⟩
  simp only [Effect.rule, Target.Rule.implemented.injEq] at ruled
  obtain ⟨rfl, rfl⟩ := ruled
  cases instantiated
  obtain rfl : leftValue = .number x := leftRepresents
  obtain rfl : rightValue = .number y := rightRepresents
  exact ⟨_, .compare leftEvaluates rightEvaluates rfl, rfl⟩

/-- The rule of the equality of two characters writes `===`, so its assumption holds in the
model. -/
theorem assumption_characterEquals : Assumption host representation .characterEquals := by
  intro environment left right (x : Char) (y : Char) expression
    ⟨leftValue, leftEvaluates, leftRepresents⟩ ⟨rightValue, rightEvaluates, rightRepresents⟩
    ⟨template, trust, ruled, instantiated⟩
  simp only [Effect.rule, Target.Rule.implemented.injEq] at ruled
  obtain ⟨rfl, rfl⟩ := ruled
  cases instantiated
  obtain rfl : leftValue = .string (String.singleton x) := leftRepresents
  obtain rfl : rightValue = .string (String.singleton y) := rightRepresents
  refine ⟨_, .compare leftEvaluates rightEvaluates rfl, ?_⟩
  change JavaScript.Value.boolean (String.singleton x == String.singleton y) =
    .boolean (x == y)
  simp [String.singleton_inj]

/-- The rule of the inequality of two characters writes `!==`, so its assumption holds in the
model. -/
theorem assumption_characterNotEquals : Assumption host representation .characterNotEquals := by
  intro environment left right (x : Char) (y : Char) expression
    ⟨leftValue, leftEvaluates, leftRepresents⟩ ⟨rightValue, rightEvaluates, rightRepresents⟩
    ⟨template, trust, ruled, instantiated⟩
  simp only [Effect.rule, Target.Rule.implemented.injEq] at ruled
  obtain ⟨rfl, rfl⟩ := ruled
  cases instantiated
  obtain rfl : leftValue = .string (String.singleton x) := leftRepresents
  obtain rfl : rightValue = .string (String.singleton y) := rightRepresents
  refine ⟨_, .compare leftEvaluates rightEvaluates rfl, ?_⟩
  change JavaScript.Value.boolean (!(String.singleton x == String.singleton y)) =
    .boolean (x != y)
  by_cases same : x = y
  · simp [same]
  · have differ : String.singleton x ≠ String.singleton y := fun equal ↦
      same (String.singleton_inj.mp equal)
    rw [beq_eq_false_iff_ne.mpr differ, bne_iff_ne.mpr same]
    rfl

end Translator.Certificate

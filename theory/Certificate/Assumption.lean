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
that the expression that
its template takes at the expressions of the arguments evaluates to a value that represents the
meaning of the primitive at the values that those expressions represent. The module proves the
assumption of every rule whose template is an operator or a literal of JavaScript from the model
alone.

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
arguments after its first, gives a value that represents the value of the function at a value that
its first argument represents, as a function of Effect calls a function that it is given with
further arguments, such as the index of an element, and an arrow function ignores them. A function
of the theory that takes several parameters is called with all its arguments at once, which a
representation of a call states apart.

An assumption speaks of the expressions of the arguments rather than of their values, as the
template of a rule may merge an argument that is an arrow function into a function of two
parameters, a change of the syntax of the argument rather than of its value. An assumption speaks
of the meaning of a primitive that {name}`Translator.Core.Primitive.denote` gives, so it states the
sentence of its rule in the terms of the meaning of the core, and holds of every semantic type that
the primitive takes.
An assumption of an operation of a monad, and of a stream or a resumption in a monad, speaks of the
monad of the interpretation and its instance, whichever they are, so what a computation of Effect
is lies in the representation alone, which lifts what represents the values of a computation.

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
  | .function domain codomain, value, f =>
    ∀ this argument x rest, Represents domain argument x →
      ∃ result, Calls host value this (argument :: rest) result ∧ Represents codomain result (f x)
  | .positional domain rest, value, f =>
    ∀ argument x, Represents domain argument x → RepresentsPositional value [argument] rest (f x)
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

/-- Tells whether a positional function, called with arguments accumulated so far and then the
remaining parameters of a positional function type (with any further trailing arguments), gives a
value that represents the result. -/
def RepresentsPositional (value : Value) (arguments : List Value) :
    (type : SemanticType) → type.Denotation interpretation.types → Prop
  | .positional domain rest, f =>
    ∀ argument x, Represents domain argument x →
      RepresentsPositional value (arguments ++ [argument]) rest (f x)
  | .function domain codomain, f =>
    ∀ this argument x trailing, Represents domain argument x →
      ∃ result, Calls host value this (arguments ++ argument :: trailing) result ∧
        Represents codomain result (f x)
  | _, _ => False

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

/-- Tells whether a function, called with arguments and then with as many more as the arity, with
any value of {lit}`this`, gives a value that represents the value of a function of Lean at the
values that the further arguments represent. -/
def RepresentsCall (function : Value) (arguments : List Value) :
    ℕ → (type : SemanticType) → type.Denotation interpretation.types → Prop
  | 0, type, x => ∀ this, ∃ result, Calls host function this arguments result ∧
    Represents host representation type result x
  | arity + 1, .function domain codomain, f
  | arity + 1, .positional domain codomain, f => ∀ argument x,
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
arguments represent, at every semantic type that it takes. -/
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
  | .rationalQuotient => ∀ environment left right x y expression,
    Computes host representation environment left .rational x →
    Computes host representation environment right .rational y →
    Writes .rationalQuotient [left, right] expression →
    Computes host representation environment expression .rational
      ((Primitive.denote.{0} .rationalQuotient).down x y)
  | .rationalMinimum => ∀ environment left right x y expression,
    Computes host representation environment left .rational x →
    Computes host representation environment right .rational y →
    Writes .rationalMinimum [left, right] expression →
    Computes host representation environment expression .rational
      ((Primitive.denote.{0} .rationalMinimum).down x y)
  | .rationalMaximum => ∀ environment left right x y expression,
    Computes host representation environment left .rational x →
    Computes host representation environment right .rational y →
    Writes .rationalMaximum [left, right] expression →
    Computes host representation environment expression .rational
      ((Primitive.denote.{0} .rationalMaximum).down x y)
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
  | .booleanOr => ∀ environment left right x y expression,
    Computes host representation environment left .boolean x →
    Computes host representation environment right .boolean y →
    Writes .booleanOr [left, right] expression →
    Computes host representation environment expression .boolean
      ((Primitive.denote.{0} .booleanOr).down x y)
  | .rationalLessThan => ∀ environment left right x y expression,
    Computes host representation environment left .rational x →
    Computes host representation environment right .rational y →
    Writes .rationalLessThan [left, right] expression →
    Computes host representation environment expression .boolean
      (@decide ((Primitive.denote.{0} .rationalLessThan).down x y) (Rat.instDecidableLt x y))
  | .rationalLessEqual => ∀ environment left right x y expression,
    Computes host representation environment left .rational x →
    Computes host representation environment right .rational y →
    Writes .rationalLessEqual [left, right] expression →
    Computes host representation environment expression .boolean
      (@decide ((Primitive.denote.{0} .rationalLessEqual).down x y) (Rat.instDecidableLe x y))
  | .rationalEquals => ∀ environment left right x y expression,
    Computes host representation environment left .rational x →
    Computes host representation environment right .rational y →
    Writes .rationalEquals [left, right] expression →
    Computes host representation environment expression .boolean
      (@decide ((Primitive.denote.{0} .rationalEquals).down x y) (instDecidableEqRat x y))
  | .booleanCond => ∀ type environment condition whenTrue whenFalse c x y expression,
    Computes host representation environment condition .boolean c →
    Computes host representation environment whenTrue type x →
    Computes host representation environment whenFalse type y →
    Writes .booleanCond [condition, whenTrue, whenFalse] expression →
    Computes host representation environment expression type
      (Primitive.denote.{0} .booleanCond _ c x y)
  | .booleanNot => ∀ environment boolean x expression,
    Computes host representation environment boolean .boolean x →
    Writes .booleanNot [boolean] expression →
    Computes host representation environment expression .boolean
      ((Primitive.denote.{0} .booleanNot).down x)
  | .booleanImplies => ∀ environment left right x y expression,
    Computes host representation environment left .boolean x →
    Computes host representation environment right .boolean y →
    Writes .booleanImplies [left, right] expression →
    Computes host representation environment expression .boolean
      ((Primitive.denote.{0} .booleanImplies).down x y)
  | .booleanExclusiveOr => ∀ environment left right x y expression,
    Computes host representation environment left .boolean x →
    Computes host representation environment right .boolean y →
    Writes .booleanExclusiveOr [left, right] expression →
    Computes host representation environment expression .boolean
      ((Primitive.denote.{0} .booleanExclusiveOr).down x y)
  | .booleanEquivalent => ∀ environment left right x y expression,
    Computes host representation environment left .boolean x →
    Computes host representation environment right .boolean y →
    Writes .booleanEquivalent [left, right] expression →
    Computes host representation environment expression .boolean
      ((Primitive.denote.{0} .booleanEquivalent).down x y)
  | .booleanDifference => ∀ environment left right x y expression,
    Computes host representation environment left .boolean x →
    Computes host representation environment right .boolean y →
    Writes .booleanDifference [left, right] expression →
    Computes host representation environment expression .boolean
      ((Primitive.denote.{0} .booleanDifference).down x y)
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
  | .streamMap => ∀ domain codomain environment function stream f s expression,
    Computes host representation environment function (.function domain codomain) f →
    Computes host representation environment stream (.stream domain) s →
    Writes .streamMap [function, stream] expression →
    Computes host representation environment expression (.stream codomain)
      (Primitive.denote.{0} .streamMap _ _ f s)
  | .streamMapAccum => ∀ stateType input output environment step state inputs f s xs expression,
    Computes host representation environment step
      (.function stateType (.function input (.product none output stateType))) f →
    Computes host representation environment state stateType s →
    Computes host representation environment inputs (.stream input) xs →
    Writes .streamMapAccum [step, state, inputs] expression →
    Computes host representation environment expression (.stream output)
      (Primitive.denote.{0} .streamMapAccum _ _ _ f s xs)
  | .streamScan => ∀ stateType input environment step state inputs f s xs expression,
    Computes host representation environment step
      (.function stateType (.function input stateType)) f →
    Computes host representation environment state stateType s →
    Computes host representation environment inputs (.stream input) xs →
    Writes .streamScan [step, state, inputs] expression →
    Computes host representation environment expression (.stream stateType)
      (Primitive.denote.{0} .streamScan _ _ f s xs)
  | .streamUnfold => ∀ stateType output environment step state f s expression,
    Computes host representation environment step
      (.function stateType (.product none output stateType)) f →
    Computes host representation environment state stateType s →
    Writes .streamUnfold [step, state] expression →
    Computes host representation environment expression (.stream output)
      (Primitive.denote.{0} .streamUnfold _ _ f s)
  | .sequenceUnfold => ∀ stateType output environment step state f s expression,
    Computes host representation environment step
      (.function stateType (.option (.product none output stateType))) f →
    Computes host representation environment state stateType s →
    Writes .sequenceUnfold [step, state] expression →
    Computes host representation environment expression (.sequence output)
      (Primitive.denote.{0} .sequenceUnfold _ _ f s)
  | .resumptionUnfold => ∀ stateType output result environment step state f s expression,
    Computes host representation environment step
      (.function stateType (.sum result (.product none output stateType))) f →
    Computes host representation environment state stateType s →
    Writes .resumptionUnfold [step, state] expression →
    Computes host representation environment expression (.resumption output result)
      (Primitive.denote.{0} .resumptionUnfold _ _ _ f s)
  | .monadPure => ∀ item environment value x expression,
    Computes host representation environment value item x →
    Writes .monadPure [value] expression →
    Computes host representation environment expression (.monadic item)
      (letI := interpretation.monadInstance;
        Primitive.denote.{0} .monadPure interpretation.types.monad _ x)
  | .monadMap => ∀ domain codomain environment function computation f c expression,
    Computes host representation environment function (.function domain codomain) f →
    Computes host representation environment computation (.monadic domain) c →
    Writes .monadMap [function, computation] expression →
    Computes host representation environment expression (.monadic codomain)
      (letI := interpretation.monadInstance;
        Primitive.denote.{0} .monadMap interpretation.types.monad _ _ f c)
  | .monadBind => ∀ domain codomain environment computation function c f expression,
    Computes host representation environment computation (.monadic domain) c →
    Computes host representation environment function (.function domain (.monadic codomain)) f →
    Writes .monadBind [computation, function] expression →
    Computes host representation environment expression (.monadic codomain)
      (letI := interpretation.monadInstance;
        Primitive.denote.{0} .monadBind interpretation.types.monad _ _ c f)
  | .monadMap₂ => ∀ first second codomain environment function left right f x y expression,
    Computes host representation environment function
      (.function first (.function second codomain)) f →
    Computes host representation environment left (.monadic first) x →
    Computes host representation environment right (.monadic second) y →
    Writes .monadMap₂ [function, left, right] expression →
    Computes host representation environment expression (.monadic codomain)
      (letI := interpretation.monadInstance;
        Primitive.denote.{0} .monadMap₂ interpretation.types.monad _ _ _ f x y)
  | .monadicStreamUnfold => ∀ stateType output environment step state f s expression,
    Computes host representation environment step
      (.function stateType (.monadic (.product none output stateType))) f →
    Computes host representation environment state stateType s →
    Writes .monadicStreamUnfold [step, state] expression →
    Computes host representation environment expression (.monadicStream output)
      (letI := interpretation.monadInstance;
        Primitive.denote.{0} .monadicStreamUnfold interpretation.types.monad _ _ f s)
  | .monadicStreamUnfoldOption => ∀ stateType output environment step state f s expression,
    Computes host representation environment step
      (.function stateType (.monadic (.option (.product none output stateType)))) f →
    Computes host representation environment state stateType s →
    Writes .monadicStreamUnfoldOption [step, state] expression →
    Computes host representation environment expression (.monadicStream output)
      (letI := interpretation.monadInstance;
        Primitive.denote.{0} .monadicStreamUnfoldOption interpretation.types.monad _ _ f s)
  | .monadicStreamMapAccum =>
    ∀ stateType input output environment step state inputs f s xs expression,
    Computes host representation environment step
      (.function stateType (.function input (.monadic (.product none output stateType)))) f →
    Computes host representation environment state stateType s →
    Computes host representation environment inputs (.stream input) xs →
    Writes .monadicStreamMapAccum [step, state, inputs] expression →
    Computes host representation environment expression (.monadicStream output)
      (letI := interpretation.monadInstance;
        Primitive.denote.{0} .monadicStreamMapAccum interpretation.types.monad _ _ _ f s xs)
  | .monadicStreamScan => ∀ stateType input environment step state inputs f s xs expression,
    Computes host representation environment step
      (.function stateType (.function input (.monadic stateType))) f →
    Computes host representation environment state stateType s →
    Computes host representation environment inputs (.stream input) xs →
    Writes .monadicStreamScan [step, state, inputs] expression →
    Computes host representation environment expression (.monadicStream stateType)
      (letI := interpretation.monadInstance;
        Primitive.denote.{0} .monadicStreamScan interpretation.types.monad _ _ f s xs)
  | .monadicStreamMap => ∀ domain codomain environment function stream f s expression,
    Computes host representation environment function (.function domain codomain) f →
    Computes host representation environment stream (.monadicStream domain) s →
    Writes .monadicStreamMap [function, stream] expression →
    Computes host representation environment expression (.monadicStream codomain)
      (letI := interpretation.monadInstance;
        Primitive.denote.{0} .monadicStreamMap interpretation.types.monad _ _ f s)
  | .monadicResumptionUnfold =>
    ∀ stateType output result environment step state f s expression,
    Computes host representation environment step
      (.function stateType (.monadic (.sum result (.product none output stateType)))) f →
    Computes host representation environment state stateType s →
    Writes .monadicResumptionUnfold [step, state] expression →
    Computes host representation environment expression (.monadicResumption output result)
      (letI := interpretation.monadInstance;
        Primitive.denote.{0} .monadicResumptionUnfold interpretation.types.monad _ _ _ f s)
  | .sequenceMap | .streamZip | .streamCons | .streamTail | .sequenceDestruct | .streamConst
  | .sequenceNil | .sequenceCons | .computationFail | .resumptionOutputs
  | .monadicResumptionOutputs => False

/-- The rule of the boolean that holds writes the literal {lit}`true`, so its assumption holds in
the model. -/
theorem assumption_booleanTrue : Assumption host representation .booleanTrue := by
  intro environment expression ⟨template, trust, ruled, instantiated⟩
  simp only [Effect.rule, Target.Rule.implemented.injEq] at ruled
  obtain ⟨rfl, rfl⟩ := ruled
  cases instantiated
  exact ⟨_, .literal, rfl⟩

/-- The rule of the boolean that does not hold writes the literal {lit}`false`, so its assumption
holds in the model. -/
theorem assumption_booleanFalse : Assumption host representation .booleanFalse := by
  intro environment expression ⟨template, trust, ruled, instantiated⟩
  simp only [Effect.rule, Target.Rule.implemented.injEq] at ruled
  obtain ⟨rfl, rfl⟩ := ruled
  cases instantiated
  exact ⟨_, .literal, rfl⟩

/-- The rule of the conjunction of two booleans writes {lit}`&&`, so its assumption holds in the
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

/-- The rule of the disjunction of two booleans writes {lit}`||`, so its assumption holds in the
model. -/
theorem assumption_booleanOr : Assumption host representation .booleanOr := by
  intro environment left right x y expression ⟨leftValue, leftEvaluates, leftRepresents⟩
    ⟨rightValue, rightEvaluates, rightRepresents⟩ ⟨template, trust, ruled, instantiated⟩
  simp only [Effect.rule, Target.Rule.implemented.injEq] at ruled
  obtain ⟨rfl, rfl⟩ := ruled
  cases instantiated
  obtain rfl : leftValue = .boolean x := leftRepresents
  cases x
  · exact ⟨_, .orFalse leftEvaluates rightEvaluates, rightRepresents⟩
  · exact ⟨_, .orTrue leftEvaluates, rfl⟩

/-- The rule of the choice of two values by a boolean writes {lit}`? :`, so its assumption holds in
the model. -/
theorem assumption_booleanCond : Assumption host representation .booleanCond := by
  intro type environment condition whenTrue whenFalse c x y expression
    ⟨conditionValue, conditionEvaluates, conditionRepresents⟩
    ⟨trueValue, trueEvaluates, trueRepresents⟩ ⟨falseValue, falseEvaluates, falseRepresents⟩
    ⟨template, trust, ruled, instantiated⟩
  simp only [Effect.rule, Target.Rule.implemented.injEq] at ruled
  obtain ⟨rfl, rfl⟩ := ruled
  cases instantiated
  obtain rfl : conditionValue = .boolean c := conditionRepresents
  cases c
  · exact ⟨_, .conditionalFalse conditionEvaluates falseEvaluates, falseRepresents⟩
  · exact ⟨_, .conditionalTrue conditionEvaluates trueEvaluates, trueRepresents⟩

/-- The rule of the negation of a boolean writes {lit}`!`, so its assumption holds in the model. -/
theorem assumption_booleanNot : Assumption host representation .booleanNot := by
  intro environment boolean x expression ⟨value, evaluates, represents⟩
    ⟨template, trust, ruled, instantiated⟩
  simp only [Effect.rule, Target.Rule.implemented.injEq] at ruled
  obtain ⟨rfl, rfl⟩ := ruled
  cases instantiated
  obtain rfl : value = .boolean x := represents
  exact ⟨_, .not evaluates, rfl⟩

/-- The rule of the material implication of two booleans writes {lit}`!a || b`, so its assumption
holds in the model. -/
theorem assumption_booleanImplies : Assumption host representation .booleanImplies := by
  intro environment left right x y expression ⟨leftValue, leftEvaluates, leftRepresents⟩
    ⟨rightValue, rightEvaluates, rightRepresents⟩ ⟨template, trust, ruled, instantiated⟩
  simp only [Effect.rule, Target.Rule.implemented.injEq] at ruled
  obtain ⟨rfl, rfl⟩ := ruled
  cases instantiated
  obtain rfl : leftValue = .boolean x := leftRepresents
  obtain rfl : rightValue = .boolean y := rightRepresents
  cases x
  · exact ⟨_, .orTrue (.not leftEvaluates),
      congrArg JavaScript.Value.boolean (by cases y <;> decide)⟩
  · exact ⟨_, .orFalse (.not leftEvaluates) rightEvaluates,
      congrArg JavaScript.Value.boolean (by cases y <;> decide)⟩

/-- The rule of the exclusive or of two booleans writes {lit}`!==`, so its assumption holds in the
model. -/
theorem assumption_booleanExclusiveOr : Assumption host representation .booleanExclusiveOr := by
  intro environment left right x y expression ⟨leftValue, leftEvaluates, leftRepresents⟩
    ⟨rightValue, rightEvaluates, rightRepresents⟩ ⟨template, trust, ruled, instantiated⟩
  simp only [Effect.rule, Target.Rule.implemented.injEq] at ruled
  obtain ⟨rfl, rfl⟩ := ruled
  cases instantiated
  obtain rfl : leftValue = .boolean x := leftRepresents
  obtain rfl : rightValue = .boolean y := rightRepresents
  exact ⟨_, .compare leftEvaluates rightEvaluates rfl,
    congrArg JavaScript.Value.boolean (by cases x <;> cases y <;> decide)⟩

/-- The rule of the equivalence of two booleans writes {lit}`===`, so its assumption holds in the
model. -/
theorem assumption_booleanEquivalent : Assumption host representation .booleanEquivalent := by
  intro environment left right x y expression ⟨leftValue, leftEvaluates, leftRepresents⟩
    ⟨rightValue, rightEvaluates, rightRepresents⟩ ⟨template, trust, ruled, instantiated⟩
  simp only [Effect.rule, Target.Rule.implemented.injEq] at ruled
  obtain ⟨rfl, rfl⟩ := ruled
  cases instantiated
  obtain rfl : leftValue = .boolean x := leftRepresents
  obtain rfl : rightValue = .boolean y := rightRepresents
  exact ⟨_, .compare leftEvaluates rightEvaluates rfl,
    congrArg JavaScript.Value.boolean (by cases x <;> cases y <;> decide)⟩

/-- The rule of the difference of two booleans writes {lit}`a && !b`, so its assumption holds in
the model. -/
theorem assumption_booleanDifference : Assumption host representation .booleanDifference := by
  intro environment left right x y expression ⟨leftValue, leftEvaluates, leftRepresents⟩
    ⟨rightValue, rightEvaluates, rightRepresents⟩ ⟨template, trust, ruled, instantiated⟩
  simp only [Effect.rule, Target.Rule.implemented.injEq] at ruled
  obtain ⟨rfl, rfl⟩ := ruled
  cases instantiated
  obtain rfl : leftValue = .boolean x := leftRepresents
  obtain rfl : rightValue = .boolean y := rightRepresents
  cases x
  · exact ⟨_, .andFalse leftEvaluates,
      congrArg JavaScript.Value.boolean (by cases y <;> decide)⟩
  · exact ⟨_, .andTrue leftEvaluates (.not rightEvaluates),
      congrArg JavaScript.Value.boolean (by cases y <;> decide)⟩

/-- The rule of the order of two natural numbers writes {lit}`<=`, so its assumption holds in the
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

/-- The rule of the equality of two characters writes {lit}`===`, so its assumption holds in the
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

/-- The rule of the inequality of two characters writes {lit}`!==`, so its assumption holds in the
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

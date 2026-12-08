/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Binding.Effect.Rules
public import Certificate.JavaScript
public import Mathlib.Data.Rat.Init
public import Semantics.Signature

import all Binding.Effect.Rules
import all TypeScript.Template

/-!
# Representation

The module defines what a value of JavaScript represents: the value of Lean of a semantic type of
the covered fragment that it stands for, the data of Effect and the structures of the theory by a
representation that the assumptions constrain and the rest by their values in JavaScript, and, for
every primitive, the assumption of its rule of Effect as a proposition: that the expression that its
template takes at the expressions of the arguments evaluates to a value that represents the meaning
of the primitive at the values that those expressions represent.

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
  | .integer, value, x => value = .ofInt x ∧ x.natAbs < 2 ^ 53
  | .uint8, value, x => value = .number x.toNat
  | .uint32, value, x => value = .number x.toNat
  | .float, value, x => value = .binary64 x
  | .byteArray, value, x => value = .bytes x ∧ x.size < 2 ^ 32
  | .floatArray, value, x => value = .floats x ∧ x.size < 2 ^ 32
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
  rcases domains with _ | ⟨⟨⟩, _ | _⟩ <;> first | exact represented.1 | exact represented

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

/-- The rule of conditional choice writes the condition of its arguments. -/
theorem writes_booleanCond {condition whenTrue whenFalse : TypeScript.Expression} :
    Writes .booleanCond [condition, whenTrue, whenFalse]
      (.conditional condition whenTrue whenFalse) :=
  ⟨_, _, rfl, rfl⟩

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

end Translator.Certificate

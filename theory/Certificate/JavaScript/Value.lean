/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import TypeScript.Syntax
import Batteries.Data.List.Lemmas
import Std.Data.DTreeMap.Internal.Balancing

/-!
# Value

The module defines the values that the expressions of the TypeScript that the translator writes
take when JavaScript runs them, the environment of the names that an expression reads, the host,
which gives every value that the model does not make itself, the operators on values that the model
gives, and the binding of the parameters of a function to its arguments.

## Implementation Notes

The literal {lit}`undefined` is the value {lit}`undefined`, as the global object of JavaScript holds
the name as a property that no program changes, the translator refuses a function and a binding of
the name, and no module of the theory declares a value of the name. A value of the host is never
{lit}`undefined`, which the model holds as a value of its own, so the two are not strictly equal.

A value that the model does not make itself, such as a rational number of Effect or a function of a
module, is a value of the host, and the host gives the value of every name that a file imports, the
call of every function that is neither an arrow function nor a built-in object of the model, and
every property of a value that is no literal object but those of the arrays, the strings, and the
built-in objects that the model gives. So the model holds nothing of Effect, and every statement
about Effect lies in the assumptions of the rules.

A literal object holds its properties last first, so the property of a name that it holds twice is
the later one, as in JavaScript. A computed property takes the string that its key evaluates to as
its name, as JavaScript does, and has no value in the model where its key evaluates to any other
value, which JavaScript converts to a string or takes as a symbol, which the model does not hold.
The model reads a property named {lit}`__proto__` as a property, where JavaScript sets the prototype
of the object, so it covers the objects whose properties take other names.

The model represents binary64 numbers by {name}`Float` and exact integers of magnitude below
$`2^{53}` by their sign and magnitude. Strings hold the code points of a Lean string.
The sum, the difference, and the product of two numbers have a value only where both numbers and
the exact result lie below $`2^{53}`, and the difference only where the subtrahend is at most the
minuend, as JavaScript computes them exactly there and rounds or gives a negative number elsewhere.
The order of two strings is that of their code units of UTF-16, as JavaScript compares them, which
differs from the order of their code points.

An arrow function that binds a name twice is an error of syntax in JavaScript, which the type check
of the files that the translator writes refuses before any program runs, so the model binds the
name to the later value, as a function of one parameter that gives a function of another does.
-/

@[expose] public section

namespace Translator.JavaScript

open TypeScript

/-- A built-in object of ECMAScript whose behavior the model gives. -/
inductive Intrinsic where
  /-- The constructor {lit}`Array`. -/
  | array
  /-- The function {lit}`Array.from`. -/
  | arrayFrom
  /-- The method {lit}`every` of the arrays. -/
  | arrayEvery
  /-- The method {lit}`includes` of the arrays. -/
  | arrayIncludes
  /-- The method {lit}`map` of the arrays. -/
  | arrayMap
  /-- The method {lit}`reduce` of the arrays. -/
  | arrayReduce
  /-- The method {lit}`join` of the arrays. -/
  | arrayJoin
  /-- The method {lit}`slice` of the arrays. -/
  | arraySlice
  /-- The method {lit}`findIndex` of the arrays. -/
  | arrayFindIndex
  /-- The namespace {lit}`Math`. -/
  | math
  /-- The function {lit}`Math.min`. -/
  | mathMin
  /-- The function {lit}`Math.max`. -/
  | mathMax
  /-- The built-in {lit}`Uint8Array`. -/
  | uint8Array
  /-- The built-in {lit}`Float64Array`. -/
  | float64Array
  /-- The built-in {lit}`Uint8Array.of`. -/
  | uint8ArrayOf
  /-- The built-in {lit}`Float64Array.of`. -/
  | float64ArrayOf
  /-- The built-in {lit}`Uint8Array.from`. -/
  | uint8ArrayFrom
  /-- The built-in {lit}`Float64Array.from`. -/
  | float64ArrayFrom
  /-- The function {lit}`Math.floor`. -/
  | mathFloor
  /-- The function {lit}`Math.ceil`. -/
  | mathCeil
  /-- The function {lit}`Math.abs`. -/
  | mathAbs
  /-- The function {lit}`Math.imul`. -/
  | mathImul
  /-- The function {lit}`Math.sqrt`. -/
  | mathSqrt
  /-- The method {lit}`toUpperCase` of the strings. -/
  | stringToUpperCase
  deriving DecidableEq

/-- A value of JavaScript. -/
inductive Value where
  /-- The value {lit}`undefined`. -/
  | undefined
  /-- A boolean. -/
  | boolean (value : Bool)
  /-- A number, a natural number. -/
  | number (value : ℕ)
  /-- A negative safe integer by the predecessor of its magnitude. -/
  | negative (predecessor : ℕ)
  /-- A binary64 number in the format of {cite "ieee2019floating"}[Section 3.6]. -/
  | binary64 (value : Float)
  /-- A typed array of bytes. -/
  | bytes (data : ByteArray)
  /-- A typed array of binary64 values. -/
  | floats (data : FloatArray)
  /-- An integer of arbitrary size. -/
  | bigInt (value : ℤ)
  /-- A string by its code points. -/
  | string (value : String)
  /-- An array by its elements. -/
  | array (elements : List Value)
  /-- A literal object by its properties, the last first. -/
  | object (properties : List (String × Value))
  /-- An arrow function by the environment it closes over, its parameters, and its body. -/
  | closure (environment : List (String × Value)) (parameters : List Parameter) (body : Body)
  /-- A built-in object whose behavior the model gives. -/
  | intrinsic (intrinsic : Intrinsic)
  /-- A value that the host makes, which the model does not look into. -/
  | host (identity : ℕ)

/-- An environment, the value of every name in scope, the name bound last first. -/
abbrev Environment := List (String × Value)

/-- The host, which gives every value that the model does not make itself. -/
structure Host where
  /-- The value of every name that a file imports. -/
  symbol : Symbol → Value
  /-- The value that the call of a function that is no arrow function of the model gives, with the
  value of {lit}`this` and the arguments. -/
  call : Value → Value → List Value → Value → Prop
  /-- The value of a property of a value that is no literal object. -/
  member : Value → String → Value → Prop

/-- Gives the value of a name that a file imports or reads from the global object: the constructor
{lit}`Array` and the namespace {lit}`Math` their intrinsics, and the host the value of every
other. -/
def Host.symbolValue (host : Host) : Symbol → Value
  | .global "Array" => .intrinsic .array
  | .global "Uint8Array" => .intrinsic .uint8Array
  | .global "Float64Array" => .intrinsic .float64Array
  | .global "Math" => .intrinsic .math
  | symbol => host.symbol symbol

/-- Tells whether a value holds a property of a name of a value: a literal object the value of its
property, an array its length and the intrinsics of its methods {lit}`every`, {lit}`includes`,
{lit}`map`, {lit}`reduce`, {lit}`join`, {lit}`slice`, and {lit}`findIndex`, a string the intrinsic
of its method {lit}`toUpperCase`, the constructor {lit}`Array` the intrinsic of its function
{lit}`from`, the namespace {lit}`Math` those of {lit}`min` and {lit}`max`, and the host every other
value. -/
def Host.Property (host : Host) : Value → String → Value → Prop
  | .object properties, name, value => properties.lookup name = some value
  | .bytes bytes, "length", value => value = .number bytes.size
  | .floats floats, "length", value => value = .number floats.size
  | .array values, "length", value => value = .number values.length
  | .array _, "every", value => value = .intrinsic .arrayEvery
  | .array _, "includes", value => value = .intrinsic .arrayIncludes
  | .array _, "map", value => value = .intrinsic .arrayMap
  | .array _, "reduce", value => value = .intrinsic .arrayReduce
  | .array _, "join", value => value = .intrinsic .arrayJoin
  | .array _, "slice", value => value = .intrinsic .arraySlice
  | .array _, "findIndex", value => value = .intrinsic .arrayFindIndex
  | .string _, "toUpperCase", value => value = .intrinsic .stringToUpperCase
  | .intrinsic .array, "from", value => value = .intrinsic .arrayFrom
  | .intrinsic .uint8Array, "from", value => value = .intrinsic .uint8ArrayFrom
  | .intrinsic .uint8Array, "of", value => value = .intrinsic .uint8ArrayOf
  | .intrinsic .float64Array, "from", value => value = .intrinsic .float64ArrayFrom
  | .intrinsic .float64Array, "of", value => value = .intrinsic .float64ArrayOf
  | .intrinsic .math, "min", value => value = .intrinsic .mathMin
  | .intrinsic .math, "max", value => value = .intrinsic .mathMax
  | .intrinsic .math, "abs", value => value = .intrinsic .mathAbs
  | .intrinsic .math, "imul", value => value = .intrinsic .mathImul
  | .intrinsic .math, "sqrt", value => value = .intrinsic .mathSqrt
  | .intrinsic .math, "floor", value => value = .intrinsic .mathFloor
  | .intrinsic .math, "ceil", value => value = .intrinsic .mathCeil
  | other, name, value => host.member other name value

/-- Gives the value of a literal. -/
def Value.ofLiteral : Literal → Value
  | .string value | .template value => .string value
  | .number value => .number value
  | .bigInt value => .bigInt value
  | .boolean value => .boolean value
  | .undefined => .undefined

/-- Gives the code units of UTF-16 of a string, one for a code point below $`2^{16}` and the two of
its surrogate pair for every other. -/
def codeUnitsOf (string : String) : List ℕ :=
  string.toList.flatMap fun character ↦
    if character.toNat < 0x10000 then [character.toNat]
    else [0xD800 + (character.toNat - 0x10000) / 0x400,
      0xDC00 + (character.toNat - 0x10000) % 0x400]

/-- The JavaScript number for an exactly representable integer. -/
def Value.ofInt : ℤ → Value
  | .ofNat n => .number n
  | .negSucc n => .negative n

/-- Gives whether two values of one primitive kind are strictly equal, false for {lit}`undefined`
and a value of the host, or none for two other values of different kinds or for a value that is no
primitive. -/
def strictlyEqual? : Value → Value → Option Bool
  | .undefined, .undefined => some true
  | .boolean left, .boolean right => some (left == right)
  | .number left, .number right => some (left == right)
  | .negative left, .negative right => some (left == right)
  | .number _, .negative _ | .negative _, .number _ => some false
  | .binary64 left, .binary64 right => some (left == right)
  | .bigInt left, .bigInt right => some (left == right)
  | .string left, .string right => some (left == right)
  | .undefined, .host _ | .host _, .undefined => some false
  | _, _ => none

/-- Gives the boolean that an operator of comparison gives at two values, or none where the model
gives it none: the order and the strict order of two numbers, the order of two strings by their
code units, and the strict
equality and inequality of two values of one primitive kind and of {lit}`undefined` and a value of
the host. -/
def compare? : BinaryOperator → Value → Value → Option Bool
  | .lessEqual, .number left, .number right => some (decide (left ≤ right))
  | .lessThan, .number left, .number right => some (decide (left < right))
  | .lessEqual, .negative left, .negative right => some (decide (right ≤ left))
  | .lessThan, .negative left, .negative right => some (decide (right < left))
  | .lessEqual, .negative _, .number _ | .lessThan, .negative _, .number _ => some true
  | .lessEqual, .number _, .negative _ | .lessThan, .number _, .negative _ => some false
  | .lessEqual, .binary64 left, .binary64 right => some (decide (left ≤ right))
  | .lessThan, .binary64 left, .binary64 right => some (decide (left < right))
  | .lessEqual, .string left, .string right => some (decide (codeUnitsOf left ≤ codeUnitsOf right))
  | .strictEquals, left, right => strictlyEqual? left right
  | .strictNotEquals, left, right => (strictlyEqual? left right).map (!·)
  | _, _, _ => none

/-- The residue of a represented integer under the unsigned 32-bit conversion in
{cite "ecma2022ecmascript"}[§7.1.7]. -/
def Value.word32? : Value → Option Nat
  | .number n => some (n % 2 ^ 32)
  | .negative n => some (2 ^ 32 - 1 - n % 2 ^ 32)
  | _ => none

/-- Interprets the low 32 bits as a two's-complement JavaScript number. -/
def Value.signedWord (n : Nat) : Value :=
  let bits := n % 2 ^ 32
  if bits < 2 ^ 31 then .number bits else .negative (2 ^ 32 - 1 - bits)

/-- A binary bitwise operator applies to the low 32 bits of each operand. The unsigned right
shift returns an unsigned number. The other operators return a signed number. -/
def bitwise? (operator : BinaryOperator) (left right : Value) : Option Value := do
  let a ← left.word32?
  let b ← right.word32?
  match operator with
  | .bitwiseAnd => return .signedWord (a &&& b)
  | .bitwiseOr => return .signedWord (a ||| b)
  | .bitwiseExclusiveOr => return .signedWord (a ^^^ b)
  | .shiftLeft => return .signedWord (a <<< (b % 32))
  | .unsignedShiftRight => return .number (a >>> (b % 32))
  | _ => none

/-- The value read at an index of a typed array, including an out-of-bounds read. -/
def Value.bufferElement? : Value → Nat → Option Value
  | .bytes xs, i => some ((xs.data[i]?.map fun x ↦ .number x.toNat).getD .undefined)
  | .floats xs, i => some ((xs.data[i]?.map .binary64).getD .undefined)
  | _, _ => none

/-- Whether a value represents a JavaScript number. -/
def Value.isNumber : Value → Bool
  | .number _ | .negative _ | .binary64 _ => true
  | _ => false

/-- The SameValueZero comparison of array elements, including two binary64 NaNs. -/
def sameValueZero? : Value → Value → Option Bool
  | .binary64 x, .binary64 y => some (x == y || (x.isNaN && y.isNaN))
  | x, y => strictlyEqual? x y

/-- Arithmetic of two binary64 numbers. -/
def floatArithmetic? : BinaryOperator → Float → Float → Option Float
  | .add, x, y => some (x + y)
  | .subtract, x, y => some (x - y)
  | .multiply, x, y => some (x * y)
  | .divide, x, y => some (x / y)
  | _, _, _ => none

/-- Gives whether an array holds a value, by the strict equality of the value and each element in
order up to the first that equals it, or none where a comparison before it has no value in the
model. -/
def includes? (target : Value) : List Value → Option Bool
  | [] => some false
  | value :: rest => do if ← sameValueZero? target value then return true else includes? target rest

/-- Gives the strings that the elements of an array are, or none where an element is no string. -/
def stringsOf? : List Value → Option (List String)
  | [] => some []
  | .string value :: rest => (value :: ·) <$> stringsOf? rest
  | _ :: _ => none

/-- Gives the exact number that an arithmetic operator gives at two numbers, or none where the
exact number is no natural number or the operator is no arithmetic operator: the sum, the
difference where the subtrahend is at most the minuend, the product, and the remainder by a divisor
other than 0. -/
def arithmetic? : BinaryOperator → ℕ → ℕ → Option ℕ
  | .add, left, right => some (left + right)
  | .subtract, left, right => if right ≤ left then some (left - right) else none
  | .multiply, left, right => some (left * right)
  | .remainder, left, right => if right = 0 then none else some (left % right)
  | _, _, _ => none

mutual

/-- Gives the names that a pattern binds a value to, the name bound last first, or none where the
value does not fit the pattern: a name the whole value, a pattern of an array the elements of an
array in order, {lit}`undefined` past its end, and a pattern of an object the properties of a
literal object. -/
def bind? : Binding → Value → Option Environment
  | .identifier name, value => some [(name, value)]
  | .array elements, .array values => bindElements? elements values
  | .object properties, .object values => bindProperties? properties values
  | _, _ => none

/-- Gives the names that the patterns of the elements of an array bind its elements to, the name
bound last first. -/
def bindElements? : List Binding → List Value → Option Environment
  | [], _ => some []
  | binding :: rest, values => do
    let first ← bind? binding (values.headD .undefined)
    return (← bindElements? rest values.tail) ++ first

/-- Gives the names that the patterns of the properties of an object bind its properties to, the
name bound last first. -/
def bindProperties? : List (String × Binding) → List (String × Value) → Option Environment
  | [], _ => some []
  | (name, binding) :: rest, values => do
    let first ← bind? binding (← values.lookup name)
    return (← bindProperties? rest values) ++ first

end

/-- Gives the names that the parameters of a function bind its arguments to, in order, the name
bound last first, {lit}`undefined` for a parameter past the last argument, and nothing for an
argument past the last parameter. -/
def bindParameters? : List Parameter → List Value → Option Environment
  | [], _ => some []
  | .mk (.rest name) _ :: [], values => some [(name, .array values)]
  | .mk binding _ :: rest, values => do
    let first ← bind? binding (values.headD .undefined)
    return (← bindParameters? rest values.tail) ++ first

/-- Unsigned conversion recovers the residue of either sign. -/
@[simp] theorem Value.word32?_signedWord (n : Nat) :
    (Value.signedWord n).word32? = some (n % 2 ^ 32) := by
  simp only [Value.signedWord]
  split <;> simp only [Value.word32?, Option.some.injEq] <;> omega

/-- Consuming a non-rest parameter whose pattern binds the leading argument reduces
{name}`bindParameters?` to binding the remaining parameters. -/
theorem bindParameters?_cons_of_bind? {binding : Binding} {type : Option TypeExpression}
    {rest : List Parameter} {argument : Value} {trailing : List Value} {bound : Environment}
    (h : bind? binding argument = some bound) :
    bindParameters? (.mk binding type :: rest) (argument :: trailing) =
      (bindParameters? rest trailing).map (· ++ bound) := by
  cases binding with
  | rest _ => simp [bind?] at h
  | identifier _ | object _ | array _ =>
    simp only [bindParameters?, List.headD_cons, List.tail_cons, h, bind, Option.bind_some, pure]
    cases bindParameters? rest trailing <;> rfl

/-- Gives the names that the constant declarations of statements bind in their block. -/
def declaredNames : List Statement → List String
  | [] => []
  | .constant _ false name _ _ :: rest => name :: declaredNames rest
  | _ :: rest => declaredNames rest

/-- Removes every binding of a name in a temporal dead zone from an environment, so that reading
any such name gets stuck until its constant initializes. -/
def mask (blocked : List String) (environment : Environment) : Environment :=
  environment.filter fun entry ↦ !blocked.contains entry.1

/-- A literal object or environment with distinct keys holds every entry of its list. -/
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

/-- An environment that extends another by names other than a name binds the name as the other
does. -/
theorem lookup_append_of_absent {name : String} {environment : Environment} :
    ∀ {scope : Environment}, (∀ entry ∈ scope, entry.1 ≠ name) →
      (scope ++ environment).lookup name = environment.lookup name
  | [], _ => rfl
  | (key, value) :: _, absent => by
    simp [List.lookup, beq_eq_false_iff_ne.mpr (Ne.symm (absent _ List.mem_cons_self)),
      lookup_append_of_absent fun entry member ↦ absent entry (.tail _ member)]

/-- Masking no names leaves an environment unchanged. -/
@[grind =] theorem mask_nil (environment : Environment) : mask [] environment = environment := by
  simp [mask]

/-- Looking up a name outside a dead-zone mask agrees with looking it up in the unmasked
environment. -/
@[grind =]
theorem lookup_mask_of_absent {blocked : List String} {name : String} (absent : name ∉ blocked) :
    ∀ {environment : Environment}, (mask blocked environment).lookup name = environment.lookup name
  | [] => rfl
  | (key, value) :: rest => by
    have := lookup_mask_of_absent absent (environment := rest)
    by_cases h : key ∈ blocked <;> grind [mask, List.lookup]

/-- Looking up a masked name always returns {lit}`none`. -/
@[grind =]
theorem lookup_mask_of_mem {blocked : List String} {name : String} (member : name ∈ blocked) :
    ∀ (environment : Environment), (mask blocked environment).lookup name = none
  | [] => rfl
  | (key, _) :: rest => by
    have := lookup_mask_of_mem member rest
    by_cases h : key ∈ blocked <;> grind [mask, List.lookup]

end Translator.JavaScript

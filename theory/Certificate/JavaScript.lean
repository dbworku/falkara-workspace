/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import TypeScript.Syntax

/-!
# JavaScript

The module defines the values that the expressions of the TypeScript that the translator writes
take when JavaScript runs them, the environment of the names that an expression reads, the host,
which gives every value that the model does not make itself, the binding of the parameters of a
function to its arguments, and the evaluation of an expression, of the body of a function, of the
call of a function, and of a declaration of a module, as a relation between an environment, an
expression, and its value.

## Implementation Notes

The model is an assumption: that JavaScript evaluates every expression of the fragment to the value
that the relation gives it, wherever the relation gives it one. It is the evaluation of JavaScript
read off its specification for the fifteen expressions of the syntax, the four statements that a
body of a function holds, a constant, a return, a return where a condition holds, and a choice of
two blocks by a condition, and the two
declarations of a module that give a value, a constant and a function, and nothing else, so the
types and the parentheses of TypeScript leave the value as it is, and the relation gives no value
where JavaScript would throw. The relation gives fewer values than JavaScript in places, which keeps
it an underestimate: a property that a literal object lacks, a pattern of an array that takes apart
a value of the host, an operator of comparison at two values of different kinds but for the strict
equality of {lit}`undefined` and a value of the host, a condition that is no boolean, and a constant
that a function reads before its block binds it, have no value in the model.

The literal {lit}`undefined` is the value {lit}`undefined`, as the global object of JavaScript holds
the name as a property that no program changes, the translator refuses a function and a binding of
the name, and no module of the theory declares a value of the name. A value of the host is never
{lit}`undefined`, which the model holds as a value of its own, so the two are not strictly equal.

A declaration of a module gives its name the value of the expression of a constant, or the closure
of the parameters and the statements of a function over the environment of the module, as an arrow
function is, since the translator writes neither {lit}`this` nor {lit}`arguments` in a function but
in one whose first parameter declares the type of {lit}`this`, which TypeScript erases, such as the
method {lit}`pipe` of a root, which has no value in the model. The environment of the module is the
one the model is given, so a function that reads its own name reads what the environment binds it
to.

A value that the model does not make itself, such as a rational number of Effect or a function of a
module, is a value of the host, and the host gives the value of every name that a file imports, the
call of every function that is neither an arrow function nor a built-in object of the model, and
every property of a value that is no literal object but those of the arrays, the strings, and the
built-in objects that the model gives. So the model holds nothing of Effect, and every statement
about Effect lies in the assumptions of the rules.

The model gives the built-in objects that the rules of the primitives on plain data call, each as
the clause of ECMA-262 of its name states it for the values that the model holds, and no program
replaces them, as no file that the translator writes changes a built-in object: the constructor
{lit}`Array` and the namespace {lit}`Math`, which a file reads from {lit}`globalThis`, with
{lit}`Array.from` at a string alone, whose iterator, {lit}`String.prototype[Symbol.iterator]`,
gives the string of every code point in order, and {lit}`Math.min` and {lit}`Math.max` at two
numbers below $`2^{53}`; the methods {lit}`Array.prototype.every`, {lit}`Array.prototype.findIndex`,
and {lit}`Array.prototype.map` at a callback alone, which they call with {lit}`undefined` as
{lit}`this` and with the element, its index, and the array, {lit}`every` up to the first element at
which the callback gives {lit}`false`, {lit}`findIndex` up to the first at which it gives
{lit}`true`, and {lit}`map` at every element; the method {lit}`Array.prototype.reduce` at a callback
and an initial value, which it calls with {lit}`undefined` as {lit}`this` and with the value that
the call before gives, from the initial value on, the element, its index, and the array, at every
element; the method {lit}`Array.prototype.includes` at a value alone, by the strict equality of the
value and each element in order, which equals the comparison
{lit}`SameValueZero` of {lit}`includes` at two values of one primitive kind, as the model holds no
{lit}`NaN`; the method {lit}`Array.prototype.join` at a string, on an array of strings; the method
{lit}`Array.prototype.slice` at two numbers; and the method {lit}`String.prototype.toUpperCase` on a
string of code points below $`2^{7}`, where the default case conversion of Unicode maps every letter
from {lit}`a` to {lit}`z` to its capital and keeps every other code point, as {name}`Char.toUpper`
does.

The built-in objects give fewer values than JavaScript as well: {lit}`every` and {lit}`findIndex`
only where the callback gives a boolean, which JavaScript converts from any value, {lit}`findIndex`
only where an element matches, as the index {lit}`-1` that JavaScript gives otherwise is no natural
number, and {lit}`Array.from`, {lit}`map`, and {lit}`slice` only where the array that they give
holds fewer than $`2^{32}` elements, which JavaScript refuses beyond. The model takes the callback
of {lit}`every`, {lit}`findIndex`, {lit}`map`, and {lit}`reduce` as a function, as the type check
of TypeScript refuses a call whose callback is no function, which JavaScript refuses even on an
empty array.

A number of the model is a natural number and a string a string of Lean, a list of code points, as
JavaScript holds a natural number exactly below $`2^{53}` and every string that Lean holds as a
string of the same code points, so the model covers the programs whose numbers stay below $`2^{53}`.
The sum, the difference, and the product of two numbers have a value only where both numbers and
the exact result lie below $`2^{53}`, and the difference only where the subtrahend is at most the
minuend, as JavaScript computes them exactly there and rounds or gives a negative number elsewhere.
The order of two strings is that of their code units of UTF-16, as JavaScript compares them, which
differs from the order of their code points.

An arrow function that binds a name twice is an error of syntax in JavaScript, which the type check
of the files that the translator writes refuses before any program runs, so the model binds the
name to the later value, as a function of one parameter that gives a function of another does.

A literal object holds its properties last first, so the property of a name that it holds twice is
the later one, as in JavaScript. A computed property takes the string that its key evaluates to as
its name, as JavaScript does, and has no value in the model where its key evaluates to any other
value, which JavaScript converts to a string or takes as a symbol, which the model does not hold.
The model reads a property named {lit}`__proto__` as a property, where JavaScript sets the prototype
of the object, so it covers the objects whose properties take other names.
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
  | .intrinsic .math, "min", value => value = .intrinsic .mathMin
  | .intrinsic .math, "max", value => value = .intrinsic .mathMax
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

/-- Gives whether two values of one primitive kind are strictly equal, false for {lit}`undefined`
and a value of the host, or none for two other values of different kinds or for a value that is no
primitive. -/
def strictlyEqual? : Value → Value → Option Bool
  | .undefined, .undefined => some true
  | .boolean left, .boolean right => some (left == right)
  | .number left, .number right => some (left == right)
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
  | .lessEqual, .string left, .string right => some (decide (codeUnitsOf left ≤ codeUnitsOf right))
  | .strictEquals, left, right => strictlyEqual? left right
  | .strictNotEquals, left, right => (strictlyEqual? left right).map (!·)
  | _, _, _ => none

/-- Gives whether an array holds a value, by the strict equality of the value and each element in
order up to the first that equals it, or none where a comparison before it has no value in the
model. -/
def includes? (target : Value) : List Value → Option Bool
  | [] => some false
  | value :: rest => do if ← strictlyEqual? target value then return true else includes? target rest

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

mutual

/-- The value that an expression evaluates to in an environment. -/
inductive Evaluates (host : Host) : Environment → Expression → Value → Prop
  /-- A name the value that the environment binds it to. -/
  | identifier {environment : Environment} {name : String} {value : Value} :
    environment.lookup name = some value → Evaluates host environment (.identifier name) value
  /-- A name that a file imports the value that the host gives it. -/
  | symbol {environment : Environment} {symbol : Symbol} :
    Evaluates host environment (.symbol symbol) (host.symbolValue symbol)
  /-- A literal its value. -/
  | literal {environment : Environment} {literal : Literal} :
    Evaluates host environment (.literal literal) (.ofLiteral literal)
  /-- A property of a value. -/
  | member {environment : Environment} {object : Expression} {name : String}
    {whole value : Value} :
    Evaluates host environment object whole → host.Property whole name value →
    Evaluates host environment (.member object name) value
  /-- An element of an array by its index, {lit}`undefined` past its end. -/
  | element {environment : Environment} {object index : Expression} {values : List Value}
    {position : ℕ} :
    Evaluates host environment object (.array values) →
    Evaluates host environment index (.number position) →
    Evaluates host environment (.element object index) (values.getD position .undefined)
  /-- The call of a function that is no property, with {lit}`undefined` as {lit}`this`. -/
  | call {environment : Environment} {callee : Expression} {arguments : List Expression}
    {function result : Value} {values : List Value} :
    (∀ object name, callee ≠ .member object name) → (∀ inner, callee ≠ .parenthesized inner) →
    Evaluates host environment callee function → EvaluatesAll host environment arguments values →
    Calls host function .undefined values result →
    Evaluates host environment (.call callee arguments) result
  /-- The call of a property of a value, with the value as {lit}`this`. -/
  | method {environment : Environment} {object : Expression} {name : String}
    {arguments : List Expression} {whole function result : Value} {values : List Value} :
    Evaluates host environment object whole → host.Property whole name function →
    EvaluatesAll host environment arguments values → Calls host function whole values result →
    Evaluates host environment (.call (.member object name) arguments) result
  /-- The call of a function between parentheses, as the call of the function. -/
  | callParenthesized {environment : Environment} {callee : Expression}
    {arguments : List Expression} {result : Value} :
    Evaluates host environment (.call callee arguments) result →
    Evaluates host environment (.call (.parenthesized callee) arguments) result
  /-- A generic function at type arguments the function. -/
  | instantiation {environment : Environment} {expression : Expression}
    {types : List TypeExpression} {value : Value} :
    Evaluates host environment expression value →
    Evaluates host environment (.instantiation expression types) value
  /-- An arrow function the closure over the environment. -/
  | arrow {environment : Environment} {typeParameters : List TypeParameter}
    {parameters : List Parameter} {layout : Layout} {result : Option TypeExpression}
    {body : Body} :
    Evaluates host environment (.arrow typeParameters parameters layout result body)
      (.closure environment parameters body)
  /-- An object the literal object of its properties, the last first. -/
  | object {environment : Environment} {properties : List Property}
    {values : List (String × Value)} :
    EvaluatesProperties host environment properties values →
    Evaluates host environment (.object properties) (.object values.reverse)
  /-- An array the array of its elements. -/
  | array {environment : Environment} {elements : List Expression} {values : List Value} :
    EvaluatesAll host environment elements values →
    Evaluates host environment (.array elements) (.array values)
  /-- The negation of a boolean. -/
  | not {environment : Environment} {operand : Expression} {value : Bool} :
    Evaluates host environment operand (.boolean value) →
    Evaluates host environment (.not operand) (.boolean !value)
  /-- An expression between parentheses its value. -/
  | parenthesized {environment : Environment} {expression : Expression} {value : Value} :
    Evaluates host environment expression value →
    Evaluates host environment (.parenthesized expression) value
  /-- An expression whose arrays TypeScript reads as tuples its value. -/
  | asConst {environment : Environment} {expression : Expression} {value : Value} :
    Evaluates host environment expression value →
    Evaluates host environment (.asConst expression) value
  /-- The conjunction of a boolean that does not hold and any operand, which it never evaluates. -/
  | andFalse {environment : Environment} {left right : Expression} :
    Evaluates host environment left (.boolean false) →
    Evaluates host environment (.binary .and left right) (.boolean false)
  /-- The conjunction of a boolean that holds and an operand, the value of the operand. -/
  | andTrue {environment : Environment} {left right : Expression} {value : Value} :
    Evaluates host environment left (.boolean true) → Evaluates host environment right value →
    Evaluates host environment (.binary .and left right) value
  /-- The disjunction of a boolean that holds and any operand, which it never evaluates. -/
  | orTrue {environment : Environment} {left right : Expression} :
    Evaluates host environment left (.boolean true) →
    Evaluates host environment (.binary .or left right) (.boolean true)
  /-- The disjunction of a boolean that does not hold and an operand, the value of the operand. -/
  | orFalse {environment : Environment} {left right : Expression} {value : Value} :
    Evaluates host environment left (.boolean false) → Evaluates host environment right value →
    Evaluates host environment (.binary .or left right) value
  /-- An operator of comparison the boolean that it gives at the values of its operands. -/
  | compare {environment : Environment} {operator : BinaryOperator} {left right : Expression}
    {leftValue rightValue : Value} {result : Bool} :
    Evaluates host environment left leftValue → Evaluates host environment right rightValue →
    compare? operator leftValue rightValue = some result →
    Evaluates host environment (.binary operator left right) (.boolean result)
  /-- An arithmetic operator the exact number that it gives at two numbers, where both numbers and
  the exact number lie below $`2^{53}`. -/
  | arithmetic {environment : Environment} {operator : BinaryOperator} {left right : Expression}
    {leftValue rightValue result : ℕ} :
    Evaluates host environment left (.number leftValue) →
    Evaluates host environment right (.number rightValue) →
    arithmetic? operator leftValue rightValue = some result →
    leftValue < 2 ^ 53 → rightValue < 2 ^ 53 → result < 2 ^ 53 →
    Evaluates host environment (.binary operator left right) (.number result)
  /-- A condition that holds the value of its first branch. -/
  | conditionalTrue {environment : Environment} {condition whenTrue whenFalse : Expression}
    {value : Value} :
    Evaluates host environment condition (.boolean true) →
    Evaluates host environment whenTrue value →
    Evaluates host environment (.conditional condition whenTrue whenFalse) value
  /-- A condition that does not hold the value of its second branch. -/
  | conditionalFalse {environment : Environment} {condition whenTrue whenFalse : Expression}
    {value : Value} :
    Evaluates host environment condition (.boolean false) →
    Evaluates host environment whenFalse value →
    Evaluates host environment (.conditional condition whenTrue whenFalse) value

/-- The values that expressions evaluate to in an environment, in order. -/
inductive EvaluatesAll (host : Host) : Environment → List Expression → List Value → Prop
  /-- No expressions no values. -/
  | nil {environment : Environment} : EvaluatesAll host environment [] []
  /-- The value of the first expression before those of the rest. -/
  | cons {environment : Environment} {expression : Expression} {rest : List Expression}
    {value : Value} {values : List Value} :
    Evaluates host environment expression value → EvaluatesAll host environment rest values →
    EvaluatesAll host environment (expression :: rest) (value :: values)

/-- The values that the properties of an object evaluate to in an environment, each by its name,
in order. -/
inductive EvaluatesProperties (host : Host) :
    Environment → List Property → List (String × Value) → Prop
  /-- No properties no values. -/
  | nil {environment : Environment} : EvaluatesProperties host environment [] []
  /-- The value of the first property before those of the rest. -/
  | cons {environment : Environment} {documentation : Option Documentation} {name : String}
    {expression : Expression} {rest : List Property} {value : Value}
    {values : List (String × Value)} :
    Evaluates host environment expression value → EvaluatesProperties host environment rest values →
    EvaluatesProperties host environment (.mk documentation name expression :: rest)
      ((name, value) :: values)
  /-- The value of a computed property, by the string that its key evaluates to, before those of
  the rest. -/
  | computed {environment : Environment} {key expression : Expression} {rest : List Property}
    {name : String} {value : Value} {values : List (String × Value)} :
    Evaluates host environment key (.string name) → Evaluates host environment expression value →
    EvaluatesProperties host environment rest values →
    EvaluatesProperties host environment (.computed key expression :: rest)
      ((name, value) :: values)

/-- The value that the call of a function gives with a value of {lit}`this` and arguments. -/
inductive Calls (host : Host) : Value → Value → List Value → Value → Prop
  /-- An arrow function its body in the environment it closes over, after the names that its
  parameters bind its arguments to, whatever the value of {lit}`this`. -/
  | closure {captured : Environment} {parameters : List Parameter} {body : Body}
    {this : Value} {arguments : List Value} {bound : Environment} {result : Value} :
    bindParameters? parameters arguments = some bound →
    EvaluatesBody host (bound ++ captured) body result →
    Calls host (.closure captured parameters body) this arguments result
  /-- The function {lit}`from` of the constructor {lit}`Array` at a string with fewer than
  $`2^{32}` code points the array of the strings of its code points, in order. -/
  | arrayFrom {string : String} :
    string.toList.length < 2 ^ 32 →
    Calls host (.intrinsic .arrayFrom) (.intrinsic .array) [.string string]
      (.array (string.toList.map fun character ↦ .string (String.singleton character)))
  /-- The method {lit}`every` of an array at a callback whether the callback gives {lit}`true` at
  every element, up to the first at which it gives {lit}`false`. -/
  | arrayEvery {values : List Value} {callback : Value} {result : Bool} :
    Every host callback (.array values) 0 values result →
    Calls host (.intrinsic .arrayEvery) (.array values) [callback] (.boolean result)
  /-- The method {lit}`includes` of an array at a value whether an element equals the value. -/
  | arrayIncludes {values : List Value} {target : Value} {result : Bool} :
    includes? target values = some result →
    Calls host (.intrinsic .arrayIncludes) (.array values) [target] (.boolean result)
  /-- The method {lit}`map` of an array of fewer than $`2^{32}` elements at a callback the array of
  the values that the callback gives at its elements, in order. -/
  | arrayMap {values : List Value} {callback : Value} {results : List Value} :
    values.length < 2 ^ 32 → Maps host callback (.array values) 0 values results →
    Calls host (.intrinsic .arrayMap) (.array values) [callback] (.array results)
  /-- The method {lit}`reduce` of an array at a callback and an initial value the value that the
  callback gives from the initial value on at every element in turn. -/
  | arrayReduce {values : List Value} {callback initial result : Value} :
    Reduces host callback (.array values) 0 initial values result →
    Calls host (.intrinsic .arrayReduce) (.array values) [callback, initial] result
  /-- The method {lit}`join` of an array of strings at a string the strings of the array with the
  string between every two of them. -/
  | arrayJoin {values : List Value} {separator : String} {strings : List String} :
    stringsOf? values = some strings →
    Calls host (.intrinsic .arrayJoin) (.array values) [.string separator]
      (.string (separator.intercalate strings))
  /-- The method {lit}`slice` of an array of fewer than $`2^{32}` elements at two numbers the
  elements from the first index up to the second, the end of the array where the second lies
  past it. -/
  | arraySlice {values : List Value} {start finish : ℕ} :
    values.length < 2 ^ 32 →
    Calls host (.intrinsic .arraySlice) (.array values) [.number start, .number finish]
      (.array ((values.drop start).take (finish - start)))
  /-- The method {lit}`findIndex` of an array at a callback the index of the first element at which
  the callback gives {lit}`true`. -/
  | arrayFindIndex {values : List Value} {callback : Value} {index : ℕ} :
    FindsIndex host callback (.array values) 0 values index →
    Calls host (.intrinsic .arrayFindIndex) (.array values) [callback] (.number index)
  /-- The function {lit}`min` of {lit}`Math` at two numbers below $`2^{53}` the lesser. -/
  | mathMin {left right : ℕ} :
    left < 2 ^ 53 → right < 2 ^ 53 →
    Calls host (.intrinsic .mathMin) (.intrinsic .math) [.number left, .number right]
      (.number (min left right))
  /-- The function {lit}`max` of {lit}`Math` at two numbers below $`2^{53}` the greater. -/
  | mathMax {left right : ℕ} :
    left < 2 ^ 53 → right < 2 ^ 53 →
    Calls host (.intrinsic .mathMax) (.intrinsic .math) [.number left, .number right]
      (.number (max left right))
  /-- The method {lit}`toUpperCase` of a string of code points below $`2^{7}` the string of their
  capitals, as {name}`Char.toUpper` gives them. -/
  | stringToUpperCase {string : String} {arguments : List Value} :
    (∀ character ∈ string.toList, character.toNat < 2 ^ 7) →
    Calls host (.intrinsic .stringToUpperCase) (.string string) arguments
      (.string (string.map Char.toUpper))
  /-- Every other function the value that the host gives its call. -/
  | host {function this : Value} {arguments : List Value} {result : Value} :
    (∀ captured parameters body, function ≠ .closure captured parameters body) →
    (∀ intrinsic, function ≠ .intrinsic intrinsic) →
    host.call function this arguments result → Calls host function this arguments result

/-- Whether a callback gives {lit}`true` at every element of an array from an index on, up to the
first element at which it gives {lit}`false`, each called with {lit}`undefined` as {lit}`this` and
with the element, its index, and the whole array. -/
inductive Every (host : Host) : Value → Value → ℕ → List Value → Bool → Prop
  /-- No elements {lit}`true`. -/
  | nil {callback whole : Value} {index : ℕ} : Every host callback whole index [] true
  /-- An element at which the callback gives {lit}`false` {lit}`false`, without the rest. -/
  | stop {callback whole : Value} {index : ℕ} {value : Value} {rest : List Value} :
    Calls host callback .undefined [value, .number index, whole] (.boolean false) →
    Every host callback whole index (value :: rest) false
  /-- An element at which the callback gives {lit}`true` what the rest give. -/
  | next {callback whole : Value} {index : ℕ} {value : Value} {rest : List Value}
    {result : Bool} :
    Calls host callback .undefined [value, .number index, whole] (.boolean true) →
    Every host callback whole (index + 1) rest result →
    Every host callback whole index (value :: rest) result

/-- The index of the first element of an array from an index on at which a callback gives
{lit}`true`, each called with {lit}`undefined` as {lit}`this` and with the element, its index, and
the whole array. -/
inductive FindsIndex (host : Host) : Value → Value → ℕ → List Value → ℕ → Prop
  /-- An element at which the callback gives {lit}`true` its index. -/
  | found {callback whole : Value} {index : ℕ} {value : Value} {rest : List Value} :
    Calls host callback .undefined [value, .number index, whole] (.boolean true) →
    FindsIndex host callback whole index (value :: rest) index
  /-- An element at which the callback gives {lit}`false` what the rest give. -/
  | next {callback whole : Value} {index result : ℕ} {value : Value} {rest : List Value} :
    Calls host callback .undefined [value, .number index, whole] (.boolean false) →
    FindsIndex host callback whole (index + 1) rest result →
    FindsIndex host callback whole index (value :: rest) result

/-- The values that a callback gives at the elements of an array from an index on, in order, each
called with {lit}`undefined` as {lit}`this` and with the element, its index, and the whole
array. -/
inductive Maps (host : Host) : Value → Value → ℕ → List Value → List Value → Prop
  /-- No elements no values. -/
  | nil {callback whole : Value} {index : ℕ} : Maps host callback whole index [] []
  /-- The value at the first element before those at the rest. -/
  | cons {callback whole : Value} {index : ℕ} {value result : Value}
    {rest results : List Value} :
    Calls host callback .undefined [value, .number index, whole] result →
    Maps host callback whole (index + 1) rest results →
    Maps host callback whole index (value :: rest) (result :: results)

/-- The value that a callback gives from a value on at the elements of an array from an index on,
in order, each called with {lit}`undefined` as {lit}`this` and with the value that the call before
gives, the element, its index, and the whole array. -/
inductive Reduces (host : Host) : Value → Value → ℕ → Value → List Value → Value → Prop
  /-- No elements the value. -/
  | nil {callback whole accumulator : Value} {index : ℕ} :
    Reduces host callback whole index accumulator [] accumulator
  /-- The first element the value that the callback gives at the value and the element, from which
  the rest go on. -/
  | cons {callback whole accumulator value next result : Value} {index : ℕ} {rest : List Value} :
    Calls host callback .undefined [accumulator, value, .number index, whole] next →
    Reduces host callback whole (index + 1) next rest result →
    Reduces host callback whole index accumulator (value :: rest) result

/-- The value that the body of an arrow function gives in an environment. -/
inductive EvaluatesBody (host : Host) : Environment → Body → Value → Prop
  /-- An expression its value. -/
  | expression {environment : Environment} {expression : Expression} {value : Value} :
    Evaluates host environment expression value →
    EvaluatesBody host environment (.expression expression) value
  /-- A block the value that its statements return. -/
  | block {environment : Environment} {statements : List Statement} {value : Value} :
    EvaluatesStatements host environment statements value →
    EvaluatesBody host environment (.block statements) value

/-- The value that statements return in an environment. Every constant declaration requires its
name to be distinct from later constant declarations in the same block and removes every
uninitialized block constant from the environment while its initializer evaluates, modeling the
temporal dead zone of ECMA-262 block-scoped constants. -/
inductive EvaluatesStatements (host : Host) : Environment → List Statement → Value → Prop
  /-- A constant binds its name to its value for the statements after it, where its name is unique
  among later constants in the block and its initializer evaluates with every uninitialized block
  constant masked out of the environment. -/
  | constant {environment : Environment} {documentation : Option Documentation} {name : String}
    {type : Option TypeExpression} {expression : Expression} {rest : List Statement}
    {value result : Value} :
    name ∉ declaredNames rest →
    Evaluates host (mask (name :: declaredNames rest) environment) expression value →
    EvaluatesStatements host ((name, value) :: environment) rest result →
    EvaluatesStatements host environment
      (.constant documentation false name type expression :: rest) result
  /-- A return returns its value. -/
  | «return» {environment : Environment} {expression : Expression} {rest : List Statement}
    {value : Value} :
    Evaluates host environment expression value →
    EvaluatesStatements host environment (.return expression :: rest) value
  /-- A return where a condition holds returns its value, evaluated with every later block constant
  masked out of the environment. -/
  | returnWhenTrue {environment : Environment} {condition expression : Expression}
    {rest : List Statement} {value : Value} :
    Evaluates host (mask (declaredNames rest) environment) condition (.boolean true) →
    Evaluates host (mask (declaredNames rest) environment) expression value →
    EvaluatesStatements host environment (.returnWhen condition expression :: rest) value
  /-- A return where a condition does not hold returns what the statements after it return, with the
  condition evaluated while every later block constant is masked out of the environment. -/
  | returnWhenFalse {environment : Environment} {condition expression : Expression}
    {rest : List Statement} {value : Value} :
    Evaluates host (mask (declaredNames rest) environment) condition (.boolean false) →
    EvaluatesStatements host environment rest value →
    EvaluatesStatements host environment (.returnWhen condition expression :: rest) value
  /-- A choice of two blocks returns what the block that its condition chooses returns, with the
  condition and the block evaluated while every later block constant is masked out of the
  environment. -/
  | ifElse {environment : Environment} {condition : Expression}
    {whenTrue whenFalse rest : List Statement} {choice : Bool} {value : Value} :
    Evaluates host (mask (declaredNames rest) environment) condition (.boolean choice) →
    EvaluatesStatements host (mask (declaredNames rest) environment)
      (cond choice whenTrue whenFalse) value →
    EvaluatesStatements host environment (.ifElse condition whenTrue whenFalse :: rest) value

end

/-- The value that a declaration of a module gives its name in the environment of the module: a
constant the value of its expression, and a function whose first parameter declares no type of
{lit}`this` the closure of its parameters and its statements over the environment. -/
inductive Declares (host : Host) (environment : Environment) : Statement → Value → Prop
  /-- A constant the value of its expression. -/
  | constant {documentation : Option Documentation} {exported : Bool} {name : String}
    {type : Option TypeExpression} {expression : Expression} {value : Value} :
    Evaluates host environment expression value →
    Declares host environment (.constant documentation exported name type expression) value
  /-- A function the closure of its parameters and its statements over the environment, where its
  first parameter declares no type of {lit}`this`. -/
  | function {documentation : Option Documentation} {exported : Bool} {name : String}
    {overloads : List Member} {typeParameters : List TypeParameter}
    {parameters : List Parameter} {optional : Bool} {result : TypeExpression}
    {statements : List Statement} :
    (∀ type rest, parameters ≠ .mk (.identifier "this") type :: rest) →
    Declares host environment
      (.function documentation exported name overloads typeParameters parameters optional result
        statements)
      (.closure environment parameters (.block statements))

end Translator.JavaScript

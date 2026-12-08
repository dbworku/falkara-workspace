/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.JavaScript.Value

/-!
# JavaScript

The module defines the evaluation of an expression of the TypeScript that the translator writes, of
the body of a function, of the call of a function, and of a declaration of a module, as a relation
between an environment, an expression, and its value.

## Implementation Notes

The model is an assumption: that JavaScript evaluates every expression of the fragment to the value
that the relation gives it, wherever the relation gives it one. It is the evaluation of JavaScript
read off its specification for the fifteen expressions of the syntax, the four statements that a
body of a function holds, a constant, a return, a return where a condition holds, and a choice of
two blocks by a condition, and the two declarations of a module that give a value, a constant and a
function, and nothing else, so the types and the parentheses of TypeScript leave the value as it is,
and the relation gives no value where JavaScript would throw. The relation gives fewer values than
JavaScript in places, which keeps it an underestimate: a property that a literal object lacks, a
pattern of an array that takes apart a value of the host, an operator of comparison at two values of
different kinds but for the strict equality of {lit}`undefined` and a value of the host, a condition
that is no boolean, and a constant that a function reads before its block binds it, have no value in
the model.

A declaration of a module gives its name the value of the expression of a constant, or the closure
of the parameters and the statements of a function over the environment of the module, as an arrow
function is, since the translator writes neither {lit}`this` nor {lit}`arguments` in a function but
in one whose first parameter declares the type of {lit}`this`, which TypeScript erases, such as the
method {lit}`pipe` of a root, which has no value in the model. The environment of the module is the
one the model is given, so a function that reads its own name reads what the environment binds it
to.

## Intrinsic

The module defines the calls of the built-in objects of ECMAScript that the model gives, at a
relation of the calls of every function, which the evaluation gives.

## Implementation Notes

The model gives the built-in objects that the rules of the primitives on plain data call, each as
the clause of ECMA-262 of its name states it for the values that the model holds, and no program
replaces them, as no file that the translator writes changes a built-in object: the constructor
{lit}`Array` and the namespace {lit}`Math`, which a file reads by name or from {lit}`globalThis`,
with {lit}`Array.from` at a string alone, whose iterator, {lit}`String.prototype[Symbol.iterator]`,
gives the string of every code point in order, and {lit}`Math.min` and {lit}`Math.max` at two
numbers below $`2^{53}`; the methods {lit}`Array.prototype.every`, {lit}`Array.prototype.findIndex`,
and {lit}`Array.prototype.map` at a callback alone, which they call with {lit}`undefined` as
{lit}`this` and with the element, its index, and the array, {lit}`every` up to the first element at
which the callback gives {lit}`false`, {lit}`findIndex` up to the first at which it gives
{lit}`true`, and {lit}`map` at every element; the method {lit}`Array.prototype.reduce` at a callback
and an initial value, which it calls with {lit}`undefined` as {lit}`this` and with the value that
the call before gives, from the initial value on, the element, its index, and the array, at every
element; the method {lit}`Array.prototype.includes` at a value alone, by {lit}`SameValueZero` of the
value and each element in order, including two NaNs;
 the method {lit}`Array.prototype.join` at a string, on an array of strings; the method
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
-/

@[expose] public section

namespace Translator.JavaScript

/-- The arguments and control of a JavaScript array callback. A continuing step combines the
result of the remaining elements with the value of the call. -/
structure ArrayIteration (State Result : Type) where
  /-- The arguments that precede the element, index and array. -/
  leading : State → List Value
  /-- The result at the end of the array. -/
  finish : State → Option Result
  /-- The result of stopping, or the next state and the function on the remaining result. -/
  step : ℕ → Value → Option (Result ⊕ (State × (Result → Result)))

set_option inductive.autoPromoteIndices false in
/-- Evaluates successive calls of an array method up to a short circuit or the end of the array.
The intermediate callback result is explicit, as in the factoring of evaluation rules of
{cite "chargueraud2013pretty"}[Section 2]. -/
inductive ArrayFold {State Result : Type} (iteration : ArrayIteration State Result)
    (calls : Host → Value → Value → List Value → Value → Prop) :
    Host → Value → Value → ℕ → State → List Value → Result → Prop
  /-- The result of exhausting the array. -/
  | nil {host callback whole index state result} : iteration.finish state = some result →
      ArrayFold iteration calls host callback whole index state [] result
  /-- The current call gives the result without visiting the tail. -/
  | stop {host callback whole index state value reply rest result} :
      calls host callback .undefined (iteration.leading state ++
        [value, .number index, whole]) reply →
      iteration.step index reply = some (.inl result) →
      ArrayFold iteration calls host callback whole index state (value :: rest) result
  /-- The current call continues with the next index and state. -/
  | next {host callback whole index state value reply rest nextState combine result} :
      calls host callback .undefined (iteration.leading state ++
        [value, .number index, whole]) reply →
      iteration.step index reply = some (.inr (nextState, combine)) →
      ArrayFold iteration calls host callback whole (index + 1) nextState rest result →
      ArrayFold iteration calls host callback whole index state (value :: rest) (combine result)

/-- Returns false at the first failed predicate, or true at the end. -/
def everyIteration : ArrayIteration Unit Bool where
  leading _ := []
  finish _ := some true
  step _ value := match value with
    | .boolean false => some (.inl false)
    | .boolean true => some (.inr ((), id))
    | _ => none

/-- Returns the index of the first successful predicate. -/
def findIndexIteration : ArrayIteration Unit ℕ where
  leading _ := []
  finish _ := none
  step index value := match value with
    | .boolean true => some (.inl index)
    | .boolean false => some (.inr ((), id))
    | _ => none

/-- Collects the callback results in their original order. -/
def mapIteration : ArrayIteration Unit (List Value) where
  leading _ := []
  finish _ := some []
  step _ value := some (.inr ((), List.cons value))

/-- Passes the previous result as the leading argument of the next callback. -/
def reduceIteration : ArrayIteration Value Value where
  leading value := [value]
  finish := some
  step _ value := some (.inr (value, id))

set_option inductive.autoPromoteIndices false in
/-- The value that the call of a built-in object gives with a value of {lit}`this` and arguments. -/
inductive Intrinsic.Calls (calls : Host → Value → Value → List Value → Value → Prop) :
    Host → Intrinsic → Value → List Value → Value → Prop
  /-- The function {lit}`from` of the constructor {lit}`Array` at a string with fewer than
  $`2^{32}` code points the array of the strings of its code points, in order. -/
  | arrayFrom {host : Host} {string : String} :
    string.toList.length < 2 ^ 32 →
    Intrinsic.Calls calls host .arrayFrom (.intrinsic .array) [.string string]
      (.array (string.toList.map fun character ↦ .string (String.singleton character)))
  /-- The method {lit}`every` of an array at a callback whether the callback gives {lit}`true` at
  every element, up to the first at which it gives {lit}`false`. -/
  | arrayEvery {host : Host} {values : List Value} {callback : Value} {result : Bool} :
    ArrayFold everyIteration calls host callback (.array values) 0 () values result →
    Intrinsic.Calls calls host .arrayEvery (.array values) [callback] (.boolean result)
  /-- The method {lit}`includes` of an array at a value whether an element equals the value. -/
  | arrayIncludes {host : Host} {values : List Value} {target : Value} {result : Bool} :
    includes? target values = some result →
    Intrinsic.Calls calls host .arrayIncludes (.array values) [target] (.boolean result)
  /-- The method {lit}`map` of an array of fewer than $`2^{32}` elements at a callback the array of
  the values that the callback gives at its elements, in order. -/
  | arrayMap {host : Host} {values : List Value} {callback : Value} {results : List Value} :
    values.length < 2 ^ 32 →
    ArrayFold mapIteration calls host callback (.array values) 0 () values results →
    Intrinsic.Calls calls host .arrayMap (.array values) [callback] (.array results)
  /-- The ByteArray constructor's empty {lit}`of` call. -/
  | uint8ArrayOf {host} : Intrinsic.Calls calls host .uint8ArrayOf (.intrinsic .uint8Array) []
      (.bytes ByteArray.empty)
  /-- The typed-array constructor copies an array of represented elements in order. -/
  | uint8ArrayFrom {host} {xs : List UInt8} : xs.length < 2 ^ 32 →
    Intrinsic.Calls calls host .uint8ArrayFrom (.intrinsic .uint8Array)
      [.array (xs.map (fun x : UInt8 ↦ Value.number x.toNat))] (.bytes ⟨xs.toArray⟩)
  /-- The FloatArray constructor's empty {lit}`of` call. -/
  | float64ArrayOf {host} : Intrinsic.Calls calls host .float64ArrayOf (.intrinsic .float64Array) []
      (.floats FloatArray.empty)
  /-- The typed-array constructor copies an array of represented elements in order. -/
  | float64ArrayFrom {host} {xs : List Float} : xs.length < 2 ^ 32 →
    Intrinsic.Calls calls host .float64ArrayFrom (.intrinsic .float64Array)
      [.array (xs.map (Value.binary64))] (.floats ⟨xs.toArray⟩)
  /-- The floor operation on one binary64 operand. -/
  | mathFloor {host x} : Intrinsic.Calls calls host .mathFloor (.intrinsic .math)
      [.binary64 x] (.binary64 (Float.floor x))
  /-- The ceil operation on one binary64 operand. -/
  | mathCeil {host x} : Intrinsic.Calls calls host .mathCeil (.intrinsic .math)
      [.binary64 x] (.binary64 (Float.ceil x))
  /-- The abs operation on one binary64 operand. -/
  | mathAbs {host x} : Intrinsic.Calls calls host .mathAbs (.intrinsic .math)
      [.binary64 x] (.binary64 (Float.abs x))
  /-- The method {lit}`reduce` of an array at a callback and an initial value the value that the
  callback gives from the initial value on at every element in turn. -/
  | arrayReduce {host : Host} {values : List Value} {callback initial result : Value} :
    ArrayFold reduceIteration calls host callback (.array values) 0 initial values result →
    Intrinsic.Calls calls host .arrayReduce (.array values) [callback, initial] result
  /-- The method {lit}`join` of an array of strings at a string the strings of the array with the
  string between every two of them. -/
  | arrayJoin {host : Host} {values : List Value} {separator : String} {strings : List String} :
    stringsOf? values = some strings →
    Intrinsic.Calls calls host .arrayJoin (.array values) [.string separator]
      (.string (separator.intercalate strings))
  /-- The method {lit}`slice` of an array of fewer than $`2^{32}` elements at two numbers the
  elements from the first index up to the second, the end of the array where the second lies
  past it. -/
  | arraySlice {host : Host} {values : List Value} {start finish : ℕ} :
    values.length < 2 ^ 32 →
    Intrinsic.Calls calls host .arraySlice (.array values) [.number start, .number finish]
      (.array ((values.drop start).take (finish - start)))
  /-- The method {lit}`findIndex` of an array at a callback the index of the first element at which
  the callback gives {lit}`true`. -/
  | arrayFindIndex {host : Host} {values : List Value} {callback : Value} {index : ℕ} :
    ArrayFold findIndexIteration calls host callback (.array values) 0 () values index →
    Intrinsic.Calls calls host .arrayFindIndex (.array values) [callback] (.number index)
  /-- The absolute value of an exactly represented integer. -/
  | integerAbs {host x} : x.natAbs < 2 ^ 53 →
    Intrinsic.Calls calls host .mathAbs (.intrinsic .math) [.ofInt x] (.number x.natAbs)
  /-- The minimum of two exactly represented integers. -/
  | integerMin {host x y} : x.natAbs < 2 ^ 53 → y.natAbs < 2 ^ 53 →
    Intrinsic.Calls calls host .mathMin (.intrinsic .math) [.ofInt x, .ofInt y] (.ofInt (min x y))
  /-- The maximum of two exactly represented integers. -/
  | integerMax {host x y} : x.natAbs < 2 ^ 53 → y.natAbs < 2 ^ 53 →
    Intrinsic.Calls calls host .mathMax (.intrinsic .math) [.ofInt x, .ofInt y] (.ofInt (max x y))
  /-- The function {lit}`min` of {lit}`Math` at two numbers below $`2^{53}` the lesser. -/
  | mathMin {host : Host} {left right : ℕ} :
    left < 2 ^ 53 → right < 2 ^ 53 →
    Intrinsic.Calls calls host .mathMin (.intrinsic .math) [.number left, .number right]
      (.number (min left right))
  /-- The function {lit}`max` of {lit}`Math` at two numbers below $`2^{53}` the greater. -/
  | mathMax {host : Host} {left right : ℕ} :
    left < 2 ^ 53 → right < 2 ^ 53 →
    Intrinsic.Calls calls host .mathMax (.intrinsic .math) [.number left, .number right]
      (.number (max left right))
  /-- The method {lit}`toUpperCase` of a string of code points below $`2^{7}` the string of their
  capitals, as {name}`Char.toUpper` gives them. -/
  | stringToUpperCase {host : Host} {string : String} {arguments : List Value} :
    (∀ character ∈ string.toList, character.toNat < 2 ^ 7) →
    Intrinsic.Calls calls host .stringToUpperCase (.string string) arguments
      (.string (string.map Char.toUpper))

end Translator.JavaScript

namespace Translator.JavaScript

open TypeScript

mutual

/-- The value that an expression evaluates to in an environment. -/
inductive Evaluates : Host → Environment → Expression → Value → Prop
  /-- A name the value that the environment binds it to. -/
  | identifier {host : Host} {environment : Environment} {name : String} {value : Value} :
    environment.lookup name = some value → Evaluates host environment (.identifier name) value
  /-- A name that a file imports the value that the host gives it. -/
  | symbol {host : Host} {environment : Environment} {symbol : Symbol} :
    Evaluates host environment (.symbol symbol) (host.symbolValue symbol)
  /-- A literal its value. -/
  | literal {host : Host} {environment : Environment} {literal : Literal} :
    Evaluates host environment (.literal literal) (.ofLiteral literal)
  /-- A property of a value. -/
  | member {host : Host} {environment : Environment} {object : Expression} {name : String}
    {whole value : Value} :
    Evaluates host environment object whole → host.Property whole name value →
    Evaluates host environment (.member object name) value
  /-- An element of an array by its index, {lit}`undefined` past its end. -/
  | element {host : Host} {environment : Environment} {object index : Expression}
    {values : List Value} {position : ℕ} :
    Evaluates host environment object (.array values) →
    Evaluates host environment index (.number position) →
    Evaluates host environment (.element object index) (values.getD position .undefined)
  /-- A numeric zero literal can also be read as binary64 positive zero. -/
  | floatZero {host environment} :
    Evaluates host environment (.literal (.number 0)) (.binary64 default)
  /-- An integer-indexed exotic object gives its numeric element or undefined. -/
  | bufferElement {host environment object index buffer i v} :
    Evaluates host environment object buffer → Evaluates host environment index (.number i) →
    buffer.bufferElement? i = some v → Evaluates host environment (.element object index) v
  /-- Coalescing a numeric value returns that value. -/
  | coalesceNumber {host environment left right v} : Evaluates host environment left v →
    v.isNumber → Evaluates host environment (.binary .coalesce left right) v
  /-- Coalescing an out-of-bounds read evaluates the default expression. -/
  | coalesceUndefined {host environment left right v} : Evaluates host environment left .undefined →
    Evaluates host environment right v → Evaluates host environment (.binary .coalesce left right) v
  /-- Bitwise complement inverts the low 32 bits and returns a signed number. -/
  | complement {host environment term v n} : Evaluates host environment term v →
    v.word32? = some n →
    Evaluates host environment (.unary .complement term) (.signedWord (2 ^ 32 - 1 - n))
  /-- The call of a function that is no property, with {lit}`undefined` as {lit}`this`. -/
  | call {host : Host} {environment : Environment} {callee : Expression}
    {arguments : List Expression} {function result : Value} {values : List Value} :
    (∀ object name, callee ≠ .member object name) → (∀ inner, callee ≠ .parenthesized inner) →
    Evaluates host environment callee function → EvaluatesAll host environment arguments values →
    Calls host function .undefined values result →
    Evaluates host environment (.call callee arguments) result
  /-- The call of a property of a value, with the value as {lit}`this`. -/
  | method {host : Host} {environment : Environment} {object : Expression} {name : String}
    {arguments : List Expression} {whole function result : Value} {values : List Value} :
    Evaluates host environment object whole → host.Property whole name function →
    EvaluatesAll host environment arguments values → Calls host function whole values result →
    Evaluates host environment (.call (.member object name) arguments) result
  /-- The call of a function between parentheses, as the call of the function. -/
  | callParenthesized {host : Host} {environment : Environment} {callee : Expression}
    {arguments : List Expression} {result : Value} :
    Evaluates host environment (.call callee arguments) result →
    Evaluates host environment (.call (.parenthesized callee) arguments) result
  /-- A generic function at type arguments the function. -/
  | instantiation {host : Host} {environment : Environment} {expression : Expression}
    {types : List TypeExpression} {value : Value} :
    Evaluates host environment expression value →
    Evaluates host environment (.instantiation expression types) value
  /-- An arrow function the closure over the environment. -/
  | arrow {host : Host} {environment : Environment} {typeParameters : List TypeParameter}
    {parameters : List Parameter} {layout : Layout} {result : Option TypeExpression} {body : Body} :
    Evaluates host environment (.arrow typeParameters parameters layout result body)
      (.closure environment parameters body)
  /-- An object the literal object of its properties, the last first. -/
  | object {host : Host} {environment : Environment} {properties : List Property}
    {values : List (String × Value)} :
    EvaluatesProperties host environment properties values →
    Evaluates host environment (.object properties) (.object values.reverse)
  /-- An array the array of its elements. -/
  | array {host : Host} {environment : Environment} {elements : List Expression}
    {values : List Value} :
    EvaluatesAll host environment elements values →
    Evaluates host environment (.array elements) (.array values)
  /-- The negation of a boolean. -/
  | not {host : Host} {environment : Environment} {operand : Expression} {value : Bool} :
    Evaluates host environment operand (.boolean value) →
    Evaluates host environment (.not operand) (.boolean !value)
  /-- An expression between parentheses its value. -/
  | parenthesized {host : Host} {environment : Environment} {expression : Expression}
    {value : Value} :
    Evaluates host environment expression value →
    Evaluates host environment (.parenthesized expression) value
  /-- An expression whose arrays TypeScript reads as tuples its value. -/
  | asConst {host : Host} {environment : Environment} {expression : Expression} {value : Value} :
    Evaluates host environment expression value →
    Evaluates host environment (.asConst expression) value
  /-- The conjunction of a boolean that does not hold and any operand, which it never evaluates. -/
  | andFalse {host : Host} {environment : Environment} {left right : Expression} :
    Evaluates host environment left (.boolean false) →
    Evaluates host environment (.binary .and left right) (.boolean false)
  /-- The conjunction of a boolean that holds and an operand, the value of the operand. -/
  | andTrue {host : Host} {environment : Environment} {left right : Expression} {value : Value} :
    Evaluates host environment left (.boolean true) → Evaluates host environment right value →
    Evaluates host environment (.binary .and left right) value
  /-- The disjunction of a boolean that holds and any operand, which it never evaluates. -/
  | orTrue {host : Host} {environment : Environment} {left right : Expression} :
    Evaluates host environment left (.boolean true) →
    Evaluates host environment (.binary .or left right) (.boolean true)
  /-- The disjunction of a boolean that does not hold and an operand, the value of the operand. -/
  | orFalse {host : Host} {environment : Environment} {left right : Expression} {value : Value} :
    Evaluates host environment left (.boolean false) → Evaluates host environment right value →
    Evaluates host environment (.binary .or left right) value
  /-- An operator of comparison the boolean that it gives at the values of its operands. -/
  | compare {host : Host} {environment : Environment} {operator : BinaryOperator}
    {left right : Expression} {leftValue rightValue : Value} {result : Bool} :
    Evaluates host environment left leftValue → Evaluates host environment right rightValue →
    compare? operator leftValue rightValue = some result →
    Evaluates host environment (.binary operator left right) (.boolean result)
  /-- An arithmetic operator the exact number that it gives at two numbers, where both numbers and
  the exact number lie below $`2^{53}`. -/
  | arithmetic {host : Host} {environment : Environment} {operator : BinaryOperator}
    {left right : Expression} {leftValue rightValue result : ℕ} :
    Evaluates host environment left (.number leftValue) →
    Evaluates host environment right (.number rightValue) →
    arithmetic? operator leftValue rightValue = some result →
    leftValue < 2 ^ 53 → rightValue < 2 ^ 53 → result < 2 ^ 53 →
    Evaluates host environment (.binary operator left right) (.number result)
  /-- Subtraction of exactly represented integers with exactly representable difference. -/
  | integerSubtract {host environment left right} {x y : Int} :
    Evaluates host environment left (.ofInt x) → Evaluates host environment right (.ofInt y) →
    x.natAbs < 2 ^ 53 → y.natAbs < 2 ^ 53 → (x - y).natAbs < 2 ^ 53 →
    Evaluates host environment (.binary .subtract left right) (.ofInt (x - y))
  /-- A bitwise binary operator converts its operands to words before computing its result. -/
  | bitwise {host environment operator left right x y z} :
    Evaluates host environment left x → Evaluates host environment right y →
    bitwise? operator x y = some z → Evaluates host environment (.binary operator left right) z
  /-- An arithmetic operator on two binary64 operands. -/
  | floatArithmetic {host environment operator left right x y z} :
    Evaluates host environment left (.binary64 x) → Evaluates host environment right (.binary64 y) →
    floatArithmetic? operator x y = some z →
    Evaluates host environment (.binary operator left right) (.binary64 z)
  /-- Unary minus on a binary64 operand, including signed zeros. -/
  | floatNegate {host environment expression x} :
    Evaluates host environment expression (.binary64 x) →
    Evaluates host environment (.unary .negate expression) (.binary64 (-x))
  /-- A condition that holds the value of its first branch. -/
  | conditionalTrue {host : Host} {environment : Environment}
    {condition whenTrue whenFalse : Expression} {value : Value} :
    Evaluates host environment condition (.boolean true) →
    Evaluates host environment whenTrue value →
    Evaluates host environment (.conditional condition whenTrue whenFalse) value
  /-- A condition that does not hold the value of its second branch. -/
  | conditionalFalse {host : Host} {environment : Environment}
    {condition whenTrue whenFalse : Expression} {value : Value} :
    Evaluates host environment condition (.boolean false) →
    Evaluates host environment whenFalse value →
    Evaluates host environment (.conditional condition whenTrue whenFalse) value

/-- The values that expressions evaluate to in an environment, in order. -/
inductive EvaluatesAll : Host → Environment → List Expression → List Value → Prop
  /-- No expressions no values. -/
  | nil {host : Host} {environment : Environment} : EvaluatesAll host environment [] []
  /-- The value of the first expression before those of the rest. -/
  | cons {host : Host} {environment : Environment} {expression : Expression}
    {rest : List Expression} {value : Value} {values : List Value} :
    Evaluates host environment expression value → EvaluatesAll host environment rest values →
    EvaluatesAll host environment (expression :: rest) (value :: values)

/-- The values that the properties of an object evaluate to in an environment, each by its name,
in order. -/
inductive EvaluatesProperties : Host → Environment → List Property → List (String × Value) → Prop
  /-- No properties no values. -/
  | nil {host : Host} {environment : Environment} : EvaluatesProperties host environment [] []
  /-- The value of the first property before those of the rest. -/
  | cons {host : Host} {environment : Environment} {documentation : Option Documentation}
    {name : String} {expression : Expression} {rest : List Property} {value : Value}
    {values : List (String × Value)} :
    Evaluates host environment expression value → EvaluatesProperties host environment rest values →
    EvaluatesProperties host environment (.mk documentation name expression :: rest)
      ((name, value) :: values)
  /-- The value of a computed property, by the string that its key evaluates to, before those of
  the rest. -/
  | computed {host : Host} {environment : Environment} {key expression : Expression}
    {rest : List Property} {name : String} {value : Value} {values : List (String × Value)} :
    Evaluates host environment key (.string name) → Evaluates host environment expression value →
    EvaluatesProperties host environment rest values →
    EvaluatesProperties host environment (.computed key expression :: rest)
      ((name, value) :: values)

/-- The value that the call of a function gives with a value of {lit}`this` and arguments. -/
inductive Calls : Host → Value → Value → List Value → Value → Prop
  /-- An arrow function its body in the environment it closes over, after the names that its
  parameters bind its arguments to, whatever the value of {lit}`this`. -/
  | closure {host : Host} {captured : Environment} {parameters : List Parameter} {body : Body}
    {this : Value} {arguments : List Value} {bound : Environment} {result : Value} :
    bindParameters? parameters arguments = some bound →
    EvaluatesBody host (bound ++ captured) body result →
    Calls host (.closure captured parameters body) this arguments result
  /-- A built-in object the value that the model gives its call. -/
  | intrinsic {host : Host} {intrinsic : Intrinsic} {this : Value} {arguments : List Value}
    {result : Value} :
    Intrinsic.Calls Calls host intrinsic this arguments result →
    Calls host (.intrinsic intrinsic) this arguments result
  /-- Every other function the value that the host gives its call. -/
  | host {host : Host} {function this : Value} {arguments : List Value} {result : Value} :
    (∀ captured parameters body, function ≠ .closure captured parameters body) →
    (∀ intrinsic, function ≠ .intrinsic intrinsic) →
    host.call function this arguments result → Calls host function this arguments result

/-- The value that the body of an arrow function gives in an environment. -/
inductive EvaluatesBody : Host → Environment → Body → Value → Prop
  /-- An expression its value. -/
  | expression {host : Host} {environment : Environment} {expression : Expression} {value : Value} :
    Evaluates host environment expression value →
    EvaluatesBody host environment (.expression expression) value
  /-- A block the value that its statements return. -/
  | block {host : Host} {environment : Environment} {statements : List Statement} {value : Value} :
    EvaluatesStatements host environment statements value →
    EvaluatesBody host environment (.block statements) value

/-- The value that statements return in an environment. Every constant declaration requires its
name to be distinct from later constant declarations in the same block and removes every
uninitialized block constant from the environment while its initializer evaluates, modeling the
temporal dead zone of ECMA-262 block-scoped constants. -/
inductive EvaluatesStatements : Host → Environment → List Statement → Value → Prop
  /-- A constant binds its name to its value for the statements after it, where its name is unique
  among later constants in the block and its initializer evaluates with every uninitialized block
  constant masked out of the environment. -/
  | constant {host : Host} {environment : Environment} {documentation : Option Documentation}
    {name : String} {type : Option TypeExpression} {expression : Expression} {rest : List Statement}
    {value result : Value} :
    name ∉ declaredNames rest →
    Evaluates host (mask (name :: declaredNames rest) environment) expression value →
    EvaluatesStatements host ((name, value) :: environment) rest result →
    EvaluatesStatements host environment
      (.constant documentation false name type expression :: rest) result
  /-- A return returns its value, evaluated with every later block constant masked out of the
  environment. -/
  | «return» {host : Host} {environment : Environment} {expression : Expression}
    {rest : List Statement} {value : Value} :
    Evaluates host (mask (declaredNames rest) environment) expression value →
    EvaluatesStatements host environment (.return expression :: rest) value
  /-- A return where a condition holds returns its value, evaluated with every later block constant
  masked out of the environment. -/
  | returnWhenTrue {host : Host} {environment : Environment} {condition expression : Expression}
    {rest : List Statement} {value : Value} :
    Evaluates host (mask (declaredNames rest) environment) condition (.boolean true) →
    Evaluates host (mask (declaredNames rest) environment) expression value →
    EvaluatesStatements host environment (.returnWhen condition expression :: rest) value
  /-- A return where a condition does not hold returns what the statements after it return, with the
  condition evaluated while every later block constant is masked out of the environment. -/
  | returnWhenFalse {host : Host} {environment : Environment} {condition expression : Expression}
    {rest : List Statement} {value : Value} :
    Evaluates host (mask (declaredNames rest) environment) condition (.boolean false) →
    EvaluatesStatements host environment rest value →
    EvaluatesStatements host environment (.returnWhen condition expression :: rest) value
  /-- A choice of two blocks returns what the block that its condition chooses returns, with the
  condition and the block evaluated while every later block constant is masked out of the
  environment. -/
  | ifElse {host : Host} {environment : Environment} {condition : Expression}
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
    {overloads : List Member} {typeParameters : List TypeParameter} {parameters : List Parameter}
    {optional : Bool} {result : TypeExpression} {statements : List Statement} :
    (∀ type rest, parameters ≠ .mk (.identifier "this") type :: rest) →
    Declares host environment
      (.function documentation exported name overloads typeParameters parameters optional result
        statements)
      (.closure environment parameters (.block statements))

end Translator.JavaScript

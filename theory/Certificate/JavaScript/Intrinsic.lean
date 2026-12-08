/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.JavaScript.Value

/-!
# Intrinsic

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
-/

@[expose] public section

namespace Translator.JavaScript

/-- The arguments and control of a JavaScript array callback. A continuing step combines the
result of the remaining elements with the value of the call. -/
structure ArrayIteration (State Result : Type) where
  /-- The arguments that precede the element, the index, and the array. -/
  leading : State → List Value
  /-- The result at the end of the array. -/
  finish : State → Option Result
  /-- The result of stopping, or the next state and the function on the remaining result. -/
  step : ℕ → Value → Option (Result ⊕ (State × (Result → Result)))

set_option inductive.autoPromoteIndices false in
/-- Evaluates calls of an array method up to a short circuit or the end of the array, keeping
the intermediate callback result explicit in the style of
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

/-- Returns {lit}`false` at the first failed predicate, or {lit}`true` at the end. -/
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

/-- Collects the callback results in order. -/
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
  /-- The empty byte-array constructor {lit}`Uint8Array.of()`. -/
  | uint8ArrayOf {host : Host} :
    Intrinsic.Calls calls host .uint8ArrayOf (.intrinsic .uint8Array) [] (.bytes ByteArray.empty)
  /-- The constructor {lit}`Uint8Array.from` copying an array of byte numbers in order. -/
  | uint8ArrayFrom {host : Host} {xs : List UInt8} : xs.length < 2 ^ 32 →
    Intrinsic.Calls calls host .uint8ArrayFrom (.intrinsic .uint8Array)
      [.array (xs.map fun x : UInt8 ↦ Value.number x.toNat)] (.bytes ⟨xs.toArray⟩)
  /-- The empty float-array constructor {lit}`Float64Array.of()`. -/
  | float64ArrayOf {host : Host} :
    Intrinsic.Calls calls host .float64ArrayOf (.intrinsic .float64Array) []
      (.floats FloatArray.empty)
  /-- The constructor {lit}`Float64Array.from` copying an array of binary64 numbers in order. -/
  | float64ArrayFrom {host : Host} {xs : List Float} : xs.length < 2 ^ 32 →
    Intrinsic.Calls calls host .float64ArrayFrom (.intrinsic .float64Array)
      [.array (xs.map Value.binary64)] (.floats ⟨xs.toArray⟩)
  /-- The function {lit}`Math.floor` on a binary64 number. -/
  | mathFloor {host : Host} {x : Float} :
    Intrinsic.Calls calls host .mathFloor (.intrinsic .math) [.binary64 x]
      (.binary64 (Float.floor x))
  /-- The function {lit}`Math.ceil` on a binary64 number. -/
  | mathCeil {host : Host} {x : Float} :
    Intrinsic.Calls calls host .mathCeil (.intrinsic .math) [.binary64 x]
      (.binary64 (Float.ceil x))
  /-- The function {lit}`Math.abs` on a binary64 number. -/
  | mathAbs {host : Host} {x : Float} :
    Intrinsic.Calls calls host .mathAbs (.intrinsic .math) [.binary64 x]
      (.binary64 (Float.abs x))
  /-- The function {lit}`Math.sqrt` on a binary64 number. -/
  | mathSqrt {host : Host} {x : Float} :
    Intrinsic.Calls calls host .mathSqrt (.intrinsic .math) [.binary64 x]
      (.binary64 (Float.sqrt x))
  /-- The function {lit}`Math.imul` on two 32-bit unsigned numbers returning their 32-bit
  product. -/
  | mathImul {host : Host} {left right : UInt32} :
    Intrinsic.Calls calls host .mathImul (.intrinsic .math)
      [.number left.toNat, .number right.toNat] (.signedWord (left * right).toNat)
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
  /-- The function {lit}`Math.abs` on an integer with magnitude below $`2^{53}`. -/
  | integerAbs {host : Host} {x : Int} : x.natAbs < 2 ^ 53 →
    Intrinsic.Calls calls host .mathAbs (.intrinsic .math) [.ofInt x] (.number x.natAbs)
  /-- The function {lit}`Math.min` on two integers with magnitudes below $`2^{53}`. -/
  | integerMin {host : Host} {x y : Int} : x.natAbs < 2 ^ 53 → y.natAbs < 2 ^ 53 →
    Intrinsic.Calls calls host .mathMin (.intrinsic .math) [.ofInt x, .ofInt y] (.ofInt (min x y))
  /-- The function {lit}`Math.max` on two integers with magnitudes below $`2^{53}`. -/
  | integerMax {host : Host} {x y : Int} : x.natAbs < 2 ^ 53 → y.natAbs < 2 ^ 53 →
    Intrinsic.Calls calls host .mathMax (.intrinsic .math) [.ofInt x, .ofInt y] (.ofInt (max x y))
  /-- The function {lit}`Math.min` on two binary64 numbers. -/
  | floatMin {host : Host} {left right : Float} :
    Intrinsic.Calls calls host .mathMin (.intrinsic .math) [.binary64 left, .binary64 right]
      (.binary64 (min left right))
  /-- The function {lit}`Math.max` on two binary64 numbers. -/
  | floatMax {host : Host} {left right : Float} :
    Intrinsic.Calls calls host .mathMax (.intrinsic .math) [.binary64 left, .binary64 right]
      (.binary64 (max left right))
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

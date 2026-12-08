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

set_option inductive.autoPromoteIndices false in
/-- Whether a callback gives {lit}`true` at every element of an array from an index on, up to the
first element at which it gives {lit}`false`, each called with {lit}`undefined` as {lit}`this` and
with the element, its index, and the whole array. -/
inductive Every (calls : Host → Value → Value → List Value → Value → Prop) :
    Host → Value → Value → ℕ → List Value → Bool → Prop
  /-- No elements {lit}`true`. -/
  | nil {host : Host} {callback whole : Value} {index : ℕ} :
    Every calls host callback whole index [] true
  /-- An element at which the callback gives {lit}`false` {lit}`false`, without the rest. -/
  | stop {host : Host} {callback whole : Value} {index : ℕ} {value : Value} {rest : List Value} :
    calls host callback .undefined [value, .number index, whole] (.boolean false) →
    Every calls host callback whole index (value :: rest) false
  /-- An element at which the callback gives {lit}`true` what the rest give. -/
  | next {host : Host} {callback whole : Value} {index : ℕ} {value : Value} {rest : List Value}
    {result : Bool} :
    calls host callback .undefined [value, .number index, whole] (.boolean true) →
    Every calls host callback whole (index + 1) rest result →
    Every calls host callback whole index (value :: rest) result

set_option inductive.autoPromoteIndices false in
/-- The index of the first element of an array from an index on at which a callback gives
{lit}`true`, each called with {lit}`undefined` as {lit}`this` and with the element, its index, and
the whole array. -/
inductive FindsIndex (calls : Host → Value → Value → List Value → Value → Prop) :
    Host → Value → Value → ℕ → List Value → ℕ → Prop
  /-- An element at which the callback gives {lit}`true` its index. -/
  | found {host : Host} {callback whole : Value} {index : ℕ} {value : Value} {rest : List Value} :
    calls host callback .undefined [value, .number index, whole] (.boolean true) →
    FindsIndex calls host callback whole index (value :: rest) index
  /-- An element at which the callback gives {lit}`false` what the rest give. -/
  | next {host : Host} {callback whole : Value} {index result : ℕ} {value : Value}
    {rest : List Value} :
    calls host callback .undefined [value, .number index, whole] (.boolean false) →
    FindsIndex calls host callback whole (index + 1) rest result →
    FindsIndex calls host callback whole index (value :: rest) result

set_option inductive.autoPromoteIndices false in
/-- The values that a callback gives at the elements of an array from an index on, in order, each
called with {lit}`undefined` as {lit}`this` and with the element, its index, and the whole
array. -/
inductive Maps (calls : Host → Value → Value → List Value → Value → Prop) :
    Host → Value → Value → ℕ → List Value → List Value → Prop
  /-- No elements no values. -/
  | nil {host : Host} {callback whole : Value} {index : ℕ} :
    Maps calls host callback whole index [] []
  /-- The value at the first element before those at the rest. -/
  | cons {host : Host} {callback whole : Value} {index : ℕ} {value result : Value}
    {rest results : List Value} :
    calls host callback .undefined [value, .number index, whole] result →
    Maps calls host callback whole (index + 1) rest results →
    Maps calls host callback whole index (value :: rest) (result :: results)

set_option inductive.autoPromoteIndices false in
/-- The value that a callback gives from a value on at the elements of an array from an index on,
in order, each called with {lit}`undefined` as {lit}`this` and with the value that the call before
gives, the element, its index, and the whole array. -/
inductive Reduces (calls : Host → Value → Value → List Value → Value → Prop) :
    Host → Value → Value → ℕ → Value → List Value → Value → Prop
  /-- No elements the value. -/
  | nil {host : Host} {callback whole accumulator : Value} {index : ℕ} :
    Reduces calls host callback whole index accumulator [] accumulator
  /-- The first element the value that the callback gives at the value and the element, from which
  the rest go on. -/
  | cons {host : Host} {callback whole accumulator value next result : Value} {index : ℕ}
    {rest : List Value} :
    calls host callback .undefined [accumulator, value, .number index, whole] next →
    Reduces calls host callback whole (index + 1) next rest result →
    Reduces calls host callback whole index accumulator (value :: rest) result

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
    Every calls host callback (.array values) 0 values result →
    Intrinsic.Calls calls host .arrayEvery (.array values) [callback] (.boolean result)
  /-- The method {lit}`includes` of an array at a value whether an element equals the value. -/
  | arrayIncludes {host : Host} {values : List Value} {target : Value} {result : Bool} :
    includes? target values = some result →
    Intrinsic.Calls calls host .arrayIncludes (.array values) [target] (.boolean result)
  /-- The method {lit}`map` of an array of fewer than $`2^{32}` elements at a callback the array of
  the values that the callback gives at its elements, in order. -/
  | arrayMap {host : Host} {values : List Value} {callback : Value} {results : List Value} :
    values.length < 2 ^ 32 → Maps calls host callback (.array values) 0 values results →
    Intrinsic.Calls calls host .arrayMap (.array values) [callback] (.array results)
  /-- The method {lit}`reduce` of an array at a callback and an initial value the value that the
  callback gives from the initial value on at every element in turn. -/
  | arrayReduce {host : Host} {values : List Value} {callback initial result : Value} :
    Reduces calls host callback (.array values) 0 initial values result →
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
    FindsIndex calls host callback (.array values) 0 values index →
    Intrinsic.Calls calls host .arrayFindIndex (.array values) [callback] (.number index)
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

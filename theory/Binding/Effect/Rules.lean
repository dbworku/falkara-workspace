/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Binding.Effect.Rules.Number
public import Binding.Effect.Rules.Stream

/-!
# Rules

The module defines the rule by which Effect implements every primitive of the translator: the
arithmetic of the rational numbers by the module {lit}`Rational`, the options by the module
{lit}`Option`, the streams and the sequences by the module {lit}`Stream`, and the sums by the module
{lit}`Result`, each a template of the call of its function on the explicit arguments of the
primitive and the trust that the rule earns.

## Implementation Notes

The rules lie in the binding rather than in the translator, as every statement that they assume is
an assumption of the binding about Effect, which an auditor reads beside the vectors that check it,
without the translator that applies them.

The rule is a function of the primitive by cases, which gives a primitive that none of its cases
takes to the rule of the numbers, and that to the rule of the streams, the sequences, the sums, the
computations, and the resumptions, whose primitive without a case is unavailable, so a primitive
without a rule is unavailable, which the check of the rule of every primitive refuses.

The constructors of an option are structural, as {lit}`Option.some` and {lit}`Option.none` of
Effect hold the values that those of Lean hold, and so is the right summand of a sum, which
{lit}`Result.succeed` holds, as the right summand of a sum is the success of a result, and so is
the left summand, which {lit}`Result.fail` holds, as the left summand is the failure, while every
other function of {lit}`Option` and every function of {lit}`Rational`, {lit}`Stream`, and
{lit}`Result` is an assumption, which a vector checks against the value that the kernel of Lean
computes.

The checked quotient of two rational numbers is {lit}`Rational.divide`, which gives an option, and
the quotient of Mathlib, which is 0 where the divisor is 0, is the value of that option or else 0,
by {lit}`Option.getOrElse` with a capture-free thunk {lit}`() => Rational.fromBigInt(0n)`. The
binary map of two options is {lit}`Option.zipWith`, which takes the two options first and a function
of both values at once.

A boolean is {lit}`true` or {lit}`false`, structurally, a natural number a number, a character a
string of one code point, a string a string, and a list an array, as Effect takes an array for a
list. An operation on plain data is the JavaScript of the language itself, whose model proves its
rule: the length, {lit}`every`, {lit}`includes`, {lit}`map`, {lit}`reduce` at an initial value, and
{lit}`join('')` of an array, the characters of a string by the built-in {lit}`Array.from`, which a
file reads after {lit}`globalThis` where it imports the module {lit}`Array` of Effect, the capital
of a character by {lit}`toUpperCase` between {lit}`a` and {lit}`z`, the operators of the order, of
the equality, and of the booleans, and the prefix of a list of whose elements a predicate holds by a
closed helper calling {lit}`every`, {lit}`slice`, and {lit}`findIndex`, so the list and the
predicate evaluate once and stop at the first element that fails the predicate without allocating an
array of booleans.

The first and the last element of a list are an option, which {lit}`Array.head` and
{lit}`Array.last` of Effect give, as Effect gives the options, and an option that a rule built of
an element read by its index would hold the type of the element or {lit}`undefined`, which
TypeScript gives an element read by its index. Every function of the options and of the sums, such
as {lit}`Option.exists`, {lit}`Option.getOrElse`, {lit}`Option.map`, {lit}`Option.zipWith`, and
{lit}`Result.map`, is that of Effect, as Effect gives the types of the domain with their
operations, so the rule names the operation of Effect rather than reading the tag of an option.

A string followed by a character is the concatenation of two strings, {lit}`s + c`, as a character
is a string of one code point, and the rule assumes it, as a string that JavaScript holds is bounded
in length.

An element of a list by its index is its element, and the default of the type of its elements beyond
its end, where Lean panics and gives the default, which the reading gives the rule as an argument
and the rule takes by {lit}`??`, as no element of a list is {lit}`null` or {lit}`undefined` save the
one value of the type of one value, which is its own default. The option of it is {lit}`Array.get`.
-/

public section

namespace Translator.Effect

open Template

/-- Gives the rule by which Effect implements a primitive. -/
def rule (primitive : Core.Primitive) : Target.Rule :=
  match primitive with
  | .rationalLiteral => .implemented (call "Rational" "fromBigInt" [.argument 0])
      (.assumption "`Rational.fromBigInt(n)` is the rational number `n`")
  | .rationalNegate => .implemented (call "Rational" "negate" [.argument 0])
      (.assumption "`Rational.negate(x)` is `-x`")
  | .rationalAdd => .implemented (call "Rational" "sum" [.argument 0, .argument 1])
      (.assumption "`Rational.sum(x, y)` is `x + y`")
  | .rationalSubtract => .implemented (call "Rational" "subtract" [.argument 0, .argument 1])
      (.assumption "`Rational.subtract(x, y)` is `x - y`")
  | .rationalMultiply => .implemented (call "Rational" "multiply" [.argument 0, .argument 1])
      (.assumption "`Rational.multiply(x, y)` is `x * y`")
  | .optionSome => .implemented (call "Option" "some" [.argument 0]) .structural
  | .optionNone => .implemented (call "Option" "none" []) .structural
  | .optionMap => .implemented (call "Option" "map" [.argument 1, .argument 0])
      (.assumption "`Option.map(o, f)` holds `f` of the value of `o`, and none where `o` holds \
        none")
  | .optionGetD => .implemented
      (call "Option" "getOrElse" [.argument 0, .thunk (.argument 1)])
      (.assumption "`Option.getOrElse(o, () => x)` is the value of `o`, and `x` \
        where `o` holds none")
  | .rationalDivide => .implemented (call "Rational" "divide" [.argument 0, .argument 1])
      (.assumption "`Rational.divide(x, y)` holds `x / y`, and none where `y` is 0")
  | .rationalQuotient => .implemented
      (call "Option" "getOrElse" [call "Rational" "divide" [.argument 0, .argument 1],
        .thunk (call "Rational" "fromBigInt" [.literal (.bigInt 0)])])
      (.assumption "`Option.getOrElse(Rational.divide(x, y), () => \
        Rational.fromBigInt(0n))` is `x / y`, and 0 where `y` is 0")
  | .rationalMinimum => .implemented (call "Rational" "min" [.argument 0, .argument 1])
      (.assumption "`Rational.min(x, y)` is the lesser of `x` and `y`")
  | .rationalMaximum => .implemented (call "Rational" "max" [.argument 0, .argument 1])
      (.assumption "`Rational.max(x, y)` is the greater of `x` and `y`")
  | .optionMap₂ => .implemented
      (call "Option" "zipWith" [.argument 1, .argument 2, .argument 0])
      (.assumption "`Option.zipWith(a, b, f)` holds `f` of the values of `a` and `b`, and none \
        where either holds none")
  | .booleanTrue => .implemented (.literal (.boolean true)) .structural
  | .booleanFalse => .implemented (.literal (.boolean false)) .structural
  | .stringCharacters => .implemented (global "Array" "from" [.argument 0])
      (.assumption "`Array.from(s)` gives the characters of a well-formed string `s`, \
        one for every code point")
  | .stringOfCharacters => .implemented (.method (.argument 0) "join" [.literal (.string "")])
      (.assumption "`cs.join('')` is the string of the characters `cs`")
  | .arrayLength => .implemented (.member (.argument 0) "length")
      (.assumption "`xs.length` is the number of the elements of `xs`")
  | .booleanAnd => .implemented (.binary .and (.argument 0) (.argument 1))
      (.assumption "`a && b` holds where both hold")
  | .booleanNot => .implemented (.not (.argument 0)) (.assumption "`!a` holds where `a` does not")
  | .booleanImplies => .implemented (.binary .or (.not (.argument 0)) (.argument 1))
      (.assumption "`!a || b` holds where `a` implies `b`")
  | .booleanExclusiveOr => .implemented (.binary .strictNotEquals (.argument 0) (.argument 1))
      (.assumption "`a !== b` holds where exactly one of the booleans `a` and `b` holds")
  | .booleanEquivalent => .implemented (.binary .strictEquals (.argument 0) (.argument 1))
      (.assumption "`a === b` holds where the booleans `a` and `b` both hold or neither does")
  | .booleanDifference => .implemented (.binary .and (.argument 0) (.not (.argument 1)))
      (.assumption "`a && !b` holds where `a` holds and `b` does not")
  | .booleanOr => .implemented (.binary .or (.argument 0) (.argument 1))
      (.assumption "`a || b` holds where either holds")
  | .booleanCond => .implemented (.conditional (.argument 0) (.argument 1) (.argument 2))
      (.assumption "`c ? a : b` is `a` where `c` holds and `b` where it does not")
  | .rationalLessThan => .implemented (call "Rational" "isLessThan" [.argument 0, .argument 1])
      (.assumption "`Rational.isLessThan(x, y)` holds where `x` is less than `y`")
  | .rationalLessEqual => .implemented
      (call "Rational" "isLessThanOrEqualTo" [.argument 0, .argument 1])
      (.assumption "`Rational.isLessThanOrEqualTo(x, y)` holds where `x` is at most `y`")
  | .rationalEquals => .implemented (call "Rational" "equals" [.argument 0, .argument 1])
      (.assumption "`Rational.equals(x, y)` holds where `x` and `y` are equal")
  | .arrayEvery => .implemented (.method (.argument 0) "every" [.argument 1])
      (.assumption "`xs.every(p)` holds where `p` holds of every element of `xs`")
  | .arrayContains => .implemented (.method (.argument 0) "includes" [.argument 1])
      (.assumption "`xs.includes(x)` holds where `x` is an element of `xs`")
  | .arrayHead => .implemented (call "Array" "head" [.argument 0])
      (.assumption "`Array.head(xs)` holds the first element of `xs`, and none where `xs` is \
        empty")
  | .arrayLast => .implemented (call "Array" "last" [.argument 0])
      (.assumption "`Array.last(xs)` holds the last element of `xs`, and none where `xs` is empty")
  | .optionAny => .implemented (call "Option" "exists" [.argument 1, .argument 0])
      (.assumption "`Option.exists(o, p)` holds where `o` holds a value of which `p` holds")
  | .arrayTakeWhile => .implemented (.call (.closed takeWhileOf) [.argument 1, .argument 0])
      (.assumption "`(<A>(values: ReadonlyArray<A>, predicate: (value: A) => boolean) => \
        values.every(predicate) ? values : values.slice(0, values.findIndex((value) => \
        !predicate(value))))(xs, p)` gives the elements of `xs` before the first of which `p` does \
        not hold")
  | .arrayMap => .implemented (.method (.argument 1) "map" [.argument 0])
      (.assumption "`xs.map(f)` gives `f` of every element of `xs`, in order")
  | .characterToUpper => .implemented
      (.conditional (.binary .and (.binary .lessEqual (.literal (.string "a")) (.argument 0))
          (.binary .lessEqual (.argument 0) (.literal (.string "z"))))
        (.method (.argument 0) "toUpperCase" []) (.argument 0))
      (.assumption "`'a' <= c && c <= 'z' ? c.toUpperCase() : c` is the capital of a letter `c` \
        from `a` to `z`, and `c` otherwise")
  | .characterEquals => .implemented (.binary .strictEquals (.argument 0) (.argument 1))
      (.assumption "`a === b` holds where the characters `a` and `b` are one")
  | .characterNotEquals => .implemented (.binary .strictNotEquals (.argument 0) (.argument 1))
      (.assumption "`a !== b` holds where the characters `a` and `b` differ")
  | .arrayFoldl => .implemented (.method (.argument 2) "reduce" [.argument 0, .argument 1])
      (.assumption "`xs.reduce(f, a)` gives `a` where `xs` is empty, and otherwise `f` of what \
        the elements before the last give and the last element")
  | .stringPush => .implemented (operation .add)
      (.assumption "`s + c` is the string `s` followed by the character `c`")
  | .arraySize => .implemented (.member (.argument 0) "length")
      (.assumption "`a.length` is the number of the elements of the array `a`")
  | .arrayGet =>
    .implemented (.binary .coalesce (.element (.argument 0) (.argument 1)) (.argument 2))
      (.assumption "`xs[i] ?? d` is the element of the array `xs` at `i`, where no element is \
        `null` or `undefined`, and the default `d` of its elements where `i` lies beyond its end")
  | .arrayGetOption => .implemented (call "Array" "get" [.argument 0, .argument 1])
      (.assumption "`Array.get(xs, i)` holds the element of `xs` at `i`, and none where `i` lies \
        beyond its end")
  | _ => numberRule (streamRule (.unavailable "Effect has no rule of the primitive") primitive)
    primitive
where
  /-- The closed helper that takes the prefix of an array of whose elements a predicate holds,
  evaluating the array and the predicate once and stopping at the first element that fails the
  predicate. -/
  takeWhileOf : TypeScript.Expression :=
    let item := TypeScript.TypeExpression.reference (.identifier "A") []
    .arrow [.mk .inferred "A" none none]
      [.mk (.identifier "values") (some (.reference (.identifier "ReadonlyArray") [item])),
       .mk (.identifier "predicate")
         (some (.function [] [.mk (.identifier "value") (some item)] (.keyword .boolean)))]
      .inline none
      (.expression (.conditional
        (.call (.member (.identifier "values") "every") [.identifier "predicate"])
        (.identifier "values")
        (.call (.member (.identifier "values") "slice")
          [.literal (.number 0),
           .call (.member (.identifier "values") "findIndex")
             [.arrow [] [.mk (.identifier "value") none] .inline none
               (.expression (.not (.call (.identifier "predicate") [.identifier "value"])))]])))

/-- Gives the primitives whose assumptions the certificate proves directly from the JavaScript
model. -/
@[expose] def dataPrimitives : List Core.Primitive :=
  [.booleanTrue, .booleanFalse, .booleanAnd, .booleanNot, .naturalLessEqual, .characterEquals,
    .characterNotEquals, .booleanOr, .booleanCond, .booleanImplies, .booleanExclusiveOr,
    .booleanEquivalent, .booleanDifference, .arrayLength, .naturalEquals, .naturalNotEquals,
    .naturalLessThan, .naturalSub, .naturalMin, .naturalMax, .arrayEvery, .arrayContains,
    .arrayMap, .stringOfCharacters, .characterToUpper, .stringCharacters, .arrayTakeWhile,
    .arrayFoldl, .naturalMod]

/-- The decidable comparisons on the signed integers, machine words and binary64 numbers. -/
@[expose] def numericComparisons : List Core.Primitive :=
  [.integerEquals, .integerNotEquals, .integerLessThan, .integerLessEqual,
    .uint8Equals, .uint8NotEquals, .uint8LessThan, .uint8LessEqual,
    .uint32Equals, .uint32NotEquals, .uint32LessThan, .uint32LessEqual,
    .floatEquals, .floatNotEquals, .floatLessThan, .floatLessEqual]

/-- The real arithmetical operations, exact conversions and buffer lengths with a certificate. -/
@[expose] def numericOperations : List Core.Primitive :=
  [.floatAdd, .floatSub, .floatMul, .floatDiv,
    .floatNegate, .floatFloor, .floatCeil, .floatAbsolute,
    .uint8ToNatural, .uint32ToNatural, .uint8ToUInt32, .integerOfNatural,
    .byteArraySize, .floatArraySize]

/-- The word operations discharged through the ECMAScript low-word projections. -/
@[expose] def wordOperations : List Core.Primitive :=
  [.uint8And, .uint8Or, .uint8Xor, .uint32And,
    .uint32Or, .uint32Xor, .uint8OfNatural, .uint32ToUInt8,
    .uint32OfNatural, .uint8Add, .uint8Mul, .uint32Add,
    .uint32ShiftRight]

/-- The constructors that copy represented elements into typed arrays. -/
@[expose] def bufferOperations : List Core.Primitive :=
  [.byteArrayEmpty, .byteArrayOfArray, .floatArrayEmpty, .floatArrayOfArray]

/-- The signed and remainder operations that preserve exact integer representation. -/
@[expose] def exactIntegerOperations : List Core.Primitive :=
  [.integerNegate, .integerAbsolute, .integerToNatural, .integerMin, .integerMax,
    .uint8Mod, .uint32Mod]

/-- Indexed reads, lengths and word shifts realized by the JavaScript model. -/
@[expose] def indexedOperations : List Core.Primitive :=
  [.arraySize, .byteArrayGet, .floatArrayGet, .uint32Complement, .uint32ShiftLeft,
    .uint8Complement, .uint8ShiftRight]

/-- The inventory checked by the certificate theorem and printed in the register. -/
@[expose] def provedPrimitives : List Core.Primitive :=
  dataPrimitives ++ numericComparisons ++
    numericOperations ++ wordOperations ++ bufferOperations ++
    exactIntegerOperations ++ indexedOperations

end Translator.Effect

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Binding.Rule

/-!
# Number

The module defines the rules by which Effect implements the primitives of the natural numbers, the
integers, the integers of 8 and of 32 bits without sign, the floats, and the arrays of bytes and of
floats, by the operators and the global functions of JavaScript.

## Implementation Notes

The equality, the order, and the arithmetic of the natural numbers are the operators of numbers of
TypeScript. The difference takes 0 where the subtrahend is the greater, {lit}`b <= a ? a - b : 0`,
and the lesser and the greater of two natural numbers call {lit}`Math.min` and
{lit}`Math.max`, so each operand evaluates once. A number of JavaScript is exact below
$`2^{53}`, and the difference, the lesser, and the greater of two numbers below $`2^{53}` lie below
it as well, while their sum and their product may lie beyond it, so the rules of the sum and the
product assume them exact only where they lie below $`2^{53}`.

The quotient of two natural numbers rounds down by {lit}`Math.floor`, which is exact below
$`2^{53}`, and the quotient and the remainder by 0 are 0 and the dividend, as Lean states them. An
integer is a number of JavaScript as well, exact where its magnitude lies below $`2^{53}`, so the
lowering refuses a literal beyond, and the rules of the sum, the difference, and the product assume
them exact only there. Its quotient and remainder are those of Euclid, as Lean states them: the
quotient rounds down where the divisor is positive and up where it is negative, and the remainder is
never negative. JavaScript holds a negative 0, {lit}`-0`, which no integer of Lean is and which the
equality of Vitest tells apart from 0, so a rule whose operation may give {lit}`-0` adds 0 to it,
and the negation subtracts from 0. The lesser and the greater of two integers call
{lit}`Math.min` and {lit}`Math.max`, as those of the natural numbers do, as
neither operand is {lit}`-0`.

An integer of 8 or of 32 bits without sign is a number of JavaScript below its bound, and its
arithmetic takes the remainder by the bound, by the conjunction with 255 for 8 bits and by the
shift by 0 without sign for 32 bits, as the operators of the bits of JavaScript read their operands
as integers of 32 bits. The product of two integers of 32 bits is {lit}`Math.imul`, as their product
as numbers may lie beyond $`2^{53}`. A shift of Lean takes the remainder of its distance by the
width, which JavaScript takes for 32 bits alone, so a shift of 8 bits takes the conjunction of its
distance with 7.

A float is a number of JavaScript, as both are the binary64 of IEEE 754, so its arithmetic and its
order are the operators of numbers, and its minimum and maximum are {lit}`Math.min` and
{lit}`Math.max`, which give NaN where either operand is NaN and take {lit}`-0` below 0, as those of
Lean do. Its rounding is that of {lit}`Math`, save the rounding to the nearest integer, which takes
a half away from 0 in Lean and up in JavaScript, so the rule rounds the absolute value and restores
the sign. A float converted to an integer without sign is truncated and bounded to the integers of
the width, and NaN gives 0, as Lean converts it.

An array of bytes is a {lit}`Uint8Array` and an array of floats a {lit}`Float64Array`, and a push
and a set give a copy, as Lean leaves the array that it pushes onto or sets in unchanged where it is
still read: a push the typed array of an array of its elements and the new element, and a set the
copy that {lit}`with` gives, or the array itself at an index beyond its end, where {lit}`with`
throws and Lean leaves the array as it is. An element of either beyond its end is
{lit}`undefined`, where Lean gives 0, the default of its elements, so the rule takes 0 for it by
{lit}`??`.
-/

@[expose] public section

namespace Translator.Effect

namespace Template

/-- A number literal. -/
abbrev number (value : Nat) : TypeScript.Template := .literal (.number value)
/-- An operator applied to the first two arguments. -/
abbrev operation (operator : TypeScript.BinaryOperator) : TypeScript.Template :=
  .binary operator (.argument 0) (.argument 1)
/-- The call of a method of a property of the global object. -/
abbrev global (name method : String) (arguments : List TypeScript.Template) :
    TypeScript.Template :=
  .method (.symbol (.global name)) method arguments
/-- The remainder of a number by $`2^8`. -/
abbrev byte (template : TypeScript.Template) : TypeScript.Template :=
  .binary .bitwiseAnd template (number 255)
/-- The remainder of a number by $`2^{32}`. -/
abbrev unsigned (template : TypeScript.Template) : TypeScript.Template :=
  .binary .unsignedShiftRight template (number 0)
/-- A choice by whether the second argument is 0. -/
abbrev unlessZero (whenZero otherwise : TypeScript.Template) : TypeScript.Template :=
  .conditional (.binary .strictEquals (.argument 1) (number 0)) whenZero otherwise
/-- The first argument bounded to the integers from 0 below a bound. -/
abbrev saturated (bound : Nat) : TypeScript.Template :=
  .conditional (.binary .lessEqual (number 0) (.argument 0))
    (.conditional (.binary .lessThan (.argument 0) (number bound)) (unsigned (.argument 0))
      (number (bound - 1))) (number 0)
/-- The element of a typed array at an index, and 0 beyond its end. -/
abbrev elementOr0 : TypeScript.Template :=
  .binary .coalesce (.element (.argument 0) (.argument 1)) (number 0)
/-- The typed array of a constructor that holds an array followed by an element. -/
abbrev pushed (constructor : String) : TypeScript.Template :=
  global constructor "from"
    [.method (global "Array" "from" [.argument 0]) "concat" [.array [.argument 1]]]
/-- The closed helper that copies a typed array with one element updated, returning the array itself
where the index lies beyond its end, using ES2022 {lit}`slice` and indexed assignment. -/
abbrev setElement (constructor : String) : TypeScript.Expression :=
  let arrayType := TypeScript.TypeExpression.reference (.identifier constructor) []
  .arrow []
    [.mk (.identifier "array") (some arrayType),
      .mk (.identifier "index") (some (.keyword .number)),
      .mk (.identifier "value") (some (.keyword .number))]
    .inline (some arrayType)
    (.block
      [.ifElse (.binary .lessThan (.identifier "index") (.member (.identifier "array") "length"))
        [.constant none false "copy" none (.call (.member (.identifier "array") "slice") []),
          .assignIndex (.identifier "copy") (.identifier "index") (.identifier "value"),
          .«return» (.identifier "copy")]
        [TypeScript.Statement.«return» (.identifier "array")]])

end Template

open Template

/-- The constructor of the typed array that a primitive on byte arrays or float arrays reads. -/
def typedArrayOf : Core.Primitive → String
  | .byteArrayEmpty | .byteArrayOfArray | .byteArrayPush | .byteArraySet => "Uint8Array"
  | _ => "Float64Array"

/-- Gives the rule by which Effect implements a primitive of the numbers, and a rule given
otherwise. -/
def numberRule (otherwise : Target.Rule) (primitive : Core.Primitive) : Target.Rule :=
  match primitive with
  | .naturalLessEqual | .integerLessEqual | .uint8LessEqual | .uint32LessEqual | .floatLessEqual =>
    .implemented (operation .lessEqual) (.assumption "`a <= b` holds where `a` is at most `b`")
  | .naturalEquals | .integerEquals | .uint8Equals | .uint32Equals | .floatEquals =>
    .implemented (operation .strictEquals)
      (.assumption "`a === b` holds where the numbers `a` and `b` are equal")
  | .naturalNotEquals | .integerNotEquals | .uint8NotEquals | .uint32NotEquals | .floatNotEquals =>
    .implemented (operation .strictNotEquals)
      (.assumption "`a !== b` holds where the numbers `a` and `b` differ")
  | .naturalLessThan | .integerLessThan | .uint8LessThan | .uint32LessThan | .floatLessThan =>
    .implemented (operation .lessThan) (.assumption "`a < b` holds where `a` is less than `b`")
  | .naturalAdd => .implemented (operation .add)
      (.assumption "`a + b` is the sum of the natural numbers `a` and `b`, exactly where the sum \
        is below 2^53")
  | .naturalSub => .implemented
      (.conditional (.binary .lessEqual (.argument 1) (.argument 0)) (operation .subtract)
        (number 0))
      (.assumption "`b <= a ? a - b : 0` is the difference of the natural numbers `a` and `b`, \
        and 0 where `b` is the greater")
  | .naturalMul => .implemented (operation .multiply)
      (.assumption "`a * b` is the product of the natural numbers `a` and `b`, exactly where the \
        product is below 2^53")
  | .naturalMin | .integerMin | .floatMin =>
    .implemented (global "Math" "min" [.argument 0, .argument 1])
      (.assumption "`Math.min(a, b)` is the lesser of the numbers `a` and `b`")
  | .naturalMax | .integerMax | .floatMax =>
    .implemented (global "Math" "max" [.argument 0, .argument 1])
      (.assumption "`Math.max(a, b)` is the greater of the numbers `a` and `b`")
  | .naturalDiv => .implemented (unlessZero (number 0) (global "Math" "floor" [operation .divide]))
      (.assumption "`b === 0 ? 0 : Math.floor(a / b)` is the quotient of the natural \
        numbers `a` and `b` rounded down, and 0 where `b` is 0")
  | .naturalMod => .implemented (unlessZero (.argument 0) (operation .remainder))
      (.assumption "`b === 0 ? a : a % b` is the remainder of the natural number `a` by `b`, and \
        `a` where `b` is 0")
  | .integerOfNatural | .uint8ToNatural | .uint32ToNatural | .uint8ToUInt32 =>
    .implemented (.argument 0) .structural
  | .integerNegate => .implemented (.binary .subtract (number 0) (.argument 0))
      (.assumption "`0 - a` is the negation of the integer `a`, and never `-0`")
  | .integerAdd => .implemented (operation .add)
      (.assumption "`a + b` is the sum of the integers `a` and `b`, exactly where its magnitude \
        is below 2^53")
  | .integerSub => .implemented (operation .subtract)
      (.assumption "`a - b` is the difference of the integers `a` and `b`, exactly where its \
        magnitude is below 2^53")
  | .integerMul => .implemented (.binary .add (operation .multiply) (number 0))
      (.assumption "`a * b + 0` is the product of the integers `a` and `b`, and never `-0`, \
        exactly where its magnitude is below 2^53")
  | .integerDiv => .implemented
      (.conditional (.binary .lessThan (number 0) (.argument 1))
        (global "Math" "floor" [operation .divide])
        (.conditional (.binary .lessThan (.argument 1) (number 0))
          (.binary .add (global "Math" "ceil" [operation .divide]) (number 0)) (number 0)))
      (.assumption "`0 < b ? Math.floor(a / b) : b < 0 ? Math.ceil(a / b) \
        + 0 : 0` is the Euclidean quotient of the integers `a` and `b`, and 0 where `b` is 0")
  | .integerMod => .implemented
      (unlessZero (.argument 0) (.conditional (.binary .lessThan (operation .remainder) (number 0))
        (.binary .add (operation .remainder) (global "Math" "abs" [.argument 1]))
        (.binary .add (operation .remainder) (number 0))))
      (.assumption "`b === 0 ? a : a % b < 0 ? a % b + Math.abs(b) : a % b + 0` is the \
        Euclidean remainder of the integer `a` by `b`, and `a` where `b` is 0")
  | .integerToNatural => .implemented
      (.conditional (.binary .lessThan (number 0) (.argument 0)) (.argument 0) (number 0))
      (.assumption "`0 < a ? a : 0` is the integer `a` where it is positive, and 0 otherwise")
  | .integerAbsolute => .implemented (global "Math" "abs" [.argument 0])
      (.assumption "`Math.abs(a)` is the absolute value of the integer `a`")
  | .uint8OfNatural | .uint32ToUInt8 => .implemented (byte (.argument 0))
      (.assumption "`a & 255` is the remainder of the number `a` by 2^8")
  | .uint8Add => .implemented (byte (operation .add))
      (.assumption "`(a + b) & 255` is the sum of `a` and `b` modulo 2^8")
  | .uint8Sub => .implemented (byte (operation .subtract))
      (.assumption "`(a - b) & 255` is the difference of `a` and `b` modulo 2^8")
  | .uint8Mul => .implemented (byte (operation .multiply))
      (.assumption "`(a * b) & 255` is the product of `a` and `b` modulo 2^8")
  | .uint8Div | .uint32Div => .implemented (unsigned (operation .divide))
      (.assumption "`(a / b) >>> 0` is the quotient of `a` and `b` rounded down, and 0 where `b` \
        is 0")
  | .uint8Mod | .uint32Mod => .implemented (unlessZero (.argument 0) (operation .remainder))
      (.assumption "`b === 0 ? a : a % b` is the remainder of `a` by `b`, and `a` where `b` is 0")
  | .uint8And => .implemented (operation .bitwiseAnd)
      (.assumption "`a & b` is the conjunction of `a` and `b`, bit by bit")
  | .uint8Or => .implemented (operation .bitwiseOr)
      (.assumption "`a | b` is the disjunction of `a` and `b`, bit by bit")
  | .uint8Xor => .implemented (operation .bitwiseExclusiveOr)
      (.assumption "`a ^ b` is the exclusive or of `a` and `b`, bit by bit")
  | .uint8Complement => .implemented (.binary .bitwiseExclusiveOr (.argument 0) (number 255))
      (.assumption "`a ^ 255` is the complement of `a`, bit by bit")
  | .uint8ShiftLeft => .implemented
      (byte (.binary .shiftLeft (.argument 0) (.binary .bitwiseAnd (.argument 1) (number 7))))
      (.assumption "`(a << (b & 7)) & 255` is `a` shifted to the left by `b` modulo 8, modulo 2^8")
  | .uint8ShiftRight => .implemented
      (.binary .unsignedShiftRight (.argument 0) (.binary .bitwiseAnd (.argument 1) (number 7)))
      (.assumption "`a >>> (b & 7)` is `a` shifted to the right by `b` modulo 8")
  | .uint32OfNatural => .implemented (unsigned (.argument 0))
      (.assumption "`a >>> 0` is the remainder of the number `a` by 2^32")
  | .uint32Add => .implemented (unsigned (operation .add))
      (.assumption "`(a + b) >>> 0` is the sum of `a` and `b` modulo 2^32")
  | .uint32Sub => .implemented (unsigned (operation .subtract))
      (.assumption "`(a - b) >>> 0` is the difference of `a` and `b` modulo 2^32")
  | .uint32Mul => .implemented (unsigned (global "Math" "imul" [.argument 0, .argument 1]))
      (.assumption "`Math.imul(a, b) >>> 0` is the product of `a` and `b` modulo 2^32")
  | .uint32And => .implemented (unsigned (operation .bitwiseAnd))
      (.assumption "`(a & b) >>> 0` is the conjunction of `a` and `b`, bit by bit")
  | .uint32Or => .implemented (unsigned (operation .bitwiseOr))
      (.assumption "`(a | b) >>> 0` is the disjunction of `a` and `b`, bit by bit")
  | .uint32Xor => .implemented (unsigned (operation .bitwiseExclusiveOr))
      (.assumption "`(a ^ b) >>> 0` is the exclusive or of `a` and `b`, bit by bit")
  | .uint32Complement => .implemented (unsigned (.unary .complement (.argument 0)))
      (.assumption "`~a >>> 0` is the complement of `a`, bit by bit")
  | .uint32ShiftLeft => .implemented (unsigned (operation .shiftLeft))
      (.assumption "`(a << b) >>> 0` is `a` shifted to the left by `b` modulo 32, modulo 2^32")
  | .uint32ShiftRight => .implemented (operation .unsignedShiftRight)
      (.assumption "`a >>> b` is `a` shifted to the right by `b` modulo 32")
  | .floatOfNatural => .implemented (.argument 0)
      (.assumption "the number `a` is the float of the natural number `a`, below 2^53")
  | .floatNegate => .implemented (.unary .negate (.argument 0))
      (.assumption "`-a` is the negation of the float `a`")
  | .floatAdd => .implemented (operation .add) (.assumption "`a + b` is the sum of the floats")
  | .floatSub => .implemented (operation .subtract)
      (.assumption "`a - b` is the difference of the floats")
  | .floatMul => .implemented (operation .multiply)
      (.assumption "`a * b` is the product of the floats")
  | .floatDiv => .implemented (operation .divide)
      (.assumption "`a / b` is the quotient of the floats")
  | .floatFloor => .implemented (global "Math" "floor" [.argument 0])
      (.assumption "`Math.floor(a)` is the float `a` rounded down")
  | .floatCeil => .implemented (global "Math" "ceil" [.argument 0])
      (.assumption "`Math.ceil(a)` is the float `a` rounded up")
  | .floatRound => .implemented
      (.binary .multiply (global "Math" "sign" [.argument 0])
        (global "Math" "round" [global "Math" "abs" [.argument 0]]))
      (.assumption "`Math.sign(a) * Math.round(Math.abs(a))` is \
        the float `a` rounded to the nearest integer, half away from 0")
  | .floatSqrt => .implemented (global "Math" "sqrt" [.argument 0])
      (.assumption "`Math.sqrt(a)` is the square root of the float `a`")
  | .floatAbsolute => .implemented (global "Math" "abs" [.argument 0])
      (.assumption "`Math.abs(a)` is the absolute value of the float `a`")
  | .floatToUInt8 => .implemented (saturated 256)
      (.assumption "`0 <= a ? (a < 256 ? a >>> 0 : 255) : 0` is the float `a` truncated and \
        bounded to the integers from 0 to 255, and 0 where `a` is NaN")
  | .floatToUInt32 => .implemented (saturated 4294967296)
      (.assumption "`0 <= a ? (a < 4294967296 ? a >>> 0 : 4294967295) : 0` is the float `a` \
        truncated and bounded to the integers from 0 to 2^32 - 1, and 0 where `a` is NaN")
  | .byteArrayEmpty | .floatArrayEmpty => .implemented (global (typedArrayOf primitive) "of" [])
      .structural
  | .byteArrayOfArray | .floatArrayOfArray =>
    .implemented (global (typedArrayOf primitive) "from" [.argument 0])
      (.assumption s!"`{typedArrayOf primitive}.from(a)` holds the elements of the array `a`, in \
        order")
  | .byteArrayGet | .floatArrayGet => .implemented elementOr0
      (.assumption "`a[i] ?? 0` is the element of the typed array `a` at `i`, and 0 where `i` lies \
        beyond its end")
  | .byteArrayPush | .floatArrayPush => .implemented (pushed (typedArrayOf primitive))
      (.assumption s!"`{typedArrayOf primitive}.from(Array.from(a).concat([b]))` holds the \
        elements of `a` followed by `b`")
  | .byteArraySize | .floatArraySize => .implemented (.member (.argument 0) "length")
      (.assumption "`a.length` is the number of the elements of the typed array `a`")
  | .byteArraySet | .floatArraySet => .implemented (.call (.closed
      (setElement (typedArrayOf primitive))) [.argument 0, .argument 1, .argument 2])
      (.assumption "a copy of `a` via `slice()` with `copy[i] = c` holds `c` at `i` when \
        `i < a.length`, and `a` where `i` lies beyond its end")
  | .floatFround => .implemented (global "Math" "fround" [.argument 0])
      (.assumption "Math.fround")
  | .floatTrunc => .implemented (global "Math" "trunc" [.argument 0])
      (.assumption "Math.trunc")
  | .floatIsFinite => .implemented (global "Number" "isFinite" [.argument 0])
      (.assumption "Number.isFinite")
  | .wordOfFloat => .implemented (.binary .unsignedShiftRight (.argument 0) (number 0))
      (.assumption "unsigned shift by zero selects the low word of the truncated binary64 operand")
  | .floatIsInt32 => .implemented
      (.binary .strictEquals (.binary .bitwiseOr (.argument 0) (number 0)) (.argument 0))
      (.assumption "signed word conversion preserves exactly the signed 32-bit integers")
  | .floatIsInteger => .implemented (global "Number" "isInteger" [.argument 0])
      (.assumption "Number.isInteger")
  | .floatIsSafeInteger => .implemented (global "Number" "isSafeInteger" [.argument 0])
      (.assumption "Number.isSafeInteger")
  | .uint32Clz => .implemented (global "Math" "clz32" [.argument 0])
      (.assumption "Math.clz32")
  | .floatToFloat32 => .implemented (global "Math" "fround" [.argument 0])
      (.assumption "Math.fround")
  | .float32ToFloat => .implemented (.argument 0)
      (.assumption "Exact widening to binary64")
  | .uint32ToInt32 => .implemented (.binary .bitwiseOr (.argument 0) (number 0))
      (.assumption "Interpret a word with sign")
  | .int32ToUInt32 => .implemented (unsigned (.argument 0))
      (.assumption "Interpret a word without sign")
  | .int32ToInt => .implemented (.argument 0)
      (.assumption "The signed integer value")
  | .int32And => .implemented (operation .bitwiseAnd)
      (.assumption "Signed 32-bit And")
  | .int32Or => .implemented (operation .bitwiseOr)
      (.assumption "Signed 32-bit Or")
  | .int32Xor => .implemented (operation .bitwiseExclusiveOr)
      (.assumption "Signed 32-bit Xor")
  | .int32ShiftLeft => .implemented (operation .shiftLeft)
      (.assumption "Signed 32-bit ShiftLeft")
  | .int32Mul => .implemented (global "Math" "imul" [.argument 0, .argument 1])
      (.assumption "Signed 32-bit Mul")
  | .int32Complement => .implemented (.unary .complement (.argument 0))
      (.assumption "Signed bitwise complement")
  | .byteArrayIndexOf => .implemented (.method (.argument 0) "indexOf" [.argument 1, .argument 2])
      (.assumption "Find a byte from an offset")
  | .byteArraySubview => .implemented (.method (.argument 0) "subarray" [.argument 1, .argument 2])
      (.assumption "View the half-open interval without copying")
  | .int32ArrayGet => .implemented elementOr0
      (.assumption "Read with zero outside the bounds")
  | .int32ArraySize => .implemented (.member (.argument 0) "length")
      (.assumption "Number of elements")
  | .int32ArrayOfArray => .implemented (global "Int32Array" "from" [.argument 0])
      (.assumption "Copy the elements into a new Int32Array")
  | .uint32ArrayGet => .implemented elementOr0
      (.assumption "Read with zero outside the bounds")
  | .uint32ArraySize => .implemented (.member (.argument 0) "length")
      (.assumption "Number of elements")
  | .uint32ArrayOfArray => .implemented (global "Uint32Array" "from" [.argument 0])
      (.assumption "Copy the elements into a new Uint32Array")
  | .float32ArrayGet => .implemented elementOr0
      (.assumption "Read with zero outside the bounds")
  | .float32ArraySize => .implemented (.member (.argument 0) "length")
      (.assumption "Number of elements")
  | .float32ArrayOfArray => .implemented (global "Float32Array" "from" [.argument 0])
      (.assumption "Copy the elements into a new Float32Array")
  | .forRangeFold => .implemented (.kernel .range)
      (.assumption "the loop computes the bounded forRangeFold in index order")
  | .whileState => .implemented (.kernel .boundedWhile)
      (.assumption "the loop computes the bounded whileState in index order")
  | .buildUint8Array => .implemented (.kernel (.build "Uint8Array"))
      (.assumption "the loop computes the bounded buildUint8Array in index order")
  | .buildFloat64Array => .implemented (.kernel (.build "Float64Array"))
      (.assumption "the loop computes the bounded buildFloat64Array in index order")
  | .buildInt32Array => .implemented (.kernel (.build "Int32Array"))
      (.assumption "the loop computes the bounded buildInt32Array in index order")
  | .buildUint32Array => .implemented (.kernel (.build "Uint32Array"))
      (.assumption "the loop computes the bounded buildUint32Array in index order")
  | .buildFloat32Array => .implemented (.kernel (.build "Float32Array"))
      (.assumption "the loop computes the bounded buildFloat32Array in index order")
  | .foldFloat64Rows => .implemented (.kernel .float64Rows)
      (.assumption "each row updates only the current lane of a fresh Float64Array")
  | .foldByteExits => .implemented (.kernel .byteExits)
      (.assumption "indexOf skips precisely the bytes on which the state transition is the identity")
  | .scatterInt32 => .implemented (.kernel .scatterInt32)
      (.assumption "grouped indexed updates modify only a fresh Int32Array")
  | .samplesOfArray => .implemented (.argument 0)
      (.assumption "a binary64 array is a read-only sample view")
  | .sampleGet => .implemented elementOr0
      (.assumption "a missing sample reads as zero")
  | .foldByteSet => .implemented (.kernel .byteSet)
      (.assumption "a cached search finds the earliest active byte or the final position")
  | .byteRecords => .implemented (.kernel .byteRecords)
      (.assumption "at most three owned words are appended per visited byte")
  | .denseRows => .implemented (.kernel .denseRows)
      (.assumption "disjoint row writes preserve binary64 cells and stop at the first fault")
  | .scatterRows => .implemented (.kernel .scatterRows)
      (.assumption "checked scatter updates reuse disjoint scratch and preserve the fault prefix")
  | .writtenCells => .implemented (.kernel .writtenCells)
      (.assumption "the fresh destination contains the completed writes before the first fault")
  | .recordWriter => .implemented (.kernel .recordWriter)
      (.assumption "a disjoint sink receives only complete checked triples in input order")
  | .writtenWords => .implemented (.kernel .writtenWords)
      (.assumption "fresh word storage exposes the prefix written before a capacity fault")
  | .whileResult => .implemented (.kernel .whileResult)
      (.assumption "the observer reads the final state of a bounded while loop")
  | _ => otherwise

end Translator.Effect

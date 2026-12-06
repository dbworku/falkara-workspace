/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Binding.Rule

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

The rule is a function of the primitive by cases, so a primitive without a rule fails to compile.

The constructors of an option are structural, as {lit}`Option.some` and {lit}`Option.none` of
Effect hold the values that those of Lean hold, and so is the right summand of a sum, which
{lit}`Result.succeed` holds, as the right summand of a sum is the success of a result, and so is
the left summand, which {lit}`Result.fail` holds, as the left summand is the failure, while every
other function of {lit}`Option` and every function of {lit}`Rational`, {lit}`Stream`, and
{lit}`Result` is an assumption, which a vector checks against the value that the kernel of Lean
computes.

A stream and a sequence unfold by {lit}`Stream.unfold`, whose step gives an effect, so the step of
the theory composes with {lit}`Effect.succeed` by {lit}`Function.flow`, after
{lit}`Option.getOrUndefined` for a sequence, whose step gives an option where {lit}`Stream.unfold`
takes a value or {lit}`undefined`. The composition names no parameter, so no argument of the
template binds a name of the term.

The accumulating map and the scan of a stream take the stream first, their state lazily by a
capture-free thunk {lit}`() => state`, and a step of both parameters at once. The accumulating map
of Effect gives the next state before the list of the outputs, so the step of the theory composes
with a closed adapter, {lit}`([output, next]) => [next, [output]] as const`. Upon a stream that
ends, both are assumed to give the prefix that the theory states upon every stream that opens with
the elements of the stream, {lit}`Stream'.take_mapAccum_append` and {lit}`Stream'.take_scanl_append`,
and to end after it, which no vector checks.

The first element and the rest of a sequence have no rule, as a stream of Effect gives them only by
an effect, and the equation of a sequence takes the default of the option of its step instead.

The checked quotient of two rational numbers is {lit}`Rational.divide`, which gives an option, and
the quotient of Mathlib, which is 0 where the divisor is 0, is the value of that option or else 0,
by {lit}`Option.getOrElse` with a capture-free thunk {lit}`() => Rational.fromBigInt(0n)`. The
binary map of two options is {lit}`Option.zipWith`, which takes the two options first and a function
of both values at once.

The operations of a monad are those of {lit}`Effect`, {lit}`Effect.succeed`, {lit}`Effect.map`, and
{lit}`Effect.flatMap`, the binary map of two computations is {lit}`Effect.zipWith`, which takes the
two computations first and a function of both values at once, as {lit}`Option.zipWith` does, and
the failure of a computation is {lit}`Effect.fail`, each an assumption that its vectors check where
the computation gives its value and where it fails.

A stream in a monad is a stream of Effect whose elements come one effect after another, so its
unfolds, its accumulating map, and its scan are those of Effect whose steps are effects,
{lit}`Stream.unfold`, {lit}`Stream.mapAccumEffect`, and {lit}`Stream.scanEffect`, and its map is
{lit}`Stream.map`. The step of the accumulating map composes with the effect of the closed adapter
of the accumulating map of a stream,
{lit}`Effect.map(([output, next]) => [next, [output]] as const)`.

A resumption is a channel of Effect that emits the outputs and ends with the result, as a stream
of Effect ends with no value, and Effect unfolds no channel, so a resumption unfolds by the stream
whose pages are effects, {lit}`Stream.paginate`, whose every page is one {lit}`Take` of Effect, the
output or the exit of the result, with the next state where the step goes on, and
{lit}`Channel.flattenTake` ends the channel with the value of the exit. The step composes with a
closed adapter of a sum to a page, before {lit}`Effect.succeed` for a resumption and under
{lit}`Effect.map` for a resumption in a monad. The outputs of a resumption, in a monad or not, are
the stream of the outputs of the channel, {lit}`Stream.fromChannel`, which forgets the value that
the channel ends with.

A boolean is {lit}`true` or {lit}`false`, structurally, a natural number a number, a character a
string of one code point, a string a string, and a list an array, as Effect takes an array for a
list. An operation on plain data is the JavaScript of the language itself, whose model proves its
rule: the length, {lit}`every`, {lit}`includes`, {lit}`map`, {lit}`reduce` at an initial value,
and {lit}`join('')` of an array, the characters of a string by {lit}`globalThis.Array.from`, as the
module {lit}`Array` of Effect that a file imports takes the name {lit}`Array`, the capital of a
character by {lit}`toUpperCase` between {lit}`a` and {lit}`z`, the operators of the order, of the
equality, and of the booleans, and the prefix of a list of whose elements a predicate holds by a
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

The equality, the order, and the arithmetic of the natural numbers are the operators of numbers of
TypeScript. The difference takes 0 where the subtrahend is the greater, {lit}`b <= a ? a - b : 0`,
and the lesser and the greater of two natural numbers call {lit}`globalThis.Math.min` and
{lit}`globalThis.Math.max`, so each operand evaluates once. A number of JavaScript is exact below
$`2^{53}`, and the difference, the lesser, and the greater of two numbers below $`2^{53}` lie below
it as well, while their sum and their product may lie beyond it, so the rules of the sum and the
product assume them exact only where they lie below $`2^{53}`.

A string followed by a character is the concatenation of two strings, {lit}`s + c`, as a character
is a string of one code point, and the rule assumes it, as a string that JavaScript holds is bounded
in length.

The quotient of two natural numbers rounds down by {lit}`Math.floor`, which is exact below
$`2^{53}`, and the quotient and the remainder by 0 are 0 and the dividend, as Lean states them. An
integer is a number of JavaScript as well, exact between $`-2^{53}` and $`2^{53}`, whose quotient
and remainder are those of Euclid, as Lean states them: the quotient rounds down where the divisor
is positive and up where it is negative, and the remainder is never negative. JavaScript holds a
negative 0, {lit}`-0`, which no integer of Lean is and which the equality of Vitest tells apart from
0, so a rule whose operation may give {lit}`-0` adds 0 to it, and the negation subtracts from 0.
The lesser and the greater of two integers call {lit}`globalThis.Math.min` and
{lit}`globalThis.Math.max`, as those of the natural numbers do, as neither operand is {lit}`-0`.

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
still read, by an arrow function that the rule calls at once and that binds no name of the
arguments. An element of either beyond its end is {lit}`undefined`, where Lean gives 0, the default
of its elements, so the rule takes 0 for it by {lit}`??`. An element of a list by its index is
{lit}`Array.getUnsafe` of Effect, which throws beyond the end of the list, where Lean panics, and
the option of it is {lit}`Array.get`.
-/

public section

namespace Translator.Effect

private abbrev effect (module name : String) : TypeScript.Template := .symbol (.effect module name)
private abbrev call (module name : String) (arguments : List TypeScript.Template) :
    TypeScript.Template :=
  .call (effect module name) arguments
private abbrev swapPair : TypeScript.Expression :=
  .arrow [] [.mk (.array [.identifier "output", .identifier "next"]) none] .inline none
    (.expression (.asConst (.array [.identifier "next", .array [.identifier "output"]])))
private abbrev paginate (tail : List TypeScript.Template) : TypeScript.Template :=
  call "Channel" "flattenTake" [call "Channel" "flattenArray" [call "Stream" "toChannel"
    [call "Stream" "paginate" [.argument 1, call "Function" "flow" (.argument 0 :: tail)]]]]

private abbrev number (value : Nat) : TypeScript.Template := .literal (.number value)
private abbrev operation (operator : TypeScript.BinaryOperator) : TypeScript.Template :=
  .binary operator (.argument 0) (.argument 1)
private abbrev global (name method : String) (arguments : List TypeScript.Template) :
    TypeScript.Template :=
  .method (.symbol (.global name)) method arguments
private abbrev byte (template : TypeScript.Template) : TypeScript.Template :=
  .binary .bitwiseAnd template (number 255)
private abbrev unsigned (template : TypeScript.Template) : TypeScript.Template :=
  .binary .unsignedShiftRight template (number 0)
private abbrev unlessZero (whenZero otherwise : TypeScript.Template) : TypeScript.Template :=
  .conditional (.binary .strictEquals (.argument 1) (number 0)) whenZero otherwise
private abbrev saturated (bound : Nat) : TypeScript.Template :=
  .conditional (.binary .lessEqual (number 0) (.argument 0))
    (.conditional (.binary .lessThan (.argument 0) (number bound)) (unsigned (.argument 0))
      (number (bound - 1))) (number 0)
private abbrev elementOr0 : TypeScript.Template :=
  .binary .coalesce (.element (.argument 0) (.argument 1)) (number 0)
private abbrev names (identifiers : List String) : List TypeScript.Parameter :=
  identifiers.map fun name ↦ .mk (.identifier name) none
private abbrev copied (parameters : List String) (copy : TypeScript.Expression)
    (sets : List (List TypeScript.Expression)) : TypeScript.Template :=
  .call (.closed (.arrow [] (names parameters) .inline none (.block
    (.constant none false "copy" none copy :: sets.map (.expression none <|
      .call (.member (.identifier "copy") "set") ·) ++ [.return (.identifier "copy")]))))
    (parameters.zipIdx.map (.argument ·.2))
private abbrev pushed (constructor : String) : TypeScript.Template :=
  let length := TypeScript.Expression.member (.identifier "array") "length"
  copied ["array", "element"] (.construct (.symbol (.global constructor))
    [.binary .add length (.literal (.number 1))])
    [[.identifier "array"], [.array [.identifier "element"], length]]

/-- Gives the rule by which Effect implements a primitive. -/
def rule : Core.Primitive → Target.Rule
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
  | .streamMap => .implemented (call "Stream" "map" [.argument 1, .argument 0])
      (.assumption "`Stream.map(s, f)` gives `f` of every element of `s`, in order")
  | .sequenceMap => .implemented (call "Stream" "map" [.argument 1, .argument 0])
      (.assumption "`Stream.map(s, f)` gives `f` of every element of the sequence `s`, in order")
  | .streamZip => .implemented (call "Stream" "zip" [.argument 0, .argument 1])
      (.assumption "`Stream.zip(s, t)` pairs the elements of `s` and `t`, in order")
  | .streamCons => .implemented (call "Stream" "prepend" [.argument 1, .array [.argument 0]])
      (.assumption "`Stream.prepend(s, [x])` is `x` followed by `s`")
  | .streamTail => .implemented (call "Stream" "drop" [.argument 0, .literal (.number 1)])
      (.assumption "`Stream.drop(s, 1)` is `s` after its first element")
  | .sequenceDestruct =>
    .unavailable "a stream of Effect gives its first element and the rest only by an effect, \
      which the translator does not write yet"
  | .streamConst => .implemented (call "Stream" "forever" [call "Stream" "succeed" [.argument 0]])
      (.assumption "`Stream.forever(Stream.succeed(x))` repeats `x`")
  | .sequenceNil => .implemented (effect "Stream" "empty") .structural
  | .sequenceCons => .implemented (call "Stream" "prepend" [.argument 1, .array [.argument 0]])
      (.assumption "`Stream.prepend(s, [x])` is the sequence `x` followed by `s`")
  | .optionMap => .implemented (call "Option" "map" [.argument 1, .argument 0])
      (.assumption "`Option.map(o, f)` holds `f` of the value of `o`, and none where `o` holds \
        none")
  | .streamUnfold => .implemented
      (call "Stream" "unfold"
        [.argument 1, call "Function" "flow" [.argument 0, effect "Effect" "succeed"]])
      (.assumption "`Stream.unfold(s, Function.flow(f, Effect.succeed))` gives the first \
        components of the pairs that `f` gives from `s` on, each from the second component of the \
        pair before")
  | .sequenceUnfold => .implemented
      (call "Stream" "unfold" [.argument 1, call "Function" "flow"
        [.argument 0, effect "Option" "getOrUndefined", effect "Effect" "succeed"]])
      (.assumption "`Stream.unfold(s, Function.flow(f, Option.getOrUndefined, Effect.succeed))` \
        gives the first components of the pairs that `f` gives from `s` on, each from the second \
        component of the pair before, and ends where `f` gives none")
  | .sumGetRight => .implemented (call "Result" "getSuccess" [.argument 0])
      (.assumption "`Result.getSuccess(r)` holds the success of `r`, and none where `r` is a \
        failure")
  | .sumRight => .implemented (call "Result" "succeed" [.argument 0]) .structural
  | .sumLeft => .implemented (call "Result" "fail" [.argument 0]) .structural
  | .sumMap => .implemented (call "Result" "map" [.argument 1, .argument 0])
      (.assumption "`Result.map(r, f)` holds `f` of the success of `r`, and the failure of `r` \
        where `r` fails")
  | .streamMapAccum => .implemented
      (call "Stream" "mapAccum"
        [.argument 2, .thunk (.argument 1), call "Function" "flow" [.argument 0, .closed swapPair]])
      (.assumption "`Stream.mapAccum(s, () => state, Function.flow(f, ([output, \
        next]) => [next, [output]] as const))` gives the first component of the pair that `f` \
        gives from the state upon every element of `s`, in order, each from the second component \
        of the pair before, from `state` on")
  | .streamScan => .implemented
      (call "Stream" "scan" [.argument 2, .thunk (.argument 1), .argument 0])
      (.assumption "`Stream.scan(s, () => state, f)` gives `state` and then the \
        state that `f` gives from the state before upon every element of `s`, in order")
  | .monadPure => .implemented (call "Effect" "succeed" [.argument 0])
      (.assumption "`Effect.succeed(x)` gives `x` and never fails")
  | .monadMap => .implemented (call "Effect" "map" [.argument 1, .argument 0])
      (.assumption "`Effect.map(e, f)` gives `f` of the value that `e` gives, and fails where `e` \
        fails")
  | .monadBind => .implemented (call "Effect" "flatMap" [.argument 0, .argument 1])
      (.assumption "`Effect.flatMap(e, f)` runs `e` and then `f` of the value that `e` gives, and \
        fails with the first failure")
  | .computationFail => .implemented (call "Effect" "fail" [.argument 0])
      (.assumption "`Effect.fail(x)` fails with `x`")
  | .monadicStreamUnfold => .implemented (call "Stream" "unfold" [.argument 1, .argument 0])
      (.assumption "`Stream.unfold(s, f)` gives the first components of the pairs that the \
        effects of `f` give from `s` on, each from the second component of the pair before, \
        running an effect of `f` for every element in order, and fails where an effect fails")
  | .monadicStreamUnfoldOption => .implemented
      (call "Stream" "unfold" [.argument 1, call "Function" "flow"
        [.argument 0, call "Effect" "map" [effect "Option" "getOrUndefined"]]])
      (.assumption "`Stream.unfold(s, Function.flow(f, Effect.map(Option.getOrUndefined)))` gives \
        the first components of the pairs that the effects of `f` give from `s` on, each from the \
        second component of the pair before, running an effect of `f` for every element in \
        order, ends where an effect gives none, and fails where an effect fails")
  | .monadicStreamMapAccum => .implemented
      (call "Stream" "mapAccumEffect" [.argument 2, .thunk (.argument 1),
        call "Function" "flow" [.argument 0, call "Effect" "map" [.closed swapPair]]])
      (.assumption "`Stream.mapAccumEffect(s, () => state, Function.flow(f, \
        Effect.map(([output, next]) => [next, [output]] as const)))` gives the first component \
        of the pair that the effect of `f` gives from the state upon every element of `s`, in \
        order, each from the second component of the pair before, from `state` on, running an \
        effect of `f` for every element, and fails where an effect or `s` fails")
  | .monadicStreamScan => .implemented
      (call "Stream" "scanEffect" [.argument 2, .thunk (.argument 1), .argument 0])
      (.assumption "`Stream.scanEffect(s, () => state, f)` gives `state` and then \
        the state that the effect of `f` gives from the state before upon every element of `s`, \
        in order, running an effect of `f` for every element after the first, and fails where an \
        effect or `s` fails")
  | .optionGetD => .implemented
      (call "Option" "getOrElse" [.argument 0, .thunk (.argument 1)])
      (.assumption "`Option.getOrElse(o, () => x)` is the value of `o`, and `x` \
        where `o` holds none")
  | .monadicStreamMap => .implemented (call "Stream" "map" [.argument 1, .argument 0])
      (.assumption "`Stream.map(s, f)` gives `f` of every element of the stream of effects `s`, \
        in order, and fails where `s` fails")
  | .resumptionUnfold => .implemented (paginate [.closed pageOf, effect "Effect" "succeed"])
      (.assumption "`Channel.flattenTake(Channel.flattenArray(Stream.toChannel(Stream.paginate(s, \
        Function.flow(f, (step) => [[Result.match(step, { onFailure: Exit.succeed, onSuccess: \
        (pair) => Array.of(pair[0]) })], Option.map(Result.getSuccess(step), (pair) => pair[1])] \
        as const, Effect.succeed)))))` emits the first components of the pairs that `f` gives \
        from `s` on, each from the second component of the pair before, one for every pull, and \
        ends with the failure of the result that `f` gives where it gives one")
  | .monadicResumptionUnfold => .implemented (paginate [call "Effect" "map" [.closed pageOf]])
      (.assumption "`Channel.flattenTake(Channel.flattenArray(Stream.toChannel(Stream.paginate(s, \
        Function.flow(f, Effect.map((step) => [[Result.match(step, { onFailure: Exit.succeed, \
        onSuccess: (pair) => Array.of(pair[0]) })], Option.map(Result.getSuccess(step), (pair) => \
        pair[1])] as const))))))` emits the first components of the pairs that the effects of `f` \
        give from `s` on, each from the second component of the pair before, running an effect \
        of `f` for every pull in order, ends with the failure of the result that an effect gives \
        where it gives one, without a further effect, and fails where an effect fails")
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
  | .monadMap₂ => .implemented
      (call "Effect" "zipWith" [.argument 1, .argument 2, .argument 0])
      (.assumption "`Effect.zipWith(a, b, f)` runs `a` and then `b`, gives `f` of their values, \
        and fails with the first failure")
  | .resumptionOutputs | .monadicResumptionOutputs => .implemented
      (call "Stream" "fromChannel" [.argument 0])
      (.assumption "`Stream.fromChannel(c)` gives the outputs of the channel `c`, in order, and \
        ends where `c` ends, without its result")
  | .booleanTrue => .implemented (.literal (.boolean true)) .structural
  | .booleanFalse => .implemented (.literal (.boolean false)) .structural
  | .stringCharacters => .implemented (.method (.symbol (.global "Array")) "from" [.argument 0])
      (.assumption "`globalThis.Array.from(s)` gives the characters of a well-formed string `s`, \
        one for every code point")
  | .stringOfCharacters => .implemented (.method (.argument 0) "join" [.literal (.string "")])
      (.assumption "`cs.join('')` is the string of the characters `cs`")
  | .arrayLength => .implemented (.member (.argument 0) "length")
      (.assumption "`xs.length` is the number of the elements of `xs`")
  | .naturalLessEqual | .integerLessEqual | .uint8LessEqual | .uint32LessEqual | .floatLessEqual =>
    .implemented (operation .lessEqual) (.assumption "`a <= b` holds where `a` is at most `b`")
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
  | .naturalEquals | .integerEquals | .uint8Equals | .uint32Equals | .floatEquals =>
    .implemented (operation .strictEquals)
      (.assumption "`a === b` holds where the numbers `a` and `b` are equal")
  | .naturalNotEquals | .integerNotEquals | .uint8NotEquals | .uint32NotEquals | .floatNotEquals =>
    .implemented (operation .strictNotEquals)
      (.assumption "`a !== b` holds where the numbers `a` and `b` differ")
  | .naturalLessThan | .integerLessThan | .uint8LessThan | .uint32LessThan | .floatLessThan =>
    .implemented (operation .lessThan) (.assumption "`a < b` holds where `a` is less than `b`")
  | .naturalAdd => .implemented (.binary .add (.argument 0) (.argument 1))
      (.assumption "`a + b` is the sum of the natural numbers `a` and `b`, exactly where the sum \
        is below 2^53")
  | .naturalSub => .implemented
      (.conditional (.binary .lessEqual (.argument 1) (.argument 0))
        (.binary .subtract (.argument 0) (.argument 1)) (.literal (.number 0)))
      (.assumption "`b <= a ? a - b : 0` is the difference of the natural numbers `a` and `b`, \
        and 0 where `b` is the greater")
  | .naturalMul => .implemented (.binary .multiply (.argument 0) (.argument 1))
      (.assumption "`a * b` is the product of the natural numbers `a` and `b`, exactly where the \
        product is below 2^53")
  | .naturalMin => .implemented
      (.method (.symbol (.global "Math")) "min" [.argument 0, .argument 1])
      (.assumption "`globalThis.Math.min(a, b)` is the lesser of the natural numbers `a` and `b`")
  | .naturalMax => .implemented
      (.method (.symbol (.global "Math")) "max" [.argument 0, .argument 1])
      (.assumption "`globalThis.Math.max(a, b)` is the greater of the natural numbers `a` and `b`")
  | .integerMin => .implemented (global "Math" "min" [.argument 0, .argument 1])
      (.assumption "`globalThis.Math.min(a, b)` is the lesser of the integers `a` and `b`")
  | .integerMax => .implemented (global "Math" "max" [.argument 0, .argument 1])
      (.assumption "`globalThis.Math.max(a, b)` is the greater of the integers `a` and `b`")
  | .arrayFoldl => .implemented (.method (.argument 2) "reduce" [.argument 0, .argument 1])
      (.assumption "`xs.reduce(f, a)` gives `a` where `xs` is empty, and otherwise `f` of what \
        the elements before the last give and the last element")
  | .stringPush => .implemented (.binary .add (.argument 0) (.argument 1))
      (.assumption "`s + c` is the string `s` followed by the character `c`")
  | .naturalDiv => .implemented (unlessZero (number 0) (global "Math" "floor" [operation .divide]))
      (.assumption "`b === 0 ? 0 : globalThis.Math.floor(a / b)` is the quotient of the natural \
        numbers `a` and `b` rounded down, and 0 where `b` is 0")
  | .naturalMod => .implemented (unlessZero (.argument 0) (operation .remainder))
      (.assumption "`b === 0 ? a : a % b` is the remainder of the natural number `a` by `b`, and \
        `a` where `b` is 0")
  | .integerOfNatural | .uint8ToNatural | .uint32ToNatural | .uint8ToUInt32 =>
    .implemented (.argument 0) .structural
  | .integerNegate => .implemented (.binary .subtract (number 0) (.argument 0))
      (.assumption "`0 - a` is the negation of the integer `a`, and never `-0`")
  | .integerAdd => .implemented (operation .add)
      (.assumption "`a + b` is the sum of the integers `a` and `b`, exactly where it lies between \
        -2^53 and 2^53")
  | .integerSub => .implemented (operation .subtract)
      (.assumption "`a - b` is the difference of the integers `a` and `b`, exactly where it lies \
        between -2^53 and 2^53")
  | .integerMul => .implemented (.binary .add (operation .multiply) (number 0))
      (.assumption "`a * b + 0` is the product of the integers `a` and `b`, and never `-0`, \
        exactly where it lies between -2^53 and 2^53")
  | .integerDiv => .implemented
      (.conditional (.binary .lessThan (number 0) (.argument 1))
        (global "Math" "floor" [operation .divide])
        (.conditional (.binary .lessThan (.argument 1) (number 0))
          (.binary .add (global "Math" "ceil" [operation .divide]) (number 0)) (number 0)))
      (.assumption "`0 < b ? globalThis.Math.floor(a / b) : b < 0 ? globalThis.Math.ceil(a / b) \
        + 0 : 0` is the Euclidean quotient of the integers `a` and `b`, and 0 where `b` is 0")
  | .integerMod => .implemented
      (unlessZero (.argument 0) (.conditional (.binary .lessThan (operation .remainder) (number 0))
        (.binary .add (operation .remainder) (global "Math" "abs" [.argument 1]))
        (.binary .add (operation .remainder) (number 0))))
      (.assumption "`b === 0 ? a : a % b < 0 ? a % b + globalThis.Math.abs(b) : a % b + 0` is the \
        Euclidean remainder of the integer `a` by `b`, and `a` where `b` is 0")
  | .integerToNatural => .implemented
      (.conditional (.binary .lessThan (number 0) (.argument 0)) (.argument 0) (number 0))
      (.assumption "`0 < a ? a : 0` is the integer `a` where it is positive, and 0 otherwise")
  | .integerAbsolute => .implemented (global "Math" "abs" [.argument 0])
      (.assumption "`globalThis.Math.abs(a)` is the absolute value of the integer `a`")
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
      (.assumption "`globalThis.Math.imul(a, b) >>> 0` is the product of `a` and `b` modulo 2^32")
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
  | .floatMin => .implemented (global "Math" "min" [.argument 0, .argument 1])
      (.assumption "`globalThis.Math.min(a, b)` is the minimum of the floats")
  | .floatMax => .implemented (global "Math" "max" [.argument 0, .argument 1])
      (.assumption "`globalThis.Math.max(a, b)` is the maximum of the floats")
  | .floatFloor => .implemented (global "Math" "floor" [.argument 0])
      (.assumption "`globalThis.Math.floor(a)` is the float `a` rounded down")
  | .floatCeil => .implemented (global "Math" "ceil" [.argument 0])
      (.assumption "`globalThis.Math.ceil(a)` is the float `a` rounded up")
  | .floatRound => .implemented
      (.binary .multiply (global "Math" "sign" [.argument 0])
        (global "Math" "round" [global "Math" "abs" [.argument 0]]))
      (.assumption "`globalThis.Math.sign(a) * globalThis.Math.round(globalThis.Math.abs(a))` is \
        the float `a` rounded to the nearest integer, half away from 0")
  | .floatSqrt => .implemented (global "Math" "sqrt" [.argument 0])
      (.assumption "`globalThis.Math.sqrt(a)` is the square root of the float `a`")
  | .floatAbsolute => .implemented (global "Math" "abs" [.argument 0])
      (.assumption "`globalThis.Math.abs(a)` is the absolute value of the float `a`")
  | .floatToUInt8 => .implemented (saturated 256)
      (.assumption "`0 <= a ? (a < 256 ? a >>> 0 : 255) : 0` is the float `a` truncated and \
        bounded to the integers from 0 to 255, and 0 where `a` is NaN")
  | .floatToUInt32 => .implemented (saturated 4294967296)
      (.assumption "`0 <= a ? (a < 4294967296 ? a >>> 0 : 4294967295) : 0` is the float `a` \
        truncated and bounded to the integers from 0 to 2^32 - 1, and 0 where `a` is NaN")
  | .byteArrayEmpty => .implemented (global "Uint8Array" "of" []) .structural
  | .floatArrayEmpty => .implemented (global "Float64Array" "of" []) .structural
  | .byteArrayOfArray => .implemented (global "Uint8Array" "from" [.argument 0])
      (.assumption "`globalThis.Uint8Array.from(a)` holds the bytes of the array `a`, in order")
  | .floatArrayOfArray => .implemented (global "Float64Array" "from" [.argument 0])
      (.assumption "`globalThis.Float64Array.from(a)` holds the floats of the array `a`, in order")
  | .arraySize | .byteArraySize | .floatArraySize => .implemented (.member (.argument 0) "length")
      (.assumption "`a.length` is the number of the elements of the array `a`")
  | .byteArrayGet | .floatArrayGet => .implemented elementOr0
      (.assumption "`a[i] ?? 0` is the element of the typed array `a` at `i`, and 0 where `i` lies \
        beyond its end")
  | .byteArrayPush => .implemented (pushed "Uint8Array")
      (.assumption "the function of the rule gives a copy of the bytes `a` followed by `b`")
  | .floatArrayPush => .implemented (pushed "Float64Array")
      (.assumption "the function of the rule gives a copy of the floats `a` followed by `b`")
  | .byteArraySet | .floatArraySet => .implemented
      (copied ["array", "index", "element"] (.call (.member (.identifier "array") "slice") [])
        [[.array [.identifier "element"], .identifier "index"]])
      (.assumption "the function of the rule gives a copy of the typed array `a` that holds `c` \
        at `i`, where `i` lies below its length")
  | .arrayGet => .implemented (call "Array" "getUnsafe" [.argument 0, .argument 1])
      (.assumption "`Array.getUnsafe(xs, i)` is the element of `xs` at `i`, where `i` lies below \
        its length")
  | .arrayGetOption => .implemented (call "Array" "get" [.argument 0, .argument 1])
      (.assumption "`Array.get(xs, i)` holds the element of `xs` at `i`, and none where `i` lies \
        beyond its end")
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
  /-- The page of {lit}`Stream.paginate` that a step of a resumption takes: the {lit}`Take` of its
  output, or of the exit of its result, and its next state where it goes on. -/
  pageOf : TypeScript.Expression :=
    .arrow [] [.mk (.identifier "step") none] .inline none
      (.expression (.asConst (.array
        [.array [.call (.symbol (.effect "Result" "match"))
            [.identifier "step",
              .object [.mk none "onFailure" (.symbol (.effect "Exit" "succeed")),
                .mk none "onSuccess" (.arrow [] [.mk (.identifier "pair") none] .inline none
                  (.expression (.call (.symbol (.effect "Array" "of"))
                    [.element (.identifier "pair") (.literal (.number 0))])))]]],
          .call (.symbol (.effect "Option" "map"))
            [.call (.symbol (.effect "Result" "getSuccess")) [.identifier "step"],
              .arrow [] [.mk (.identifier "pair") none] .inline none
                (.expression (.element (.identifier "pair") (.literal (.number 1))))]])))

end Translator.Effect

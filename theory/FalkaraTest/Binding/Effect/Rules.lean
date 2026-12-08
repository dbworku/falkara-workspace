module

meta import Binding.Effect.Rules
meta import Translation.Rule
meta import Translator.Target
meta import TypeScript.Print
import Translation.Vectors

/-!
# Rules

The module defines the checks of the rules of Effect: every primitive takes a rule, the
constructors of an option and the empty sequence are structural, the arithmetic, the streams, and
the operations of a monad assume the statements that vectors check, and the first element of a
sequence has none, with the expression that every implemented rule gives at the arguments {lit}`a`,
{lit}`b`, and {lit}`c`. The audit of the rules of Effect over the vectors that the theory records
refuses none, and finds no adapter open.

## Implementation Notes

The checks compare the rules with their expected values by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of Mathlib
refuses.
-/

open Translator

/--
info: rationalLiteral: Rational.fromBigInt(a) (assumption)
rationalNegate: Rational.negate(a) (assumption)
rationalAdd: Rational.sum(a, b) (assumption)
rationalSubtract: Rational.subtract(a, b) (assumption)
rationalMultiply: Rational.multiply(a, b) (assumption)
optionSome: Option.some(a) (structural)
optionNone: Option.none() (structural)
streamMap: Stream.map(b, a) (assumption)
sequenceMap: Stream.map(b, a) (assumption)
streamZip: Stream.zip(a, b) (assumption)
streamCons: Stream.prepend(b, [a]) (assumption)
streamTail: Stream.drop(a, 1) (assumption)
sequenceDestruct: unavailable
streamConst: Stream.forever(Stream.succeed(a)) (assumption)
sequenceNil: Stream.empty (structural)
sequenceCons: Stream.prepend(b, [a]) (assumption)
optionMap: Option.map(b, a) (assumption)
streamUnfold: Stream.unfold(b, Function.flow(a, Effect.succeed)) (assumption)
sequenceUnfold: Stream.unfold(b, Function.flow(a, Option.getOrUndefined, Effect.succeed)) (assumption)
sumGetRight: Result.getSuccess(a) (assumption)
sumRight: Result.succeed(a) (structural)
streamMapAccum: Stream.mapAccum(c, () => b, Function.flow(a, ([output, next]) => [next, [output]] as const)) (assumption)
streamScan: Stream.scan(c, () => b, a) (assumption)
monadPure: Effect.succeed(a) (assumption)
monadMap: Effect.map(b, a) (assumption)
monadBind: Effect.flatMap(a, b) (assumption)
computationFail: Effect.fail(a) (assumption)
monadicStreamUnfold: Stream.unfold(b, a) (assumption)
monadicStreamUnfoldOption: Stream.unfold(b, Function.flow(a, Effect.map(Option.getOrUndefined))) (assumption)
monadicStreamMapAccum: Stream.mapAccumEffect(c, () => b, Function.flow(a, Effect.map(([output, next]) => [next, [output]] as const))) (assumption)
monadicStreamScan: Stream.scanEffect(c, () => b, a) (assumption)
monadicStreamMap: Stream.map(b, a) (assumption)
optionGetD: Option.getOrElse(a, () => b) (assumption)
sumMap: Result.map(b, a) (assumption)
sumLeft: Result.fail(a) (structural)
resumptionUnfold: Channel.flattenTake(Channel.flattenArray(Stream.toChannel(Stream.paginate(b, Function.flow(a, (step) => [[Result.match(step, { onFailure: Exit.succeed, onSuccess: (pair) => Array.of(pair[0]) })], Option.map(Result.getSuccess(step), (pair) => pair[1])] as const, Effect.succeed))))) (assumption)
monadicResumptionUnfold: Channel.flattenTake(Channel.flattenArray(Stream.toChannel(Stream.paginate(b, Function.flow(a, Effect.map((step) => [[Result.match(step, { onFailure: Exit.succeed, onSuccess: (pair) => Array.of(pair[0]) })], Option.map(Result.getSuccess(step), (pair) => pair[1])] as const)))))) (assumption)
rationalDivide: Rational.divide(a, b) (assumption)
rationalQuotient: Option.getOrElse(Rational.divide(a, b), () => Rational.fromBigInt(0n)) (assumption)
rationalMinimum: Rational.min(a, b) (assumption)
rationalMaximum: Rational.max(a, b) (assumption)
rationalLessThan: Rational.isLessThan(a, b) (assumption)
rationalLessEqual: Rational.isLessThanOrEqualTo(a, b) (assumption)
rationalEquals: Rational.equals(a, b) (assumption)
booleanOr: a || b (assumption)
booleanCond: a ? b : c (assumption)
optionMap₂: Option.zipWith(b, c, a) (assumption)
monadMap₂: Effect.zipWith(b, c, a) (assumption)
resumptionOutputs: Stream.fromChannel(a) (assumption)
monadicResumptionOutputs: Stream.fromChannel(a) (assumption)
booleanTrue: true (structural)
booleanFalse: false (structural)
stringCharacters: globalThis.Array.from(a) (assumption)
stringOfCharacters: a.join('') (assumption)
arrayLength: a.length (assumption)
naturalLessEqual: a <= b (assumption)
booleanAnd: a && b (assumption)
booleanNot: !a (assumption)
booleanImplies: !a || b (assumption)
booleanExclusiveOr: a !== b (assumption)
booleanEquivalent: a === b (assumption)
booleanDifference: a && !b (assumption)
arrayEvery: a.every(b) (assumption)
arrayContains: a.includes(b) (assumption)
arrayHead: Array.head(a) (assumption)
arrayLast: Array.last(a) (assumption)
optionAny: Option.exists(b, a) (assumption)
arrayTakeWhile: (<A>(values: ReadonlyArray<A>, predicate: (value: A) => boolean) => values.every(predicate) ? values : values.slice(0, values.findIndex((value) => !predicate(value))))(b, a) (assumption)
arrayMap: b.map(a) (assumption)
characterToUpper: 'a' <= a && a <= 'z' ? a.toUpperCase() : a (assumption)
characterEquals: a === b (assumption)
characterNotEquals: a !== b (assumption)
naturalEquals: a === b (assumption)
naturalNotEquals: a !== b (assumption)
naturalLessThan: a < b (assumption)
naturalAdd: a + b (assumption)
naturalSub: b <= a ? a - b : 0 (assumption)
naturalMul: a * b (assumption)
naturalMin: globalThis.Math.min(a, b) (assumption)
naturalMax: globalThis.Math.max(a, b) (assumption)
arrayFoldl: c.reduce(a, b) (assumption)
stringPush: a + b (assumption)
naturalDiv: b === 0 ? 0 : globalThis.Math.floor(a / b) (assumption)
naturalMod: b === 0 ? a : a % b (assumption)
integerOfNatural: a (structural)
integerNegate: 0 - a (assumption)
integerAdd: a + b (assumption)
integerSub: a - b (assumption)
integerMul: a * b + 0 (assumption)
integerDiv: 0 < b ? globalThis.Math.floor(a / b) : (b < 0 ? globalThis.Math.ceil(a / b) + 0 : 0) (assumption)
integerMod: b === 0 ? a : (a % b < 0 ? a % b + globalThis.Math.abs(b) : a % b + 0) (assumption)
integerEquals: a === b (assumption)
integerNotEquals: a !== b (assumption)
integerLessThan: a < b (assumption)
integerLessEqual: a <= b (assumption)
integerMin: globalThis.Math.min(a, b) (assumption)
integerMax: globalThis.Math.max(a, b) (assumption)
integerToNatural: 0 < a ? a : 0 (assumption)
integerAbsolute: globalThis.Math.abs(a) (assumption)
uint8OfNatural: a & 255 (assumption)
uint8ToNatural: a (structural)
uint8Add: a + b & 255 (assumption)
uint8Sub: a - b & 255 (assumption)
uint8Mul: a * b & 255 (assumption)
uint8Div: a / b >>> 0 (assumption)
uint8Mod: b === 0 ? a : a % b (assumption)
uint8And: a & b (assumption)
uint8Or: a | b (assumption)
uint8Xor: a ^ b (assumption)
uint8Complement: a ^ 255 (assumption)
uint8ShiftLeft: a << (b & 7) & 255 (assumption)
uint8ShiftRight: a >>> (b & 7) (assumption)
uint8Equals: a === b (assumption)
uint8NotEquals: a !== b (assumption)
uint8LessThan: a < b (assumption)
uint8LessEqual: a <= b (assumption)
uint8ToUInt32: a (structural)
uint32OfNatural: a >>> 0 (assumption)
uint32ToNatural: a (structural)
uint32Add: a + b >>> 0 (assumption)
uint32Sub: a - b >>> 0 (assumption)
uint32Mul: globalThis.Math.imul(a, b) >>> 0 (assumption)
uint32Div: a / b >>> 0 (assumption)
uint32Mod: b === 0 ? a : a % b (assumption)
uint32And: (a & b) >>> 0 (assumption)
uint32Or: (a | b) >>> 0 (assumption)
uint32Xor: (a ^ b) >>> 0 (assumption)
uint32Complement: ~a >>> 0 (assumption)
uint32ShiftLeft: a << b >>> 0 (assumption)
uint32ShiftRight: a >>> b (assumption)
uint32Equals: a === b (assumption)
uint32NotEquals: a !== b (assumption)
uint32LessThan: a < b (assumption)
uint32LessEqual: a <= b (assumption)
uint32ToUInt8: a & 255 (assumption)
floatOfNatural: a (assumption)
floatNegate: -a (assumption)
floatAdd: a + b (assumption)
floatSub: a - b (assumption)
floatMul: a * b (assumption)
floatDiv: a / b (assumption)
floatLessThan: a < b (assumption)
floatLessEqual: a <= b (assumption)
floatEquals: a === b (assumption)
floatNotEquals: a !== b (assumption)
floatMin: globalThis.Math.min(a, b) (assumption)
floatMax: globalThis.Math.max(a, b) (assumption)
floatFloor: globalThis.Math.floor(a) (assumption)
floatCeil: globalThis.Math.ceil(a) (assumption)
floatRound: globalThis.Math.sign(a) * globalThis.Math.round(globalThis.Math.abs(a)) (assumption)
floatSqrt: globalThis.Math.sqrt(a) (assumption)
floatAbsolute: globalThis.Math.abs(a) (assumption)
floatToUInt8: 0 <= a ? (a < 256 ? a >>> 0 : 255) : 0 (assumption)
floatToUInt32: 0 <= a ? (a < 4294967296 ? a >>> 0 : 4294967295) : 0 (assumption)
byteArrayEmpty: globalThis.Uint8Array.of() (structural)
byteArrayOfArray: globalThis.Uint8Array.from(a) (assumption)
byteArraySize: a.length (assumption)
byteArrayGet: a[b] ?? 0 (assumption)
byteArrayPush: globalThis.Uint8Array.from(globalThis.Array.from(a).concat([b])) (assumption)
byteArraySet: ((array: Uint8Array, index: number, value: number): Uint8Array => {
if (index < array.length) {
const copy = array.slice();
copy[index] = value;
return copy;
} else {
return array;
}
})(a, b, c) (assumption)
floatArrayEmpty: globalThis.Float64Array.of() (structural)
floatArrayOfArray: globalThis.Float64Array.from(a) (assumption)
floatArraySize: a.length (assumption)
floatArrayGet: a[b] ?? 0 (assumption)
floatArrayPush: globalThis.Float64Array.from(globalThis.Array.from(a).concat([b])) (assumption)
floatArraySet: ((array: Float64Array, index: number, value: number): Float64Array => {
if (index < array.length) {
const copy = array.slice();
copy[index] = value;
return copy;
} else {
return array;
}
})(a, b, c) (assumption)
arrayGet: a[b] ?? c (assumption)
arrayGetOption: Array.get(a, b) (assumption)
arraySize: a.length (assumption)
floatFround: globalThis.Math.fround(a) (assumption)
floatTrunc: globalThis.Math.trunc(a) (assumption)
floatIsFinite: globalThis.Number.isFinite(a) (assumption)
floatIsInteger: globalThis.Number.isInteger(a) (assumption)
floatIsSafeInteger: globalThis.Number.isSafeInteger(a) (assumption)
uint32Clz: globalThis.Math.clz32(a) (assumption)
floatToFloat32: globalThis.Math.fround(a) (assumption)
float32ToFloat: a (assumption)
uint32ToInt32: a | 0 (assumption)
int32ToUInt32: a >>> 0 (assumption)
int32ToInt: a (assumption)
int32And: a & b (assumption)
int32Or: a | b (assumption)
int32Xor: a ^ b (assumption)
int32ShiftLeft: a << b (assumption)
int32Mul: globalThis.Math.imul(a, b) (assumption)
int32Complement: ~a (assumption)
byteArrayIndexOf: a.indexOf(b, c) (assumption)
byteArraySubview: a.subarray(b, c) (assumption)
int32ArrayGet: a[b] ?? 0 (assumption)
int32ArraySize: a.length (assumption)
int32ArrayOfArray: globalThis.Int32Array.from(a) (assumption)
uint32ArrayGet: a[b] ?? 0 (assumption)
uint32ArraySize: a.length (assumption)
uint32ArrayOfArray: globalThis.Uint32Array.from(a) (assumption)
float32ArrayGet: a[b] ?? 0 (assumption)
float32ArraySize: a.length (assumption)
float32ArrayOfArray: globalThis.Float32Array.from(a) (assumption)
forRangeFold: (() => {
const $k0_start = a;
const $k0_stop = b;
const $k0_stride = c;
let $k0_s = d;
for (let $k0_i = $k0_start; $k0_i < (0 < $k0_stride ? $k0_stop : 0); $k0_i += $k0_stride) {
const $k0_s$next = e($k0_s, $k0_i);
$k0_s = $k0_s$next;
}
return $k0_s;
})() (assumption)
whileState: (() => {
let $k0_fuel = a;
let $k0_s = b;
while (0 < $k0_fuel && c($k0_s)) {
$k0_fuel = $k0_fuel - 1;
const $k0_s$next = d($k0_s);
$k0_s = $k0_s$next;
}
return $k0_s;
})() (assumption)
buildUint8Array: (() => {
const $k0_n = a;
const $k0_out = new globalThis.Uint8Array($k0_n);
for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
$k0_out[$k0_i] = b($k0_i);
}
return $k0_out;
})() (assumption)
buildFloat64Array: (() => {
const $k0_n = a;
const $k0_out = new globalThis.Float64Array($k0_n);
for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
$k0_out[$k0_i] = b($k0_i);
}
return $k0_out;
})() (assumption)
buildInt32Array: (() => {
const $k0_n = a;
const $k0_out = new globalThis.Int32Array($k0_n);
for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
$k0_out[$k0_i] = b($k0_i);
}
return $k0_out;
})() (assumption)
buildUint32Array: (() => {
const $k0_n = a;
const $k0_out = new globalThis.Uint32Array($k0_n);
for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
$k0_out[$k0_i] = b($k0_i);
}
return $k0_out;
})() (assumption)
buildFloat32Array: (() => {
const $k0_n = a;
const $k0_out = new globalThis.Float32Array($k0_n);
for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
$k0_out[$k0_i] = b($k0_i);
}
return $k0_out;
})() (assumption)
whileResult: (() => {
let $k0_fuel = a;
let $k0_s = b;
while (0 < $k0_fuel && c($k0_s)) {
$k0_fuel = $k0_fuel - 1;
const $k0_s$next = d($k0_s);
$k0_s = $k0_s$next;
}
return e($k0_s);
})() (assumption)
scatterInt32: (() => {
const $k0_out = new globalThis.Int32Array(a);
const $k0_groups = b;
const $k0_budget = c;
let $k0_s = d;
for (let $k0_i = 0; $k0_i < $k0_groups; $k0_i += 1) {
{
const $k0_s$next = e($k0_s, $k0_i);
$k0_s = $k0_s$next;
}
let $k0_fuel = $k0_budget;
while (0 < $k0_fuel && f($k0_s)) {
$k0_fuel = $k0_fuel - 1;
const $k0_addr = g($k0_s);
const $k0_old = $k0_out[$k0_addr] ?? 0;
const $k0_change = h($k0_s, $k0_old);
const $k0_word = $k0_change[0];
const $k0_s$next = $k0_change[1];
$k0_s = $k0_s$next;
$k0_out[$k0_addr] = $k0_word;
}
}
return i($k0_s, $k0_out);
})() (assumption)
foldFloat64Rows: (() => {
const $k0_n = a;
const $k0_rows = b;
const $k0_initial = c;
const $k0_out = new globalThis.Float64Array($k0_n);
for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
$k0_out[$k0_i] = $k0_initial;
}
for (let $k0_row = 0; $k0_row < $k0_rows; $k0_row += 1) {
const $k0_arg = d($k0_row);
for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
$k0_out[$k0_i] = e($k0_arg, $k0_out[$k0_i] ?? 0, $k0_i);
}
}
return $k0_out;
})() (assumption)
foldByteExits: (() => {
const $k0_bytes = a;
const $k0_end = $k0_bytes.length;
let $k0_cursor = 0;
let $k0_s = b;
while ($k0_cursor < $k0_end) {
const $k0_found = $k0_bytes.indexOf(c($k0_s), $k0_cursor);
if ($k0_found < 0) {
return e($k0_s);
} else {
{
const $k0_s$next = d($k0_s, $k0_found);
$k0_s = $k0_s$next;
}
$k0_cursor = $k0_found + 1;
}
}
return e($k0_s);
})() (assumption)
-/
#guard_msgs in
#eval IO.print (String.join (Translator.Core.Primitive.all.map fun primitive ↦
  let names := ["a", "b", "c", "d", "e", "f", "g", "h", "i"]
  let arguments := names.map TypeScript.Expression.identifier
  let written := match Effect.rule primitive with
    | .implemented template trust =>
      let expression := (template.instantiate (arguments.take template.arity)).toOption.map
        TypeScript.Expression.print
      let kind := match trust with
        | .erasure => "erasure"
        | .structural => "structural"
        | .assumption _ => "assumption"
      s!"{expression.getD "none"} ({kind})"
    | .unavailable _ => "unavailable"
  s!"{primitive.word}: {written}\n"))

/-- info: 0 -/
#guard_msgs in
#eval show Lean.CoreM Nat from do
  let environment ← Lean.getEnv
  -- The check imports no theory of a package, so it audits no function, which the mode `rules` of
  -- the program `translator` audits over the theories of the packages.
  return (Target.audit Effect.rule
    (fun primitive ↦ !(Falkara.Translation.vectorsOf environment primitive).isEmpty)
    [] fun _ ↦ true).length

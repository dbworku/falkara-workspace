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
-/
#guard_msgs in
#eval IO.print (String.join (Translator.Core.Primitive.all.map fun primitive ↦
  let arguments := [.identifier "a", .identifier "b", .identifier "c"]
  let written := match Effect.rule primitive with
    | .implemented template trust =>
      let expression := (template.instantiate arguments).toOption.map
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

<!-- Written by the translator from the rules of Effect, their vectors, the model, and the harness, so every change by hand is lost when the translator runs. -->

# Assumptions

The register lists everything that Falkara assumes of Effect: the model of an effect, the rule by which Effect writes every primitive of the core that the translator reads the theory into, and the functions of Effect that a test measures with. The translator writes it from the rules of `Binding/Effect/Rules`, the vectors of `Translation/Vectors`, the model of `Binding/Effect/Model`, and the harness of `Binding/Effect/Harness`, beside the tests of the vectors in `Translation.test.ts`, so it lists every rule, the model, and the harness as the binding states them. The lowering of the core into TypeScript belongs to the translator, which its checks test, and lies outside the register.

A vector is a closed declaration of the theory that applies a primitive, whose value the kernel of Lean computes (or the compiled code of Lean where a float rounding is opaque to the kernel), and its test compares that value with the value of the expression that the rule writes. It checks the rule at its own values alone, and a stream and a resumption at their first elements, so the vectors test the assumptions and prove none. A template writes the argument at an index as a hole, such as `$0`.

## Versions

- Lean `4.36.0`, which computes the value of every vector
- Mathlib `v4.36.0`, at the commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- `effect` as the workspace resolves it, which `vp test` runs the tests of the vectors against, and the floor and the latest of the peer range of every package, which the workflow Conformance runs them against every night and before every release

## Model

The binding assumes that an effect of Effect behaves as its model on every expression that the translator writes.

- Declaration: `Falkara.Simulation.EffectFunctor E R`
- Value: `ReaderT R (Except E)`
- Comment: The effect functor, the monad of the computations that read requirements of type `R` and either fail with a failure of type `E` or give a value, which leaves out what an effect of Effect does beyond that: fibers, interruption, concurrency, asynchrony, defects, scopes, schedules, laziness, chunking, and the safety of the stack.

## Assumptions

An assumption states what an expression of Effect gives, and the audit of the rules refuses one that no vector checks.

### `rationalLiteral`

- Read from: `OfNat.ofNat` at `Rat`
- Written as: `Rational.fromBigInt($0)`
- Assumes: `Rational.fromBigInt(n)` is the rational number `n`
- Vectors: `Falkara.Translation.Vectors.rationalLiteral`

### `rationalNegate`

- Read from: `Neg.neg` at `Rat`
- Written as: `Rational.negate($0)`
- Assumes: `Rational.negate(x)` is `-x`
- Vectors: `Falkara.Translation.Vectors.rationalNegate`

### `rationalAdd`

- Read from: `HAdd.hAdd` at `Rat`
- Written as: `Rational.sum($0, $1)`
- Assumes: `Rational.sum(x, y)` is `x + y`
- Vectors: `Falkara.Translation.Vectors.rationalAdd`

### `rationalSubtract`

- Read from: `HSub.hSub` at `Rat`
- Written as: `Rational.subtract($0, $1)`
- Assumes: `Rational.subtract(x, y)` is `x - y`
- Vectors: `Falkara.Translation.Vectors.rationalSubtract`

### `rationalMultiply`

- Read from: `HMul.hMul` at `Rat`
- Written as: `Rational.multiply($0, $1)`
- Assumes: `Rational.multiply(x, y)` is `x * y`
- Vectors: `Falkara.Translation.Vectors.rationalMultiply`

### `streamMap`

- Read from: `Stream'.map`
- Written as: `Stream.map($1, $0)`
- Assumes: `Stream.map(s, f)` gives `f` of every element of `s`, in order
- Vectors: `Falkara.Translation.Vectors.streamMap`

### `sequenceMap`

- Read from: `Stream'.Seq.map`
- Written as: `Stream.map($1, $0)`
- Assumes: `Stream.map(s, f)` gives `f` of every element of the sequence `s`, in order
- Vectors: `Falkara.Translation.Vectors.sequenceMap`

### `streamZip`

- Read from: `Stream'.zip`
- Written as: `Stream.zip($0, $1)`
- Assumes: `Stream.zip(s, t)` pairs the elements of `s` and `t`, in order
- Vectors: `Falkara.Translation.Vectors.streamZip`

### `streamCons`

- Read from: `Stream'.cons`
- Written as: `Stream.prepend($1, [$0])`
- Assumes: `Stream.prepend(s, [x])` is `x` followed by `s`
- Vectors: `Falkara.Translation.Vectors.streamCons`

### `streamTail`

- Read from: `Stream'.tail`
- Written as: `Stream.drop($0, 1)`
- Assumes: `Stream.drop(s, 1)` is `s` after its first element
- Vectors: `Falkara.Translation.Vectors.streamTail`

### `streamConst`

- Read from: `Stream'.const`
- Written as: `Stream.forever(Stream.succeed($0))`
- Assumes: `Stream.forever(Stream.succeed(x))` repeats `x`
- Vectors: `Falkara.Translation.Vectors.streamConst`

### `sequenceCons`

- Read from: `Stream'.Seq.cons`
- Written as: `Stream.prepend($1, [$0])`
- Assumes: `Stream.prepend(s, [x])` is the sequence `x` followed by `s`
- Vectors: `Falkara.Translation.Vectors.sequenceCons`

### `optionMap`

- Read from: `Option.map`
- Written as: `Option.map($1, $0)`
- Assumes: `Option.map(o, f)` holds `f` of the value of `o`, and none where `o` holds none
- Vectors: `Falkara.Translation.Vectors.sequenceUnfold`

### `streamUnfold`

- Read from: `Stream'.corec'`
- Written as: `Stream.unfold($1, Function.flow($0, Effect.succeed))`
- Assumes: `Stream.unfold(s, Function.flow(f, Effect.succeed))` gives the first components of the pairs that `f` gives from `s` on, each from the second component of the pair before
- Vectors: `Falkara.Translation.Vectors.streamUnfold`, `Falkara.Translation.Vectors.streamUnfoldPattern`

### `sequenceUnfold`

- Read from: `Stream'.Seq.corec`
- Written as: `Stream.unfold($1, Function.flow($0, Option.getOrUndefined, Effect.succeed))`
- Assumes: `Stream.unfold(s, Function.flow(f, Option.getOrUndefined, Effect.succeed))` gives the first components of the pairs that `f` gives from `s` on, each from the second component of the pair before, and ends where `f` gives none
- Vectors: `Falkara.Translation.Vectors.sequenceUnfold`

### `sumGetRight`

- Read from: `Sum.getRight?`
- Written as: `Result.getSuccess($0)`
- Assumes: `Result.getSuccess(r)` holds the success of `r`, and none where `r` is a failure
- Vectors: `Falkara.Translation.Vectors.sumGetRight`

### `streamMapAccum`

- Read from: `Stream'.mapAccum`
- Written as: `Stream.mapAccum($2, () => $1, Function.flow($0, ([output, next]) => [next, [output]] as const))`
- Assumes: `Stream.mapAccum(s, () => state, Function.flow(f, ([output, next]) => [next, [output]] as const))` gives the first component of the pair that `f` gives from the state upon every element of `s`, in order, each from the second component of the pair before, from `state` on
- Vectors: `Falkara.Translation.Vectors.streamMapAccum`

### `streamScan`

- Read from: `Stream'.scanl`
- Written as: `Stream.scan($2, () => $1, $0)`
- Assumes: `Stream.scan(s, () => state, f)` gives `state` and then the state that `f` gives from the state before upon every element of `s`, in order
- Vectors: `Falkara.Translation.Vectors.streamScan`

### `monadPure`

- Read from: `Pure.pure` at a type parameter, `Pure.pure` at `ReaderT`
- Written as: `Effect.succeed($0)`
- Assumes: `Effect.succeed(x)` gives `x` and never fails
- Vectors: `Falkara.Translation.Vectors.monadPure`

### `monadMap`

- Read from: `Functor.map` at a type parameter, `Functor.map` at `ReaderT`
- Written as: `Effect.map($1, $0)`
- Assumes: `Effect.map(e, f)` gives `f` of the value that `e` gives, and fails where `e` fails
- Vectors: `Falkara.Translation.Vectors.monadMap`, `Falkara.Translation.Vectors.monadMapFails`

### `monadBind`

- Read from: `Bind.bind` at a type parameter, `Bind.bind` at `ReaderT`
- Written as: `Effect.flatMap($0, $1)`
- Assumes: `Effect.flatMap(e, f)` runs `e` and then `f` of the value that `e` gives, and fails with the first failure
- Vectors: `Falkara.Translation.Vectors.monadBind`, `Falkara.Translation.Vectors.monadBindFirstFails`, `Falkara.Translation.Vectors.monadBindSecondFails`

### `computationFail`

- Read from: `MonadExcept.throw`
- Written as: `Effect.fail($0)`
- Assumes: `Effect.fail(x)` fails with `x`
- Vectors: `Falkara.Translation.Vectors.monadBindSecondFails`

### `monadicStreamUnfold`

- Read from: `Falkara.Simulation.MonadicStream.unfold`
- Written as: `Stream.unfold($1, $0)`
- Assumes: `Stream.unfold(s, f)` gives the first components of the pairs that the effects of `f` give from `s` on, each from the second component of the pair before, running an effect of `f` for every element in order, and fails where an effect fails
- Vectors: `Falkara.Translation.Vectors.monadicStreamUnfold`

### `monadicStreamUnfoldOption`

- Read from: `Falkara.Simulation.MonadicStream.unfoldOption`
- Written as: `Stream.unfold($1, Function.flow($0, Effect.map(Option.getOrUndefined)))`
- Assumes: `Stream.unfold(s, Function.flow(f, Effect.map(Option.getOrUndefined)))` gives the first components of the pairs that the effects of `f` give from `s` on, each from the second component of the pair before, running an effect of `f` for every element in order, ends where an effect gives none, and fails where an effect fails
- Vectors: `Falkara.Translation.Vectors.monadicStreamUnfoldOption`, `Falkara.Translation.Vectors.monadicStreamUnfoldOptionFails`

### `monadicStreamMapAccum`

- Read from: `Falkara.Simulation.MonadicStream.mapAccum`
- Written as: `Stream.mapAccumEffect($2, () => $1, Function.flow($0, Effect.map(([output, next]) => [next, [output]] as const)))`
- Assumes: `Stream.mapAccumEffect(s, () => state, Function.flow(f, Effect.map(([output, next]) => [next, [output]] as const)))` gives the first component of the pair that the effect of `f` gives from the state upon every element of `s`, in order, each from the second component of the pair before, from `state` on, running an effect of `f` for every element, and fails where an effect or `s` fails
- Vectors: `Falkara.Translation.Vectors.monadicStreamMapAccum`

### `monadicStreamScan`

- Read from: `Falkara.Simulation.MonadicStream.scan`
- Written as: `Stream.scanEffect($2, () => $1, $0)`
- Assumes: `Stream.scanEffect(s, () => state, f)` gives `state` and then the state that the effect of `f` gives from the state before upon every element of `s`, in order, running an effect of `f` for every element after the first, and fails where an effect or `s` fails
- Vectors: `Falkara.Translation.Vectors.monadicStreamScan`

### `monadicStreamMap`

- Read from: `Falkara.Simulation.MonadicStream.map`
- Written as: `Stream.map($1, $0)`
- Assumes: `Stream.map(s, f)` gives `f` of every element of the stream of effects `s`, in order, and fails where `s` fails
- Vectors: `Falkara.Translation.Vectors.monadicStreamMap`

### `optionGetD`

- Read from: `Option.getD`
- Written as: `Option.getOrElse($0, () => $1)`
- Assumes: `Option.getOrElse(o, () => x)` is the value of `o`, and `x` where `o` holds none
- Vectors: `Falkara.Translation.Vectors.optionGetD`, `Falkara.Translation.Vectors.optionGetDNone`

### `sumMap`

- Read from: `Functor.map` at `Sum`
- Written as: `Result.map($1, $0)`
- Assumes: `Result.map(r, f)` holds `f` of the success of `r`, and the failure of `r` where `r` fails
- Vectors: `Falkara.Translation.Vectors.sumMap`, `Falkara.Translation.Vectors.sumMapLeft`

### `resumptionUnfold`

- Read from: `Falkara.Simulation.Resumption.corec`
- Written as: `Channel.flattenTake(Channel.flattenArray(Stream.toChannel(Stream.paginate($1, Function.flow($0, (step) => [[Result.match(step, { onFailure: Exit.succeed, onSuccess: (pair) => Array.of(pair[0]) })], Option.map(Result.getSuccess(step), (pair) => pair[1])] as const, Effect.succeed)))))`
- Assumes: `Channel.flattenTake(Channel.flattenArray(Stream.toChannel(Stream.paginate(s, Function.flow(f, (step) => [[Result.match(step, { onFailure: Exit.succeed, onSuccess: (pair) => Array.of(pair[0]) })], Option.map(Result.getSuccess(step), (pair) => pair[1])] as const, Effect.succeed)))))` emits the first components of the pairs that `f` gives from `s` on, each from the second component of the pair before, one for every pull, and ends with the failure of the result that `f` gives where it gives one
- Vectors: `Falkara.Translation.Vectors.resumptionUnfold`

### `monadicResumptionUnfold`

- Read from: `Falkara.Simulation.MonadicResumption.unfold`
- Written as: `Channel.flattenTake(Channel.flattenArray(Stream.toChannel(Stream.paginate($1, Function.flow($0, Effect.map((step) => [[Result.match(step, { onFailure: Exit.succeed, onSuccess: (pair) => Array.of(pair[0]) })], Option.map(Result.getSuccess(step), (pair) => pair[1])] as const))))))`
- Assumes: `Channel.flattenTake(Channel.flattenArray(Stream.toChannel(Stream.paginate(s, Function.flow(f, Effect.map((step) => [[Result.match(step, { onFailure: Exit.succeed, onSuccess: (pair) => Array.of(pair[0]) })], Option.map(Result.getSuccess(step), (pair) => pair[1])] as const))))))` emits the first components of the pairs that the effects of `f` give from `s` on, each from the second component of the pair before, running an effect of `f` for every pull in order, ends with the failure of the result that an effect gives where it gives one, without a further effect, and fails where an effect fails
- Vectors: `Falkara.Translation.Vectors.monadicResumptionUnfold`, `Falkara.Translation.Vectors.monadicResumptionUnfoldFails`

### `rationalDivide`

- Read from: `Rat.div?`
- Written as: `Rational.divide($0, $1)`
- Assumes: `Rational.divide(x, y)` holds `x / y`, and none where `y` is 0
- Vectors: `Falkara.Translation.Vectors.rationalDivide`, `Falkara.Translation.Vectors.rationalDivideZero`

### `rationalQuotient`

- Read from: `HDiv.hDiv` at `Rat`
- Written as: `Option.getOrElse(Rational.divide($0, $1), () => Rational.fromBigInt(0n))`
- Assumes: `Option.getOrElse(Rational.divide(x, y), () => Rational.fromBigInt(0n))` is `x / y`, and 0 where `y` is 0
- Vectors: `Falkara.Translation.Vectors.rationalQuotient`, `Falkara.Translation.Vectors.rationalQuotientZero`, `Falkara.Translation.Vectors.rationalFraction`

### `rationalMinimum`

- Read from: `Min.min` at `Rat`
- Written as: `Rational.min($0, $1)`
- Assumes: `Rational.min(x, y)` is the lesser of `x` and `y`
- Vectors: `Falkara.Translation.Vectors.rationalMinimum`, `Falkara.Translation.Vectors.rationalMinimumFirst`

### `rationalMaximum`

- Read from: `Max.max` at `Rat`
- Written as: `Rational.max($0, $1)`
- Assumes: `Rational.max(x, y)` is the greater of `x` and `y`
- Vectors: `Falkara.Translation.Vectors.rationalMaximum`, `Falkara.Translation.Vectors.rationalMaximumSecond`

### `rationalLessThan`

- Read from: `LT.lt` at `Rat`
- Written as: `Rational.isLessThan($0, $1)`
- Assumes: `Rational.isLessThan(x, y)` holds where `x` is less than `y`
- Vectors: `Falkara.Translation.Vectors.rationalLessThan`

### `rationalLessEqual`

- Read from: `LE.le` at `Rat`
- Written as: `Rational.isLessThanOrEqualTo($0, $1)`
- Assumes: `Rational.isLessThanOrEqualTo(x, y)` holds where `x` is at most `y`
- Vectors: `Falkara.Translation.Vectors.rationalLessEqual`

### `rationalEquals`

- Read from: `Eq` at `Rat`
- Written as: `Rational.equals($0, $1)`
- Assumes: `Rational.equals(x, y)` holds where `x` and `y` are equal
- Vectors: `Falkara.Translation.Vectors.rationalEquals`

### `optionMap₂`

- Read from: `Option.map₂`
- Written as: `Option.zipWith($1, $2, $0)`
- Assumes: `Option.zipWith(a, b, f)` holds `f` of the values of `a` and `b`, and none where either holds none
- Vectors: `Falkara.Translation.Vectors.optionMap₂`, `Falkara.Translation.Vectors.optionMap₂First`, `Falkara.Translation.Vectors.optionMap₂Second`

### `monadMap₂`

- Read from: `Applicative.map₂` at a type parameter, `Applicative.map₂` at `ReaderT`
- Written as: `Effect.zipWith($1, $2, $0)`
- Assumes: `Effect.zipWith(a, b, f)` runs `a` and then `b`, gives `f` of their values, and fails with the first failure
- Vectors: `Falkara.Translation.Vectors.monadMap₂`, `Falkara.Translation.Vectors.monadMap₂FirstFails`, `Falkara.Translation.Vectors.monadMap₂SecondFails`

### `resumptionOutputs`

- Read from: `Falkara.Simulation.Resumption.outputs`
- Written as: `Stream.fromChannel($0)`
- Assumes: `Stream.fromChannel(c)` gives the outputs of the channel `c`, in order, and ends where `c` ends, without its result
- Vectors: `Falkara.Translation.Vectors.resumptionOutputs`

### `monadicResumptionOutputs`

- Read from: `Falkara.Simulation.MonadicResumption.outputs`
- Written as: `Stream.fromChannel($0)`
- Assumes: `Stream.fromChannel(c)` gives the outputs of the channel `c`, in order, and ends where `c` ends, without its result
- Vectors: `Falkara.Translation.Vectors.monadicResumptionOutputs`, `Falkara.Translation.Vectors.monadicResumptionOutputsFails`

### `arrayHead`

- Read from: `List.head?`
- Written as: `Array.head($0)`
- Assumes: `Array.head(xs)` holds the first element of `xs`, and none where `xs` is empty
- Vectors: `Falkara.Translation.Vectors.arrayHead`

### `arrayLast`

- Read from: `List.getLast?`
- Written as: `Array.last($0)`
- Assumes: `Array.last(xs)` holds the last element of `xs`, and none where `xs` is empty
- Vectors: `Falkara.Translation.Vectors.arrayLast`

### `optionAny`

- Read from: `Option.any`
- Written as: `Option.exists($1, $0)`
- Assumes: `Option.exists(o, p)` holds where `o` holds a value of which `p` holds
- Vectors: `Falkara.Translation.Vectors.arrayHead`, `Falkara.Translation.Vectors.arrayLast`

### `naturalAdd`

- Read from: `HAdd.hAdd` at `Nat`
- Written as: `$0 + $1`
- Assumes: `a + b` is the sum of the natural numbers `a` and `b`, exactly where the sum is below 2^53
- Vectors: `Falkara.Translation.Vectors.naturalAdd`

### `naturalMul`

- Read from: `HMul.hMul` at `Nat`
- Written as: `$0 * $1`
- Assumes: `a * b` is the product of the natural numbers `a` and `b`, exactly where the product is below 2^53
- Vectors: `Falkara.Translation.Vectors.naturalMul`

### `stringPush`

- Read from: `String.push`
- Written as: `$0 + $1`
- Assumes: `s + c` is the string `s` followed by the character `c`
- Vectors: `Falkara.Translation.Vectors.stringPush`

### `naturalDiv`

- Read from: `HDiv.hDiv` at `Nat`
- Written as: `$1 === 0 ? 0 : globalThis.Math.floor($0 / $1)`
- Assumes: `b === 0 ? 0 : Math.floor(a / b)` is the quotient of the natural numbers `a` and `b` rounded down, and 0 where `b` is 0
- Vectors: `Falkara.Translation.Vectors.naturalDivMod`

### `integerAdd`

- Read from: `HAdd.hAdd` at `Int`
- Written as: `$0 + $1`
- Assumes: `a + b` is the sum of the integers `a` and `b`, exactly where its magnitude is below 2^53
- Vectors: `Falkara.Translation.Vectors.integerArithmetic`

### `integerSub`

- Read from: `HSub.hSub` at `Int`
- Written as: `$0 - $1`
- Assumes: `a - b` is the difference of the integers `a` and `b`, exactly where its magnitude is below 2^53
- Vectors: `Falkara.Translation.Vectors.integerArithmetic`

### `integerMul`

- Read from: `HMul.hMul` at `Int`
- Written as: `$0 * $1 + 0`
- Assumes: `a * b + 0` is the product of the integers `a` and `b`, and never `-0`, exactly where its magnitude is below 2^53
- Vectors: `Falkara.Translation.Vectors.integerArithmetic`

### `integerDiv`

- Read from: `HDiv.hDiv` at `Int`
- Written as: `0 < $1 ? globalThis.Math.floor($0 / $1) : ($1 < 0 ? globalThis.Math.ceil($0 / $1) + 0 : 0)`
- Assumes: `0 < b ? Math.floor(a / b) : b < 0 ? Math.ceil(a / b) + 0 : 0` is the Euclidean quotient of the integers `a` and `b`, and 0 where `b` is 0
- Vectors: `Falkara.Translation.Vectors.integerArithmetic`

### `integerMod`

- Read from: `HMod.hMod` at `Int`
- Written as: `$1 === 0 ? $0 : ($0 % $1 < 0 ? $0 % $1 + globalThis.Math.abs($1) : $0 % $1 + 0)`
- Assumes: `b === 0 ? a : a % b < 0 ? a % b + Math.abs(b) : a % b + 0` is the Euclidean remainder of the integer `a` by `b`, and `a` where `b` is 0
- Vectors: `Falkara.Translation.Vectors.integerArithmetic`

### `uint8Div`

- Read from: `HDiv.hDiv` at `UInt8`
- Written as: `$0 / $1 >>> 0`
- Assumes: `(a / b) >>> 0` is the quotient of `a` and `b` rounded down, and 0 where `b` is 0
- Vectors: `Falkara.Translation.Vectors.uint8Arithmetic`

### `uint32Div`

- Read from: `HDiv.hDiv` at `UInt32`
- Written as: `$0 / $1 >>> 0`
- Assumes: `(a / b) >>> 0` is the quotient of `a` and `b` rounded down, and 0 where `b` is 0
- Vectors: `Falkara.Translation.Vectors.uint32Arithmetic`

### `floatOfNatural`

- Read from: `Float.ofNat`
- Written as: `$0`
- Assumes: the number `a` is the float of the natural number `a`, below 2^53
- Vectors: `Falkara.Translation.Vectors.floatOfNatural`

### `floatRound`

- Read from: `Float.round`
- Written as: `globalThis.Math.sign($0) * globalThis.Math.round(globalThis.Math.abs($0))`
- Assumes: `Math.sign(a) * Math.round(Math.abs(a))` is the float `a` rounded to the nearest integer, half away from 0
- Vectors: `Falkara.Translation.Vectors.floatRound`

### `floatToUInt8`

- Read from: `Float.toUInt8`
- Written as: `0 <= $0 ? ($0 < 256 ? $0 >>> 0 : 255) : 0`
- Assumes: `0 <= a ? (a < 256 ? a >>> 0 : 255) : 0` is the float `a` truncated and bounded to the integers from 0 to 255, and 0 where `a` is NaN
- Vectors: `Falkara.Translation.Vectors.floatToUInt`

### `floatToUInt32`

- Read from: `Float.toUInt32`
- Written as: `0 <= $0 ? ($0 < 4294967296 ? $0 >>> 0 : 4294967295) : 0`
- Assumes: `0 <= a ? (a < 4294967296 ? a >>> 0 : 4294967295) : 0` is the float `a` truncated and bounded to the integers from 0 to 2^32 - 1, and 0 where `a` is NaN
- Vectors: `Falkara.Translation.Vectors.floatToUInt`

### `byteArrayPush`

- Read from: `ByteArray.push`
- Written as: `globalThis.Uint8Array.from(globalThis.Array.from($0).concat([$1]))`
- Assumes: `Uint8Array.from(Array.from(a).concat([b]))` holds the elements of `a` followed by `b`
- Vectors: `Falkara.Translation.Vectors.byteArray`, `Falkara.Translation.Vectors.byteArrays`

### `byteArraySet`

- Read from: `ByteArray.set!`
- Written as: `((array: Uint8Array, index: number, value: number): Uint8Array => {
  if (index < array.length) {
  const copy = array.slice();
  copy[index] = value;
  return copy;
  } else {
  return array;
  }
  })($0, $1, $2)`
- Assumes: a copy of `a` via `slice()` with `copy[i] = c` holds `c` at `i` when `i < a.length`, and `a` where `i` lies beyond its end
- Vectors: `Falkara.Translation.Vectors.byteArray`, `Falkara.Translation.Vectors.byteArrays`

### `floatArrayPush`

- Read from: `FloatArray.push`
- Written as: `globalThis.Float64Array.from(globalThis.Array.from($0).concat([$1]))`
- Assumes: `Float64Array.from(Array.from(a).concat([b]))` holds the elements of `a` followed by `b`
- Vectors: `Falkara.Translation.Vectors.floatArray`, `Falkara.Translation.Vectors.floatArrays`

### `floatArraySet`

- Read from: `FloatArray.set!`
- Written as: `((array: Float64Array, index: number, value: number): Float64Array => {
  if (index < array.length) {
  const copy = array.slice();
  copy[index] = value;
  return copy;
  } else {
  return array;
  }
  })($0, $1, $2)`
- Assumes: a copy of `a` via `slice()` with `copy[i] = c` holds `c` at `i` when `i < a.length`, and `a` where `i` lies beyond its end
- Vectors: `Falkara.Translation.Vectors.floatArray`, `Falkara.Translation.Vectors.floatArrays`

### `arrayGet`

- Read from: `Array.getD`, `GetElem?.getElem!` at `Array`
- Written as: `$0[$1] ?? $2`
- Assumes: `xs[i] ?? d` is the element of the array `xs` at `i`, where no element is `null` or `undefined`, and the default `d` of its elements where `i` lies beyond its end
- Vectors: `Falkara.Translation.Vectors.arrayGet`

### `arrayGetOption`

- Read from: `GetElem?.getElem?` at `Array`
- Written as: `Array.get($0, $1)`
- Assumes: `Array.get(xs, i)` holds the element of `xs` at `i`, and none where `i` lies beyond its end
- Vectors: `Falkara.Translation.Vectors.arrayGet`

## Kernel-proved rules

The Lean kernel checks these rules against the JavaScript model in `Certificate.assumption_of_proved`.

### `booleanOr`

- Read from: `Bool.or`, `Max.max` at `Bool`
- Written as: `$0 || $1`
- Vectors: `Falkara.Translation.Vectors.booleanOr`, `Falkara.Translation.Vectors.booleanSup`

### `booleanCond`

- Read from: `cond`, `ite`, `dite`
- Written as: `$0 ? $1 : $2`
- Vectors: `Falkara.Translation.Vectors.booleanCond`, `Falkara.Translation.Vectors.choiceByDecided`

### `stringCharacters`

- Read from: `String.toList`
- Written as: `globalThis.Array.from($0)`
- Vectors: `Falkara.Translation.Vectors.stringCharacters`

### `stringOfCharacters`

- Read from: `String.ofList`
- Written as: `$0.join('')`
- Vectors: `Falkara.Translation.Vectors.stringOfCharacters`

### `arrayLength`

- Read from: `List.length`
- Written as: `$0.length`
- Vectors: `Falkara.Translation.Vectors.arrayLength`

### `naturalLessEqual`

- Read from: `LE.le` at `Nat`
- Written as: `$0 <= $1`
- Vectors: `Falkara.Translation.Vectors.naturalLessEqual`, `Falkara.Translation.Vectors.naturalOrder`

### `booleanAnd`

- Read from: `Bool.and`, `Min.min` at `Bool`
- Written as: `$0 && $1`
- Vectors: `Falkara.Translation.Vectors.booleanAnd`, `Falkara.Translation.Vectors.booleanInf`

### `booleanNot`

- Read from: `Bool.not`, `Compl.compl` at `Bool`
- Written as: `!$0`
- Vectors: `Falkara.Translation.Vectors.booleanNot`, `Falkara.Translation.Vectors.booleanCompl`

### `booleanImplies`

- Read from: `HImp.himp` at `Bool`
- Written as: `!$0 || $1`
- Vectors: `Falkara.Translation.Vectors.booleanImplies`

### `booleanExclusiveOr`

- Read from: `symmDiff` at `Bool`
- Written as: `$0 !== $1`
- Vectors: `Falkara.Translation.Vectors.booleanExclusiveOr`

### `booleanEquivalent`

- Read from: `bihimp` at `Bool`
- Written as: `$0 === $1`
- Vectors: `Falkara.Translation.Vectors.booleanEquivalent`

### `booleanDifference`

- Read from: `SDiff.sdiff` at `Bool`
- Written as: `$0 && !$1`
- Vectors: `Falkara.Translation.Vectors.booleanDifference`

### `arrayEvery`

- Read from: `List.all`
- Written as: `$0.every($1)`
- Vectors: `Falkara.Translation.Vectors.arrayEvery`

### `arrayContains`

- Read from: `List.contains` at `String`, `List.contains` at `Char`, `List.contains` at `Nat`
- Written as: `$0.includes($1)`
- Vectors: `Falkara.Translation.Vectors.arrayContainsString`, `Falkara.Translation.Vectors.arrayContainsCharacter`, `Falkara.Translation.Vectors.arrayContainsNatural`

### `arrayTakeWhile`

- Read from: `List.takeWhile`
- Written as: `(<A>(values: ReadonlyArray<A>, predicate: (value: A) => boolean) => values.every(predicate) ? values : values.slice(0, values.findIndex((value) => !predicate(value))))($1, $0)`
- Vectors: `Falkara.Translation.Vectors.arrayTakeWhile`

### `arrayMap`

- Read from: `List.map`
- Written as: `$1.map($0)`
- Vectors: `Falkara.Translation.Vectors.arrayMap`

### `characterToUpper`

- Read from: `Char.toUpper`
- Written as: `'a' <= $0 && $0 <= 'z' ? $0.toUpperCase() : $0`
- Vectors: `Falkara.Translation.Vectors.arrayMap`

### `characterEquals`

- Read from: `BEq.beq` at `Char`
- Written as: `$0 === $1`
- Vectors: `Falkara.Translation.Vectors.characterEquals`

### `characterNotEquals`

- Read from: `bne` at `Char`
- Written as: `$0 !== $1`
- Vectors: `Falkara.Translation.Vectors.characterNotEquals`

### `naturalEquals`

- Read from: `Eq` at `Nat`
- Written as: `$0 === $1`
- Vectors: `Falkara.Translation.Vectors.naturalEquals`

### `naturalNotEquals`

- Read from: `Ne` at `Nat`
- Written as: `$0 !== $1`
- Vectors: `Falkara.Translation.Vectors.naturalNotEquals`

### `naturalLessThan`

- Read from: `LT.lt` at `Nat`
- Written as: `$0 < $1`
- Vectors: `Falkara.Translation.Vectors.naturalLessThan`, `Falkara.Translation.Vectors.naturalOrder`

### `naturalSub`

- Read from: `HSub.hSub` at `Nat`
- Written as: `$1 <= $0 ? $0 - $1 : 0`
- Vectors: `Falkara.Translation.Vectors.naturalSub`

### `naturalMin`

- Read from: `Min.min` at `Nat`
- Written as: `globalThis.Math.min($0, $1)`
- Vectors: `Falkara.Translation.Vectors.naturalMin`

### `naturalMax`

- Read from: `Max.max` at `Nat`
- Written as: `globalThis.Math.max($0, $1)`
- Vectors: `Falkara.Translation.Vectors.naturalMax`

### `arrayFoldl`

- Read from: `List.foldl`
- Written as: `$2.reduce($0, $1)`
- Vectors: `Falkara.Translation.Vectors.arrayFoldl`

### `naturalMod`

- Read from: `HMod.hMod` at `Nat`
- Written as: `$1 === 0 ? $0 : $0 % $1`
- Vectors: `Falkara.Translation.Vectors.naturalDivMod`

### `integerNegate`

- Read from: `Neg.neg` at `Int`
- Written as: `0 - $0`
- Vectors: `Falkara.Translation.Vectors.integerArithmetic`

### `integerEquals`

- Read from: `Eq` at `Int`
- Written as: `$0 === $1`
- Vectors: `Falkara.Translation.Vectors.integerOrder`

### `integerNotEquals`

- Read from: `Ne` at `Int`
- Written as: `$0 !== $1`
- Vectors: `Falkara.Translation.Vectors.integerOrder`

### `integerLessThan`

- Read from: `LT.lt` at `Int`
- Written as: `$0 < $1`
- Vectors: `Falkara.Translation.Vectors.integerOrder`

### `integerLessEqual`

- Read from: `LE.le` at `Int`
- Written as: `$0 <= $1`
- Vectors: `Falkara.Translation.Vectors.integerOrder`

### `integerMin`

- Read from: `Min.min` at `Int`
- Written as: `globalThis.Math.min($0, $1)`
- Vectors: `Falkara.Translation.Vectors.integerArithmetic`

### `integerMax`

- Read from: `Max.max` at `Int`
- Written as: `globalThis.Math.max($0, $1)`
- Vectors: `Falkara.Translation.Vectors.integerArithmetic`

### `integerToNatural`

- Read from: `Int.toNat`
- Written as: `0 < $0 ? $0 : 0`
- Vectors: `Falkara.Translation.Vectors.integerToNatural`

### `integerAbsolute`

- Read from: `Int.natAbs`
- Written as: `globalThis.Math.abs($0)`
- Vectors: `Falkara.Translation.Vectors.integerToNatural`

### `uint8OfNatural`

- Read from: `UInt8.ofNat`
- Written as: `$0 & 255`
- Vectors: `Falkara.Translation.Vectors.uintConversions`

### `uint8Add`

- Read from: `HAdd.hAdd` at `UInt8`
- Written as: `$0 + $1 & 255`
- Vectors: `Falkara.Translation.Vectors.uint8Arithmetic`

### `uint8Sub`

- Read from: `HSub.hSub` at `UInt8`
- Written as: `$0 - $1 & 255`
- Vectors: `Falkara.Translation.Vectors.uint8Arithmetic`

### `uint8Mul`

- Read from: `HMul.hMul` at `UInt8`
- Written as: `$0 * $1 & 255`
- Vectors: `Falkara.Translation.Vectors.uint8Arithmetic`

### `uint8Mod`

- Read from: `HMod.hMod` at `UInt8`
- Written as: `$1 === 0 ? $0 : $0 % $1`
- Vectors: `Falkara.Translation.Vectors.uint8Arithmetic`

### `uint8And`

- Read from: `HAnd.hAnd` at `UInt8`
- Written as: `$0 & $1`
- Vectors: `Falkara.Translation.Vectors.uint8Arithmetic`

### `uint8Or`

- Read from: `HOr.hOr` at `UInt8`
- Written as: `$0 | $1`
- Vectors: `Falkara.Translation.Vectors.uint8Arithmetic`

### `uint8Xor`

- Read from: `HXor.hXor` at `UInt8`
- Written as: `$0 ^ $1`
- Vectors: `Falkara.Translation.Vectors.uint8Arithmetic`

### `uint8Complement`

- Read from: `Complement.complement` at `UInt8`
- Written as: `$0 ^ 255`
- Vectors: `Falkara.Translation.Vectors.uint8Arithmetic`

### `uint8ShiftLeft`

- Read from: `HShiftLeft.hShiftLeft` at `UInt8`
- Written as: `$0 << ($1 & 7) & 255`
- Vectors: `Falkara.Translation.Vectors.uint8Arithmetic`

### `uint8ShiftRight`

- Read from: `HShiftRight.hShiftRight` at `UInt8`
- Written as: `$0 >>> ($1 & 7)`
- Vectors: `Falkara.Translation.Vectors.uint8Arithmetic`

### `uint8Equals`

- Read from: `Eq` at `UInt8`
- Written as: `$0 === $1`
- Vectors: `Falkara.Translation.Vectors.uint8Order`

### `uint8NotEquals`

- Read from: `Ne` at `UInt8`
- Written as: `$0 !== $1`
- Vectors: `Falkara.Translation.Vectors.uint8Order`

### `uint8LessThan`

- Read from: `LT.lt` at `UInt8`
- Written as: `$0 < $1`
- Vectors: `Falkara.Translation.Vectors.uint8Order`

### `uint8LessEqual`

- Read from: `LE.le` at `UInt8`
- Written as: `$0 <= $1`
- Vectors: `Falkara.Translation.Vectors.uint8Order`

### `uint32OfNatural`

- Read from: `UInt32.ofNat`
- Written as: `$0 >>> 0`
- Vectors: `Falkara.Translation.Vectors.uintConversions`

### `uint32Add`

- Read from: `HAdd.hAdd` at `UInt32`
- Written as: `$0 + $1 >>> 0`
- Vectors: `Falkara.Translation.Vectors.uint32Arithmetic`

### `uint32Sub`

- Read from: `HSub.hSub` at `UInt32`
- Written as: `$0 - $1 >>> 0`
- Vectors: `Falkara.Translation.Vectors.uint32Arithmetic`

### `uint32Mul`

- Read from: `HMul.hMul` at `UInt32`
- Written as: `globalThis.Math.imul($0, $1) >>> 0`
- Vectors: `Falkara.Translation.Vectors.uint32Arithmetic`

### `uint32Mod`

- Read from: `HMod.hMod` at `UInt32`
- Written as: `$1 === 0 ? $0 : $0 % $1`
- Vectors: `Falkara.Translation.Vectors.uint32Arithmetic`

### `uint32And`

- Read from: `HAnd.hAnd` at `UInt32`
- Written as: `($0 & $1) >>> 0`
- Vectors: `Falkara.Translation.Vectors.uint32Arithmetic`

### `uint32Or`

- Read from: `HOr.hOr` at `UInt32`
- Written as: `($0 | $1) >>> 0`
- Vectors: `Falkara.Translation.Vectors.uint32Arithmetic`

### `uint32Xor`

- Read from: `HXor.hXor` at `UInt32`
- Written as: `($0 ^ $1) >>> 0`
- Vectors: `Falkara.Translation.Vectors.uint32Arithmetic`

### `uint32Complement`

- Read from: `Complement.complement` at `UInt32`
- Written as: `~$0 >>> 0`
- Vectors: `Falkara.Translation.Vectors.uint32Arithmetic`

### `uint32ShiftLeft`

- Read from: `HShiftLeft.hShiftLeft` at `UInt32`
- Written as: `$0 << $1 >>> 0`
- Vectors: `Falkara.Translation.Vectors.uint32Arithmetic`

### `uint32ShiftRight`

- Read from: `HShiftRight.hShiftRight` at `UInt32`
- Written as: `$0 >>> $1`
- Vectors: `Falkara.Translation.Vectors.uint32Arithmetic`

### `uint32Equals`

- Read from: `Eq` at `UInt32`
- Written as: `$0 === $1`
- Vectors: `Falkara.Translation.Vectors.uint32Order`

### `uint32NotEquals`

- Read from: `Ne` at `UInt32`
- Written as: `$0 !== $1`
- Vectors: `Falkara.Translation.Vectors.uint32Order`

### `uint32LessThan`

- Read from: `LT.lt` at `UInt32`
- Written as: `$0 < $1`
- Vectors: `Falkara.Translation.Vectors.uint32Order`

### `uint32LessEqual`

- Read from: `LE.le` at `UInt32`
- Written as: `$0 <= $1`
- Vectors: `Falkara.Translation.Vectors.uint32Order`

### `uint32ToUInt8`

- Read from: `UInt32.toUInt8`
- Written as: `$0 & 255`
- Vectors: `Falkara.Translation.Vectors.uintConversions`

### `floatNegate`

- Read from: `Neg.neg` at `Float`
- Written as: `-$0`
- Vectors: `Falkara.Translation.Vectors.floatArithmetic`

### `floatAdd`

- Read from: `HAdd.hAdd` at `Float`
- Written as: `$0 + $1`
- Vectors: `Falkara.Translation.Vectors.floatArithmetic`

### `floatSub`

- Read from: `HSub.hSub` at `Float`
- Written as: `$0 - $1`
- Vectors: `Falkara.Translation.Vectors.floatArithmetic`

### `floatMul`

- Read from: `HMul.hMul` at `Float`
- Written as: `$0 * $1`
- Vectors: `Falkara.Translation.Vectors.floatArithmetic`

### `floatDiv`

- Read from: `HDiv.hDiv` at `Float`
- Written as: `$0 / $1`
- Vectors: `Falkara.Translation.Vectors.floatArithmetic`

### `floatLessThan`

- Read from: `LT.lt` at `Float`
- Written as: `$0 < $1`
- Vectors: `Falkara.Translation.Vectors.floatOrder`

### `floatLessEqual`

- Read from: `LE.le` at `Float`
- Written as: `$0 <= $1`
- Vectors: `Falkara.Translation.Vectors.floatOrder`

### `floatEquals`

- Read from: `BEq.beq` at `Float`
- Written as: `$0 === $1`
- Vectors: `Falkara.Translation.Vectors.floatOrder`

### `floatNotEquals`

- Read from: `bne` at `Float`
- Written as: `$0 !== $1`
- Vectors: `Falkara.Translation.Vectors.floatOrder`

### `floatMin`

- Read from: `Min.min` at `Float`
- Written as: `globalThis.Math.min($0, $1)`
- Vectors: `Falkara.Translation.Vectors.floatArithmetic`

### `floatMax`

- Read from: `Max.max` at `Float`
- Written as: `globalThis.Math.max($0, $1)`
- Vectors: `Falkara.Translation.Vectors.floatArithmetic`

### `floatFloor`

- Read from: `Float.floor`
- Written as: `globalThis.Math.floor($0)`
- Vectors: `Falkara.Translation.Vectors.floatFloor`

### `floatCeil`

- Read from: `Float.ceil`
- Written as: `globalThis.Math.ceil($0)`
- Vectors: `Falkara.Translation.Vectors.floatCeil`

### `floatSqrt`

- Read from: `Float.sqrt`
- Written as: `globalThis.Math.sqrt($0)`
- Vectors: `Falkara.Translation.Vectors.floatArithmetic`

### `floatAbsolute`

- Read from: `Float.abs`
- Written as: `globalThis.Math.abs($0)`
- Vectors: `Falkara.Translation.Vectors.floatArithmetic`

### `byteArrayOfArray`

- Read from: `ByteArray.mk`
- Written as: `globalThis.Uint8Array.from($0)`
- Vectors: `Falkara.Translation.Vectors.byteArray`, `Falkara.Translation.Vectors.byteArrays`

### `byteArraySize`

- Read from: `ByteArray.size`
- Written as: `$0.length`
- Vectors: `Falkara.Translation.Vectors.byteArray`

### `byteArrayGet`

- Read from: `ByteArray.get!`, `GetElem?.getElem!` at `ByteArray`
- Written as: `$0[$1] ?? 0`
- Vectors: `Falkara.Translation.Vectors.byteArray`

### `floatArrayOfArray`

- Read from: `FloatArray.mk`
- Written as: `globalThis.Float64Array.from($0)`
- Vectors: `Falkara.Translation.Vectors.floatArray`, `Falkara.Translation.Vectors.floatArrays`

### `floatArraySize`

- Read from: `FloatArray.size`
- Written as: `$0.length`
- Vectors: `Falkara.Translation.Vectors.floatArray`

### `floatArrayGet`

- Read from: `FloatArray.get!`, `GetElem?.getElem!` at `FloatArray`
- Written as: `$0[$1] ?? 0`
- Vectors: `Falkara.Translation.Vectors.floatArray`

### `arraySize`

- Read from: `Array.size`
- Written as: `$0.length`
- Vectors: `Falkara.Translation.Vectors.arrayGet`

### `floatFround`

- Read from: `Falkara.Kernel.fround`
- Written as: `globalThis.Math.fround($0)`
- Assumes: Math.fround
- Vectors: `Falkara.Translation.Vectors.roundedFloats`

### `floatTrunc`

- Read from: `Falkara.Kernel.trunc`
- Written as: `globalThis.Math.trunc($0)`
- Assumes: Math.trunc
- Vectors: `Falkara.Translation.Vectors.integralFloats`

### `floatIsFinite`

- Read from: `Float.isFinite`
- Written as: `globalThis.Number.isFinite($0)`
- Assumes: Number.isFinite
- Vectors: `Falkara.Translation.Vectors.integralFloats`

### `floatIsInteger`

- Read from: `Falkara.Kernel.isInteger`
- Written as: `globalThis.Number.isInteger($0)`
- Assumes: Number.isInteger
- Vectors: `Falkara.Translation.Vectors.integralFloats`

### `floatIsSafeInteger`

- Read from: `Falkara.Kernel.isSafeInteger`
- Written as: `globalThis.Number.isSafeInteger($0)`
- Assumes: Number.isSafeInteger
- Vectors: `Falkara.Translation.Vectors.integralFloats`

### `uint32Clz`

- Read from: `Falkara.Kernel.clz32`
- Written as: `globalThis.Math.clz32($0)`
- Assumes: Math.clz32
- Vectors: `Falkara.Translation.Vectors.signedWords`

### `floatToFloat32`

- Read from: `Float.toFloat32`
- Written as: `globalThis.Math.fround($0)`
- Assumes: Math.fround
- Vectors: `Falkara.Translation.Vectors.builtFloats`

### `float32ToFloat`

- Read from: `Float32.toFloat`
- Written as: `$0`
- Assumes: Exact widening to binary64
- Vectors: `Falkara.Translation.Vectors.builtFloats`

### `uint32ToInt32`

- Read from: `UInt32.toInt32`
- Written as: `$0 | 0`
- Assumes: Interpret a word with sign
- Vectors: `Falkara.Translation.Vectors.signedWords`

### `int32ToUInt32`

- Read from: `Int32.toUInt32`
- Written as: `$0 >>> 0`
- Assumes: Interpret a word without sign
- Vectors: `Falkara.Translation.Vectors.signedWords`

### `int32ToInt`

- Read from: `Int32.toInt`
- Written as: `$0`
- Assumes: The signed integer value
- Vectors: `Falkara.Translation.Vectors.signedWords`

### `int32And`

- Read from: `HAnd.hAnd` at `Int32`
- Written as: `$0 & $1`
- Assumes: Signed 32-bit And
- Vectors: `Falkara.Translation.Vectors.signedWords`

### `int32Or`

- Read from: `HOr.hOr` at `Int32`
- Written as: `$0 | $1`
- Assumes: Signed 32-bit Or
- Vectors: `Falkara.Translation.Vectors.signedWords`

### `int32Xor`

- Read from: `HXor.hXor` at `Int32`
- Written as: `$0 ^ $1`
- Assumes: Signed 32-bit Xor
- Vectors: `Falkara.Translation.Vectors.signedWords`

### `int32ShiftLeft`

- Read from: `HShiftLeft.hShiftLeft` at `Int32`
- Written as: `$0 << $1`
- Assumes: Signed 32-bit ShiftLeft
- Vectors: `Falkara.Translation.Vectors.signedWords`

### `int32Mul`

- Read from: `HMul.hMul` at `Int32`
- Written as: `globalThis.Math.imul($0, $1)`
- Assumes: Signed 32-bit Mul
- Vectors: `Falkara.Translation.Vectors.signedWords`

### `int32Complement`

- Read from: `Complement.complement` at `Int32`
- Written as: `~$0`
- Assumes: Signed bitwise complement
- Vectors: `Falkara.Translation.Vectors.signedWords`

### `byteArrayIndexOf`

- Read from: `Falkara.Kernel.indexOf`
- Written as: `$0.indexOf($1, $2)`
- Assumes: Find a byte from an offset
- Vectors: `Falkara.Translation.Vectors.byteSearches`

### `byteArraySubview`

- Read from: `ByteArray.extract`
- Written as: `$0.subarray($1, $2)`
- Assumes: View the half-open interval without copying
- Vectors: `Falkara.Translation.Vectors.byteSearches`

### `int32ArrayGet`

- Read from: `Falkara.Kernel.Int32Array.get`
- Written as: `$0[$1] ?? 0`
- Assumes: Read with zero outside the bounds
- Vectors: `Falkara.Translation.Vectors.builtWords`

### `int32ArraySize`

- Read from: `Falkara.Kernel.Int32Array.size`
- Written as: `$0.length`
- Assumes: Number of elements
- Vectors: `Falkara.Translation.Vectors.builtWords`

### `int32ArrayOfArray`

- Read from: `Falkara.Kernel.Int32Array.mk`
- Written as: `globalThis.Int32Array.from($0)`
- Assumes: Copy the elements into a new Int32Array
- Vectors: `Falkara.Translation.Vectors.copiedWords`

### `uint32ArrayGet`

- Read from: `Falkara.Kernel.Uint32Array.get`
- Written as: `$0[$1] ?? 0`
- Assumes: Read with zero outside the bounds
- Vectors: `Falkara.Translation.Vectors.builtWords`

### `uint32ArraySize`

- Read from: `Falkara.Kernel.Uint32Array.size`
- Written as: `$0.length`
- Assumes: Number of elements
- Vectors: `Falkara.Translation.Vectors.builtWords`

### `uint32ArrayOfArray`

- Read from: `Falkara.Kernel.Uint32Array.mk`
- Written as: `globalThis.Uint32Array.from($0)`
- Assumes: Copy the elements into a new Uint32Array
- Vectors: `Falkara.Translation.Vectors.copiedWords`

### `float32ArrayGet`

- Read from: `Falkara.Kernel.Float32Array.get`
- Written as: `$0[$1] ?? 0`
- Assumes: Read with zero outside the bounds
- Vectors: `Falkara.Translation.Vectors.builtFloats`

### `float32ArraySize`

- Read from: `Falkara.Kernel.Float32Array.size`
- Written as: `$0.length`
- Assumes: Number of elements
- Vectors: `Falkara.Translation.Vectors.builtFloats`

### `float32ArrayOfArray`

- Read from: `Falkara.Kernel.Float32Array.mk`
- Written as: `globalThis.Float32Array.from($0)`
- Assumes: Copy the elements into a new Float32Array
- Vectors: `Falkara.Translation.Vectors.copiedFloats`

### `forRangeFold`

- Read from: `Falkara.Kernel.forRangeFold`
- Written as: `(() => {
  const $k0_start = $0;
  const $k0_stop = $1;
  const $k0_stride = $2;
  let $k0_s = $3;
  for (let $k0_i = $k0_start; $k0_i < (0 < $k0_stride ? $k0_stop : 0); $k0_i += $k0_stride) {
  const $k0_s$next = $4($k0_s, $k0_i);
  $k0_s = $k0_s$next;
  }
  return $k0_s;
  })()`
- Assumes: the loop computes the bounded forRangeFold in index order
- Vectors: `Falkara.Translation.Vectors.rangeFolds`

### `whileState`

- Read from: `Falkara.Kernel.whileState`
- Written as: `(() => {
  let $k0_fuel = $0;
  let $k0_s = $1;
  while (0 < $k0_fuel && $2($k0_s)) {
  $k0_fuel = $k0_fuel - 1;
  const $k0_s$next = $3($k0_s);
  $k0_s = $k0_s$next;
  }
  return $k0_s;
  })()`
- Assumes: the loop computes the bounded whileState in index order
- Vectors: `Falkara.Translation.Vectors.whileStates`

### `buildUint8Array`

- Read from: `Falkara.Kernel.buildUint8Array`
- Written as: `(() => {
  const $k0_n = $0;
  const $k0_out = new globalThis.Uint8Array($k0_n);
  for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
  $k0_out[$k0_i] = $1($k0_i);
  }
  return $k0_out;
  })()`
- Assumes: the loop computes the bounded buildUint8Array in index order
- Vectors: `Falkara.Translation.Vectors.builtWords`

### `buildFloat64Array`

- Read from: `Falkara.Kernel.buildFloat64Array`
- Written as: `(() => {
  const $k0_n = $0;
  const $k0_out = new globalThis.Float64Array($k0_n);
  for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
  $k0_out[$k0_i] = $1($k0_i);
  }
  return $k0_out;
  })()`
- Assumes: the loop computes the bounded buildFloat64Array in index order
- Vectors: `Falkara.Translation.Vectors.builtFloats`

### `buildInt32Array`

- Read from: `Falkara.Kernel.buildInt32Array`
- Written as: `(() => {
  const $k0_n = $0;
  const $k0_out = new globalThis.Int32Array($k0_n);
  for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
  $k0_out[$k0_i] = $1($k0_i);
  }
  return $k0_out;
  })()`
- Assumes: the loop computes the bounded buildInt32Array in index order
- Vectors: `Falkara.Translation.Vectors.builtWords`

### `buildUint32Array`

- Read from: `Falkara.Kernel.buildUint32Array`
- Written as: `(() => {
  const $k0_n = $0;
  const $k0_out = new globalThis.Uint32Array($k0_n);
  for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
  $k0_out[$k0_i] = $1($k0_i);
  }
  return $k0_out;
  })()`
- Assumes: the loop computes the bounded buildUint32Array in index order
- Vectors: `Falkara.Translation.Vectors.builtWords`

### `buildFloat32Array`

- Read from: `Falkara.Kernel.buildFloat32Array`
- Written as: `(() => {
  const $k0_n = $0;
  const $k0_out = new globalThis.Float32Array($k0_n);
  for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
  $k0_out[$k0_i] = $1($k0_i);
  }
  return $k0_out;
  })()`
- Assumes: the loop computes the bounded buildFloat32Array in index order
- Vectors: `Falkara.Translation.Vectors.builtFloats`

### `whileResult`

- Read from: `Falkara.Kernel.whileResult`
- Written as: `(() => {
  let $k0_fuel = $0;
  let $k0_s = $1;
  while (0 < $k0_fuel && $2($k0_s)) {
  $k0_fuel = $k0_fuel - 1;
  const $k0_s$next = $3($k0_s);
  $k0_s = $k0_s$next;
  }
  return $4($k0_s);
  })()`
- Assumes: the observer reads the final state of a bounded while loop
- Vectors: `Falkara.Translation.Vectors.whileResults`

### `scatterInt32`

- Read from: `Falkara.Kernel.scatterInt32`
- Written as: `(() => {
  const $k0_out = new globalThis.Int32Array($0);
  const $k0_groups = $1;
  const $k0_budget = $2;
  let $k0_s = $3;
  for (let $k0_i = 0; $k0_i < $k0_groups; $k0_i += 1) {
  {
  const $k0_s$next = $4($k0_s, $k0_i);
  $k0_s = $k0_s$next;
  }
  let $k0_fuel = $k0_budget;
  while (0 < $k0_fuel && $5($k0_s)) {
  $k0_fuel = $k0_fuel - 1;
  const $k0_addr = $6($k0_s);
  const $k0_old = $k0_out[$k0_addr] ?? 0;
  const $k0_change = $7($k0_s, $k0_old);
  const $k0_word = $k0_change[0];
  const $k0_s$next = $k0_change[1];
  $k0_s = $k0_s$next;
  $k0_out[$k0_addr] = $k0_word;
  }
  }
  return $8($k0_s, $k0_out);
  })()`
- Assumes: grouped indexed updates modify only a fresh Int32Array
- Vectors: `Falkara.Translation.Vectors.scatteredWords`

### `foldFloat64Rows`

- Read from: `Falkara.Kernel.foldFloat64Rows`
- Written as: `(() => {
  const $k0_n = $0;
  const $k0_rows = $1;
  const $k0_initial = $2;
  const $k0_out = new globalThis.Float64Array($k0_n);
  for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
  $k0_out[$k0_i] = $k0_initial;
  }
  for (let $k0_row = 0; $k0_row < $k0_rows; $k0_row += 1) {
  const $k0_arg = $3($k0_row);
  for (let $k0_i = 0; $k0_i < $k0_n; $k0_i += 1) {
  $k0_out[$k0_i] = $4($k0_arg, $k0_out[$k0_i] ?? 0, $k0_i);
  }
  }
  return $k0_out;
  })()`
- Assumes: each row updates only the current lane of a fresh Float64Array
- Vectors: `Falkara.Translation.Vectors.accumulatedRows`

### `foldByteExits`

- Read from: `Falkara.Kernel.foldByteExits`
- Written as: `(() => {
  const $k0_bytes = $0;
  const $k0_end = $k0_bytes.length;
  let $k0_cursor = 0;
  let $k0_s = $1;
  while ($k0_cursor < $k0_end) {
  const $k0_found = $k0_bytes.indexOf($2($k0_s), $k0_cursor);
  if ($k0_found < 0) {
  $k0_cursor = $k0_end;
  } else {
  {
  const $k0_s$next = $3($k0_s, $k0_found);
  $k0_s = $k0_s$next;
  }
  $k0_cursor = $k0_found + 1;
  }
  }
  return $4($k0_s);
  })()`
- Assumes: indexOf skips precisely the bytes on which the state transition is the identity
- Vectors: `Falkara.Translation.Vectors.byteTransitions`

### `samplesOfArray`

- Read from: `Falkara.Kernel.Samples.mk`
- Written as: `$0`
- Assumes: a binary64 array is a read-only sample view
- Vectors: `Falkara.Translation.Vectors.denseObservations`

### `sampleGet`

- Read from: `Falkara.Kernel.Samples.get`
- Written as: `$0[$1] ?? 0`
- Assumes: a missing sample reads as zero
- Vectors: `Falkara.Translation.Vectors.denseObservations`

### `foldByteSet`

- Read from: `Falkara.Kernel.foldByteSet`
- Written as: `(() => {
  const $k0_bytes = $0;
  const $k0_probe = $1;
  const $k0_end = $k0_bytes.length;
  const $k0_last = $k0_end - 1;
  const $k0_fits = $k0_end < 4294967295;
  let $k0_memo: Uint32Array | undefined = undefined;
  let $k0_marks: Uint32Array | undefined = undefined;
  let $k0_stamp = 0;
  let $k0_markSet: ReadonlyArray<number> | undefined = undefined;
  let $k0_pos = 0;
  let $k0_s = $2;
  while ($k0_pos < $k0_end) {
  if ($k0_pos < $k0_last) {
  const $k0_set = $3($k0_s);
  const $k0_setLen = $k0_set.length;
  const $k0_nextLimit = $k0_pos + $k0_probe;
  const $k0_limit = $k0_nextLimit < $k0_last ? $k0_nextLimit : $k0_last;
  if ($k0_setLen === 3) {
  const $k0_key0 = $k0_set[0] ?? 0;
  const $k0_key1 = $k0_set[1] ?? 0;
  const $k0_key2 = $k0_set[2] ?? 0;
  while ($k0_pos < $k0_limit && $k0_bytes[$k0_pos] !== $k0_key0 && $k0_bytes[$k0_pos] !== $k0_key1 && $k0_bytes[$k0_pos] !== $k0_key2) {
  $k0_pos = $k0_pos + 1;
  }
  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
  if ($k0_memo === undefined) {
  $k0_memo = new globalThis.Uint32Array(256);
  }
  let $k0_least = $k0_last;
  let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
  if ($k0_hit0 <= $k0_pos) {
  const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
  $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
  $k0_memo[$k0_key0] = $k0_fits ? $k0_hit0 : ($k0_hit0 <= 4294967295 ? $k0_hit0 : 0);
  }
  if ($k0_hit0 - 1 < $k0_least) {
  $k0_least = $k0_hit0 - 1;
  }
  let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
  if ($k0_hit1 <= $k0_pos) {
  const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
  $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
  $k0_memo[$k0_key1] = $k0_fits ? $k0_hit1 : ($k0_hit1 <= 4294967295 ? $k0_hit1 : 0);
  }
  if ($k0_hit1 - 1 < $k0_least) {
  $k0_least = $k0_hit1 - 1;
  }
  let $k0_hit2 = $k0_memo[$k0_key2] ?? 0;
  if ($k0_hit2 <= $k0_pos) {
  const $k0_found2 = $k0_bytes.indexOf($k0_key2, $k0_pos);
  $k0_hit2 = ($k0_found2 < 0 ? $k0_end : $k0_found2) + 1;
  $k0_memo[$k0_key2] = $k0_fits ? $k0_hit2 : ($k0_hit2 <= 4294967295 ? $k0_hit2 : 0);
  }
  if ($k0_hit2 - 1 < $k0_least) {
  $k0_least = $k0_hit2 - 1;
  }
  $k0_pos = $k0_least;
  }
  } else {
  if ($k0_setLen === 2) {
  const $k0_key0 = $k0_set[0] ?? 0;
  const $k0_key1 = $k0_set[1] ?? 0;
  while ($k0_pos < $k0_limit && $k0_bytes[$k0_pos] !== $k0_key0 && $k0_bytes[$k0_pos] !== $k0_key1) {
  $k0_pos = $k0_pos + 1;
  }
  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
  if ($k0_memo === undefined) {
  $k0_memo = new globalThis.Uint32Array(256);
  }
  let $k0_least = $k0_last;
  let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
  if ($k0_hit0 <= $k0_pos) {
  const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
  $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
  $k0_memo[$k0_key0] = $k0_fits ? $k0_hit0 : ($k0_hit0 <= 4294967295 ? $k0_hit0 : 0);
  }
  if ($k0_hit0 - 1 < $k0_least) {
  $k0_least = $k0_hit0 - 1;
  }
  let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
  if ($k0_hit1 <= $k0_pos) {
  const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
  $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
  $k0_memo[$k0_key1] = $k0_fits ? $k0_hit1 : ($k0_hit1 <= 4294967295 ? $k0_hit1 : 0);
  }
  if ($k0_hit1 - 1 < $k0_least) {
  $k0_least = $k0_hit1 - 1;
  }
  $k0_pos = $k0_least;
  }
  } else {
  if ($k0_setLen === 1) {
  const $k0_key0 = $k0_set[0] ?? 0;
  while ($k0_pos < $k0_limit && $k0_bytes[$k0_pos] !== $k0_key0) {
  $k0_pos = $k0_pos + 1;
  }
  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
  const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
  $k0_pos = $k0_found0 < 0 || $k0_last < $k0_found0 ? $k0_last : $k0_found0;
  }
  } else {
  if ($k0_setLen === 4) {
  const $k0_key0 = $k0_set[0] ?? 0;
  const $k0_key1 = $k0_set[1] ?? 0;
  const $k0_key2 = $k0_set[2] ?? 0;
  const $k0_key3 = $k0_set[3] ?? 0;
  while ($k0_pos < $k0_limit && $k0_bytes[$k0_pos] !== $k0_key0 && $k0_bytes[$k0_pos] !== $k0_key1 && $k0_bytes[$k0_pos] !== $k0_key2 && $k0_bytes[$k0_pos] !== $k0_key3) {
  $k0_pos = $k0_pos + 1;
  }
  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
  if ($k0_memo === undefined) {
  $k0_memo = new globalThis.Uint32Array(256);
  }
  let $k0_least = $k0_last;
  let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
  if ($k0_hit0 <= $k0_pos) {
  const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
  $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
  $k0_memo[$k0_key0] = $k0_fits ? $k0_hit0 : ($k0_hit0 <= 4294967295 ? $k0_hit0 : 0);
  }
  if ($k0_hit0 - 1 < $k0_least) {
  $k0_least = $k0_hit0 - 1;
  }
  let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
  if ($k0_hit1 <= $k0_pos) {
  const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
  $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
  $k0_memo[$k0_key1] = $k0_fits ? $k0_hit1 : ($k0_hit1 <= 4294967295 ? $k0_hit1 : 0);
  }
  if ($k0_hit1 - 1 < $k0_least) {
  $k0_least = $k0_hit1 - 1;
  }
  let $k0_hit2 = $k0_memo[$k0_key2] ?? 0;
  if ($k0_hit2 <= $k0_pos) {
  const $k0_found2 = $k0_bytes.indexOf($k0_key2, $k0_pos);
  $k0_hit2 = ($k0_found2 < 0 ? $k0_end : $k0_found2) + 1;
  $k0_memo[$k0_key2] = $k0_fits ? $k0_hit2 : ($k0_hit2 <= 4294967295 ? $k0_hit2 : 0);
  }
  if ($k0_hit2 - 1 < $k0_least) {
  $k0_least = $k0_hit2 - 1;
  }
  let $k0_hit3 = $k0_memo[$k0_key3] ?? 0;
  if ($k0_hit3 <= $k0_pos) {
  const $k0_found3 = $k0_bytes.indexOf($k0_key3, $k0_pos);
  $k0_hit3 = ($k0_found3 < 0 ? $k0_end : $k0_found3) + 1;
  $k0_memo[$k0_key3] = $k0_fits ? $k0_hit3 : ($k0_hit3 <= 4294967295 ? $k0_hit3 : 0);
  }
  if ($k0_hit3 - 1 < $k0_least) {
  $k0_least = $k0_hit3 - 1;
  }
  $k0_pos = $k0_least;
  }
  } else {
  if ($k0_setLen === 0) {
  $k0_pos = $k0_last;
  } else {
  if ($k0_marks === undefined) {
  $k0_marks = new globalThis.Uint32Array(256);
  }
  if ($k0_set !== $k0_markSet) {
  $k0_stamp = $k0_stamp + 1 >>> 0;
  if ($k0_stamp === 0) {
  $k0_marks.fill(0);
  $k0_stamp = 1;
  }
  for (let $k0_j = 0; $k0_j < $k0_setLen; $k0_j += 1) {
  $k0_marks[$k0_set[$k0_j] ?? 0] = $k0_stamp;
  }
  $k0_markSet = $k0_set;
  }
  while ($k0_pos < $k0_limit && $k0_marks[$k0_bytes[$k0_pos] ?? 0] !== $k0_stamp) {
  $k0_pos = $k0_pos + 1;
  }
  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
  if ($k0_memo === undefined) {
  $k0_memo = new globalThis.Uint32Array(256);
  }
  let $k0_least = $k0_last;
  for (let $k0_j = 0; $k0_j < $k0_setLen; $k0_j += 1) {
  const $k0_key = $k0_set[$k0_j] ?? 0;
  let $k0_hit = $k0_memo[$k0_key] ?? 0;
  if ($k0_hit <= $k0_pos) {
  const $k0_found = $k0_bytes.indexOf($k0_key, $k0_pos);
  $k0_hit = ($k0_found < 0 ? $k0_end : $k0_found) + 1;
  $k0_memo[$k0_key] = $k0_fits ? $k0_hit : ($k0_hit <= 4294967295 ? $k0_hit : 0);
  }
  if ($k0_hit - 1 < $k0_least) {
  $k0_least = $k0_hit - 1;
  }
  }
  $k0_pos = $k0_least;
  }
  }
  }
  }
  }
  }
  }
  const $k0_byte = $k0_bytes[$k0_pos] ?? 0;
  {
  const $k0_s$next = $4($k0_s, $k0_pos, $k0_byte);
  $k0_s = $k0_s$next;
  }
  $k0_pos = $k0_pos + 1;
  }
  return $5($k0_s);
  })()`
- Assumes: a cached search finds the earliest active byte or the final position
- Vectors: `Falkara.Translation.Vectors.byteSetObservations`

### `byteRecords`

- Read from: `Falkara.Kernel.byteRecords`
- Written as: `(() => {
  const $k0_bytes = $0;
  const $k0_probe = $1;
  const $k0_end = $k0_bytes.length;
  const $k0_last = $k0_end - 1;
  const $k0_fits = $k0_end < 4294967295;
  let $k0_memo: Uint32Array | undefined = undefined;
  let $k0_marks: Uint32Array | undefined = undefined;
  let $k0_stamp = 0;
  let $k0_markSet: ReadonlyArray<number> | undefined = undefined;
  let $k0_pos = 0;
  let $k0_s = $2;
  const $k0_out = new globalThis.Uint32Array($k0_end * 3);
  let $k0_used = 0;
  while ($k0_pos < $k0_end) {
  if ($k0_pos < $k0_last) {
  const $k0_set = $3($k0_s);
  const $k0_setLen = $k0_set.length;
  const $k0_nextLimit = $k0_pos + $k0_probe;
  const $k0_limit = $k0_nextLimit < $k0_last ? $k0_nextLimit : $k0_last;
  if ($k0_setLen === 3) {
  const $k0_key0 = $k0_set[0] ?? 0;
  const $k0_key1 = $k0_set[1] ?? 0;
  const $k0_key2 = $k0_set[2] ?? 0;
  while ($k0_pos < $k0_limit && $k0_bytes[$k0_pos] !== $k0_key0 && $k0_bytes[$k0_pos] !== $k0_key1 && $k0_bytes[$k0_pos] !== $k0_key2) {
  $k0_pos = $k0_pos + 1;
  }
  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
  if ($k0_memo === undefined) {
  $k0_memo = new globalThis.Uint32Array(256);
  }
  let $k0_least = $k0_last;
  let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
  if ($k0_hit0 <= $k0_pos) {
  const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
  $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
  $k0_memo[$k0_key0] = $k0_fits ? $k0_hit0 : ($k0_hit0 <= 4294967295 ? $k0_hit0 : 0);
  }
  if ($k0_hit0 - 1 < $k0_least) {
  $k0_least = $k0_hit0 - 1;
  }
  let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
  if ($k0_hit1 <= $k0_pos) {
  const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
  $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
  $k0_memo[$k0_key1] = $k0_fits ? $k0_hit1 : ($k0_hit1 <= 4294967295 ? $k0_hit1 : 0);
  }
  if ($k0_hit1 - 1 < $k0_least) {
  $k0_least = $k0_hit1 - 1;
  }
  let $k0_hit2 = $k0_memo[$k0_key2] ?? 0;
  if ($k0_hit2 <= $k0_pos) {
  const $k0_found2 = $k0_bytes.indexOf($k0_key2, $k0_pos);
  $k0_hit2 = ($k0_found2 < 0 ? $k0_end : $k0_found2) + 1;
  $k0_memo[$k0_key2] = $k0_fits ? $k0_hit2 : ($k0_hit2 <= 4294967295 ? $k0_hit2 : 0);
  }
  if ($k0_hit2 - 1 < $k0_least) {
  $k0_least = $k0_hit2 - 1;
  }
  $k0_pos = $k0_least;
  }
  } else {
  if ($k0_setLen === 2) {
  const $k0_key0 = $k0_set[0] ?? 0;
  const $k0_key1 = $k0_set[1] ?? 0;
  while ($k0_pos < $k0_limit && $k0_bytes[$k0_pos] !== $k0_key0 && $k0_bytes[$k0_pos] !== $k0_key1) {
  $k0_pos = $k0_pos + 1;
  }
  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
  if ($k0_memo === undefined) {
  $k0_memo = new globalThis.Uint32Array(256);
  }
  let $k0_least = $k0_last;
  let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
  if ($k0_hit0 <= $k0_pos) {
  const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
  $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
  $k0_memo[$k0_key0] = $k0_fits ? $k0_hit0 : ($k0_hit0 <= 4294967295 ? $k0_hit0 : 0);
  }
  if ($k0_hit0 - 1 < $k0_least) {
  $k0_least = $k0_hit0 - 1;
  }
  let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
  if ($k0_hit1 <= $k0_pos) {
  const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
  $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
  $k0_memo[$k0_key1] = $k0_fits ? $k0_hit1 : ($k0_hit1 <= 4294967295 ? $k0_hit1 : 0);
  }
  if ($k0_hit1 - 1 < $k0_least) {
  $k0_least = $k0_hit1 - 1;
  }
  $k0_pos = $k0_least;
  }
  } else {
  if ($k0_setLen === 1) {
  const $k0_key0 = $k0_set[0] ?? 0;
  while ($k0_pos < $k0_limit && $k0_bytes[$k0_pos] !== $k0_key0) {
  $k0_pos = $k0_pos + 1;
  }
  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
  const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
  $k0_pos = $k0_found0 < 0 || $k0_last < $k0_found0 ? $k0_last : $k0_found0;
  }
  } else {
  if ($k0_setLen === 4) {
  const $k0_key0 = $k0_set[0] ?? 0;
  const $k0_key1 = $k0_set[1] ?? 0;
  const $k0_key2 = $k0_set[2] ?? 0;
  const $k0_key3 = $k0_set[3] ?? 0;
  while ($k0_pos < $k0_limit && $k0_bytes[$k0_pos] !== $k0_key0 && $k0_bytes[$k0_pos] !== $k0_key1 && $k0_bytes[$k0_pos] !== $k0_key2 && $k0_bytes[$k0_pos] !== $k0_key3) {
  $k0_pos = $k0_pos + 1;
  }
  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
  if ($k0_memo === undefined) {
  $k0_memo = new globalThis.Uint32Array(256);
  }
  let $k0_least = $k0_last;
  let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
  if ($k0_hit0 <= $k0_pos) {
  const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
  $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
  $k0_memo[$k0_key0] = $k0_fits ? $k0_hit0 : ($k0_hit0 <= 4294967295 ? $k0_hit0 : 0);
  }
  if ($k0_hit0 - 1 < $k0_least) {
  $k0_least = $k0_hit0 - 1;
  }
  let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
  if ($k0_hit1 <= $k0_pos) {
  const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
  $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
  $k0_memo[$k0_key1] = $k0_fits ? $k0_hit1 : ($k0_hit1 <= 4294967295 ? $k0_hit1 : 0);
  }
  if ($k0_hit1 - 1 < $k0_least) {
  $k0_least = $k0_hit1 - 1;
  }
  let $k0_hit2 = $k0_memo[$k0_key2] ?? 0;
  if ($k0_hit2 <= $k0_pos) {
  const $k0_found2 = $k0_bytes.indexOf($k0_key2, $k0_pos);
  $k0_hit2 = ($k0_found2 < 0 ? $k0_end : $k0_found2) + 1;
  $k0_memo[$k0_key2] = $k0_fits ? $k0_hit2 : ($k0_hit2 <= 4294967295 ? $k0_hit2 : 0);
  }
  if ($k0_hit2 - 1 < $k0_least) {
  $k0_least = $k0_hit2 - 1;
  }
  let $k0_hit3 = $k0_memo[$k0_key3] ?? 0;
  if ($k0_hit3 <= $k0_pos) {
  const $k0_found3 = $k0_bytes.indexOf($k0_key3, $k0_pos);
  $k0_hit3 = ($k0_found3 < 0 ? $k0_end : $k0_found3) + 1;
  $k0_memo[$k0_key3] = $k0_fits ? $k0_hit3 : ($k0_hit3 <= 4294967295 ? $k0_hit3 : 0);
  }
  if ($k0_hit3 - 1 < $k0_least) {
  $k0_least = $k0_hit3 - 1;
  }
  $k0_pos = $k0_least;
  }
  } else {
  if ($k0_setLen === 0) {
  $k0_pos = $k0_last;
  } else {
  if ($k0_marks === undefined) {
  $k0_marks = new globalThis.Uint32Array(256);
  }
  if ($k0_set !== $k0_markSet) {
  $k0_stamp = $k0_stamp + 1 >>> 0;
  if ($k0_stamp === 0) {
  $k0_marks.fill(0);
  $k0_stamp = 1;
  }
  for (let $k0_j = 0; $k0_j < $k0_setLen; $k0_j += 1) {
  $k0_marks[$k0_set[$k0_j] ?? 0] = $k0_stamp;
  }
  $k0_markSet = $k0_set;
  }
  while ($k0_pos < $k0_limit && $k0_marks[$k0_bytes[$k0_pos] ?? 0] !== $k0_stamp) {
  $k0_pos = $k0_pos + 1;
  }
  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
  if ($k0_memo === undefined) {
  $k0_memo = new globalThis.Uint32Array(256);
  }
  let $k0_least = $k0_last;
  for (let $k0_j = 0; $k0_j < $k0_setLen; $k0_j += 1) {
  const $k0_key = $k0_set[$k0_j] ?? 0;
  let $k0_hit = $k0_memo[$k0_key] ?? 0;
  if ($k0_hit <= $k0_pos) {
  const $k0_found = $k0_bytes.indexOf($k0_key, $k0_pos);
  $k0_hit = ($k0_found < 0 ? $k0_end : $k0_found) + 1;
  $k0_memo[$k0_key] = $k0_fits ? $k0_hit : ($k0_hit <= 4294967295 ? $k0_hit : 0);
  }
  if ($k0_hit - 1 < $k0_least) {
  $k0_least = $k0_hit - 1;
  }
  }
  $k0_pos = $k0_least;
  }
  }
  }
  }
  }
  }
  }
  const $k0_byte = $k0_bytes[$k0_pos] ?? 0;
  if ($5($k0_s, $k0_pos, $k0_byte)) {
  const $k0_record = $6($k0_s, $k0_pos, $k0_byte);
  const $k0_firstWord = $k0_record[0];
  const $k0_secondWord = $k0_record[1][0];
  const $k0_thirdWord = $k0_record[1][1];
  $k0_out[$k0_used] = $k0_firstWord;
  $k0_out[$k0_used + 1] = $k0_secondWord;
  $k0_out[$k0_used + 2] = $k0_thirdWord;
  $k0_used = $k0_used + 3;
  }
  {
  const $k0_s$next = $4($k0_s, $k0_pos, $k0_byte);
  $k0_s = $k0_s$next;
  }
  $k0_pos = $k0_pos + 1;
  }
  return $k0_out.subarray(0, $k0_used);
  })()`
- Assumes: at most three owned words are appended per visited byte
- Vectors: `Falkara.Translation.Vectors.recordObservations`

### `denseRows`

- Read from: `Falkara.Kernel.denseRows`
- Written as: `(() => {
  const $k0_rows = $0;
  const $k0_width = $1;
  return ($k0_source: Float32Array | Float64Array, $k0_out: Float64Array, $k0_scratch: Float64Array, $k0_report: ((reason: string, operand: number) => void) | undefined) => {
  if (!globalThis.ArrayBuffer.isView($k0_source) || globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_source.buffer)) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('fixed ordinary buffer');
  }
  return $k0_report('fixed ordinary buffer', 0);
  }
  if (!globalThis.ArrayBuffer.isView($k0_out) || globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_out.buffer)) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('fixed ordinary buffer');
  }
  return $k0_report('fixed ordinary buffer', 0);
  }
  if (!(0 <= $k0_rows && (globalThis.Number.isSafeInteger($k0_rows) && (0 <= $k0_width && (globalThis.Number.isSafeInteger($k0_width) && (globalThis.Number.isSafeInteger($k0_rows * $k0_width) && $k0_rows * $k0_width <= $k0_out.length)))))) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('output capacity');
  }
  return $k0_report('output capacity', 0);
  }
  if ($k0_source.buffer === $k0_out.buffer && ($k0_source.byteLength && ($k0_out.byteLength && ($k0_source.byteOffset < $k0_out.byteOffset + $k0_out.byteLength && $k0_out.byteOffset < $k0_source.byteOffset + $k0_source.byteLength)))) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('overlapping views');
  }
  return $k0_report('overlapping views', 0);
  }
  for (let $k0_row = 0; $k0_row < $k0_rows; $k0_row += 1) {
  const $k0_base = $k0_row * $k0_width;
  const $k0_extent = $2($k0_source, $k0_row);
  const $k0_count = globalThis.Math.trunc($k0_extent);
  if (!(0 <= $k0_count && $k0_count <= $k0_width)) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('invalid extent');
  }
  return $k0_report('invalid extent', $k0_extent);
  }
  let $k0_acc = 0;
  for (let $k0_i = 0; $k0_i < $k0_count; $k0_i += 1) {
  const $k0_delta = $3($k0_source, $k0_row, $k0_i);
  const $k0_pair = $4($k0_acc, $k0_delta);
  const $k0_next = $k0_pair[0];
  const $k0_cell = $k0_pair[1][0];
  if (!$k0_pair[1][1]) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('invalid cell');
  }
  return $k0_report('invalid cell', $k0_cell);
  }
  $k0_acc = $k0_next;
  $k0_out[$k0_base + $k0_i] = $k0_cell;
  }
  if ($k0_count < $k0_width) {
  $k0_out.fill(0, $k0_base + $k0_count, $k0_base + $k0_width);
  }
  }
  };
  })()`
- Assumes: disjoint row writes preserve binary64 cells and stop at the first fault
- Vectors: `Falkara.Translation.Vectors.denseObservations`

### `scatterRows`

- Read from: `Falkara.Kernel.scatterRows`
- Written as: `(() => {
  const $k0_rows = $0;
  const $k0_width = $1;
  const $k0_work = $2;
  const $k0_updates = $3;
  return ($k0_source: Float32Array | Float64Array, $k0_out: Float64Array, $k0_scratch: Float64Array, $k0_report: ((reason: string, operand: number) => void) | undefined) => {
  if (!globalThis.ArrayBuffer.isView($k0_source) || globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_source.buffer)) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('fixed ordinary buffer');
  }
  return $k0_report('fixed ordinary buffer', 0);
  }
  if (!globalThis.ArrayBuffer.isView($k0_out) || globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_out.buffer)) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('fixed ordinary buffer');
  }
  return $k0_report('fixed ordinary buffer', 0);
  }
  if (!(0 <= $k0_rows && (globalThis.Number.isSafeInteger($k0_rows) && (0 <= $k0_width && (globalThis.Number.isSafeInteger($k0_width) && (globalThis.Number.isSafeInteger($k0_rows * $k0_width) && $k0_rows * $k0_width <= $k0_out.length)))))) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('output capacity');
  }
  return $k0_report('output capacity', 0);
  }
  if ($k0_source.buffer === $k0_out.buffer && ($k0_source.byteLength && ($k0_out.byteLength && ($k0_source.byteOffset < $k0_out.byteOffset + $k0_out.byteLength && $k0_out.byteOffset < $k0_source.byteOffset + $k0_source.byteLength)))) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('overlapping views');
  }
  return $k0_report('overlapping views', 0);
  }
  if (!globalThis.ArrayBuffer.isView($k0_scratch) || globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_scratch.buffer)) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('fixed ordinary buffer');
  }
  return $k0_report('fixed ordinary buffer', 0);
  }
  if (!(0 <= $k0_work && (globalThis.Number.isSafeInteger($k0_work) && ($k0_width <= $k0_work && $k0_work <= $k0_scratch.length)))) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('scratch capacity');
  }
  return $k0_report('scratch capacity', 0);
  }
  if ($k0_source.buffer === $k0_scratch.buffer && ($k0_source.byteLength && ($k0_scratch.byteLength && ($k0_source.byteOffset < $k0_scratch.byteOffset + $k0_scratch.byteLength && $k0_scratch.byteOffset < $k0_source.byteOffset + $k0_source.byteLength))) || $k0_out.buffer === $k0_scratch.buffer && ($k0_out.byteLength && ($k0_scratch.byteLength && ($k0_out.byteOffset < $k0_scratch.byteOffset + $k0_scratch.byteLength && $k0_scratch.byteOffset < $k0_out.byteOffset + $k0_out.byteLength)))) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('overlapping views');
  }
  return $k0_report('overlapping views', 0);
  }
  for (let $k0_row = 0; $k0_row < $k0_rows; $k0_row += 1) {
  const $k0_base = $k0_row * $k0_width;
  $k0_scratch.fill(0, 0, $k0_work);
  for (let $k0_j = 0; $k0_j < $k0_updates; $k0_j += 1) {
  const $k0_slot = globalThis.Math.floor($4($k0_source, $k0_row, $k0_j));
  if (!(0 <= $k0_slot && $k0_slot < $k0_work)) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('invalid slot');
  }
  return $k0_report('invalid slot', 0);
  }
  $k0_scratch[$k0_slot] = ($k0_scratch[$k0_slot] ?? 0) + $5($k0_source, $k0_row, $k0_j);
  }
  let $k0_acc = 0;
  for (let $k0_i = 0; $k0_i < $k0_width; $k0_i += 1) {
  const $k0_delta = $k0_scratch[$k0_i] ?? 0;
  const $k0_pair = $6($k0_acc, $k0_delta);
  const $k0_next = $k0_pair[0];
  const $k0_cell = $k0_pair[1][0];
  if (!$k0_pair[1][1]) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('invalid cell');
  }
  return $k0_report('invalid cell', $k0_cell);
  }
  $k0_acc = $k0_next;
  $k0_out[$k0_base + $k0_i] = $k0_cell;
  }
  }
  };
  })()`
- Assumes: checked scatter updates reuse disjoint scratch and preserve the fault prefix
- Vectors: `Falkara.Translation.Vectors.scatterObservations`

### `writtenCells`

- Read from: `Falkara.Kernel.writtenCells`
- Written as: `(() => {
  const $k0_writer = $0;
  const $k0_source = $1;
  const $k0_out = new globalThis.Float64Array($2);
  const $k0_work = new globalThis.Float64Array($3);
  $k0_writer($k0_source, $k0_out, $k0_work, () => {
  });
  return $k0_out;
  })()`
- Assumes: the fresh destination contains the completed writes before the first fault
- Vectors: `Falkara.Translation.Vectors.denseObservations`

### `recordWriter`

- Read from: `Falkara.Kernel.recordWriter`
- Written as: `(() => {
  return ($k0_input: Uint8Array, $k0_sink: Uint32Array, $k0_report: ((reason: string) => void) | undefined) => {
  const $k0_bytes = $k0_input;
  const $k0_probe = $0;
  const $k0_end = $k0_bytes.length;
  const $k0_last = $k0_end - 1;
  const $k0_fits = $k0_end < 4294967295;
  let $k0_memo: Uint32Array | undefined = undefined;
  let $k0_marks: Uint32Array | undefined = undefined;
  let $k0_stamp = 0;
  let $k0_markSet: ReadonlyArray<number> | undefined = undefined;
  let $k0_pos = 0;
  let $k0_s = $1;
  const $k0_out = $k0_sink;
  let $k0_used = 0;
  if (!globalThis.ArrayBuffer.isView($k0_bytes) || globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_bytes.buffer)) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('fixed ordinary buffer');
  }
  $k0_report('fixed ordinary buffer');
  return [$k0_used / 3, $7($k0_s)] as const;
  }
  if (!globalThis.ArrayBuffer.isView($k0_out) || globalThis.Reflect.get(globalThis.ArrayBuffer.prototype, 'resizable', $k0_out.buffer)) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('fixed ordinary buffer');
  }
  $k0_report('fixed ordinary buffer');
  return [$k0_used / 3, $7($k0_s)] as const;
  }
  if ($k0_bytes.buffer === $k0_out.buffer && ($k0_bytes.byteLength && ($k0_out.byteLength && ($k0_bytes.byteOffset < $k0_out.byteOffset + $k0_out.byteLength && $k0_out.byteOffset < $k0_bytes.byteOffset + $k0_bytes.byteLength)))) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('overlapping views');
  }
  $k0_report('overlapping views');
  return [$k0_used / 3, $7($k0_s)] as const;
  }
  const $k0_outLen = $k0_out.length;
  while ($k0_pos < $k0_end) {
  if ($k0_pos < $k0_last) {
  const $k0_set = $2($k0_s);
  const $k0_setLen = $k0_set.length;
  const $k0_nextLimit = $k0_pos + $k0_probe;
  const $k0_limit = $k0_nextLimit < $k0_last ? $k0_nextLimit : $k0_last;
  if ($k0_setLen === 3) {
  const $k0_key0 = $k0_set[0] ?? 0;
  const $k0_key1 = $k0_set[1] ?? 0;
  const $k0_key2 = $k0_set[2] ?? 0;
  while ($k0_pos < $k0_limit && $k0_bytes[$k0_pos] !== $k0_key0 && $k0_bytes[$k0_pos] !== $k0_key1 && $k0_bytes[$k0_pos] !== $k0_key2) {
  $k0_pos = $k0_pos + 1;
  }
  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
  if ($k0_memo === undefined) {
  $k0_memo = new globalThis.Uint32Array(256);
  }
  let $k0_least = $k0_last;
  let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
  if ($k0_hit0 <= $k0_pos) {
  const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
  $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
  $k0_memo[$k0_key0] = $k0_fits ? $k0_hit0 : ($k0_hit0 <= 4294967295 ? $k0_hit0 : 0);
  }
  if ($k0_hit0 - 1 < $k0_least) {
  $k0_least = $k0_hit0 - 1;
  }
  let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
  if ($k0_hit1 <= $k0_pos) {
  const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
  $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
  $k0_memo[$k0_key1] = $k0_fits ? $k0_hit1 : ($k0_hit1 <= 4294967295 ? $k0_hit1 : 0);
  }
  if ($k0_hit1 - 1 < $k0_least) {
  $k0_least = $k0_hit1 - 1;
  }
  let $k0_hit2 = $k0_memo[$k0_key2] ?? 0;
  if ($k0_hit2 <= $k0_pos) {
  const $k0_found2 = $k0_bytes.indexOf($k0_key2, $k0_pos);
  $k0_hit2 = ($k0_found2 < 0 ? $k0_end : $k0_found2) + 1;
  $k0_memo[$k0_key2] = $k0_fits ? $k0_hit2 : ($k0_hit2 <= 4294967295 ? $k0_hit2 : 0);
  }
  if ($k0_hit2 - 1 < $k0_least) {
  $k0_least = $k0_hit2 - 1;
  }
  $k0_pos = $k0_least;
  }
  } else {
  if ($k0_setLen === 2) {
  const $k0_key0 = $k0_set[0] ?? 0;
  const $k0_key1 = $k0_set[1] ?? 0;
  while ($k0_pos < $k0_limit && $k0_bytes[$k0_pos] !== $k0_key0 && $k0_bytes[$k0_pos] !== $k0_key1) {
  $k0_pos = $k0_pos + 1;
  }
  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
  if ($k0_memo === undefined) {
  $k0_memo = new globalThis.Uint32Array(256);
  }
  let $k0_least = $k0_last;
  let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
  if ($k0_hit0 <= $k0_pos) {
  const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
  $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
  $k0_memo[$k0_key0] = $k0_fits ? $k0_hit0 : ($k0_hit0 <= 4294967295 ? $k0_hit0 : 0);
  }
  if ($k0_hit0 - 1 < $k0_least) {
  $k0_least = $k0_hit0 - 1;
  }
  let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
  if ($k0_hit1 <= $k0_pos) {
  const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
  $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
  $k0_memo[$k0_key1] = $k0_fits ? $k0_hit1 : ($k0_hit1 <= 4294967295 ? $k0_hit1 : 0);
  }
  if ($k0_hit1 - 1 < $k0_least) {
  $k0_least = $k0_hit1 - 1;
  }
  $k0_pos = $k0_least;
  }
  } else {
  if ($k0_setLen === 1) {
  const $k0_key0 = $k0_set[0] ?? 0;
  while ($k0_pos < $k0_limit && $k0_bytes[$k0_pos] !== $k0_key0) {
  $k0_pos = $k0_pos + 1;
  }
  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
  const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
  $k0_pos = $k0_found0 < 0 || $k0_last < $k0_found0 ? $k0_last : $k0_found0;
  }
  } else {
  if ($k0_setLen === 4) {
  const $k0_key0 = $k0_set[0] ?? 0;
  const $k0_key1 = $k0_set[1] ?? 0;
  const $k0_key2 = $k0_set[2] ?? 0;
  const $k0_key3 = $k0_set[3] ?? 0;
  while ($k0_pos < $k0_limit && $k0_bytes[$k0_pos] !== $k0_key0 && $k0_bytes[$k0_pos] !== $k0_key1 && $k0_bytes[$k0_pos] !== $k0_key2 && $k0_bytes[$k0_pos] !== $k0_key3) {
  $k0_pos = $k0_pos + 1;
  }
  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
  if ($k0_memo === undefined) {
  $k0_memo = new globalThis.Uint32Array(256);
  }
  let $k0_least = $k0_last;
  let $k0_hit0 = $k0_memo[$k0_key0] ?? 0;
  if ($k0_hit0 <= $k0_pos) {
  const $k0_found0 = $k0_bytes.indexOf($k0_key0, $k0_pos);
  $k0_hit0 = ($k0_found0 < 0 ? $k0_end : $k0_found0) + 1;
  $k0_memo[$k0_key0] = $k0_fits ? $k0_hit0 : ($k0_hit0 <= 4294967295 ? $k0_hit0 : 0);
  }
  if ($k0_hit0 - 1 < $k0_least) {
  $k0_least = $k0_hit0 - 1;
  }
  let $k0_hit1 = $k0_memo[$k0_key1] ?? 0;
  if ($k0_hit1 <= $k0_pos) {
  const $k0_found1 = $k0_bytes.indexOf($k0_key1, $k0_pos);
  $k0_hit1 = ($k0_found1 < 0 ? $k0_end : $k0_found1) + 1;
  $k0_memo[$k0_key1] = $k0_fits ? $k0_hit1 : ($k0_hit1 <= 4294967295 ? $k0_hit1 : 0);
  }
  if ($k0_hit1 - 1 < $k0_least) {
  $k0_least = $k0_hit1 - 1;
  }
  let $k0_hit2 = $k0_memo[$k0_key2] ?? 0;
  if ($k0_hit2 <= $k0_pos) {
  const $k0_found2 = $k0_bytes.indexOf($k0_key2, $k0_pos);
  $k0_hit2 = ($k0_found2 < 0 ? $k0_end : $k0_found2) + 1;
  $k0_memo[$k0_key2] = $k0_fits ? $k0_hit2 : ($k0_hit2 <= 4294967295 ? $k0_hit2 : 0);
  }
  if ($k0_hit2 - 1 < $k0_least) {
  $k0_least = $k0_hit2 - 1;
  }
  let $k0_hit3 = $k0_memo[$k0_key3] ?? 0;
  if ($k0_hit3 <= $k0_pos) {
  const $k0_found3 = $k0_bytes.indexOf($k0_key3, $k0_pos);
  $k0_hit3 = ($k0_found3 < 0 ? $k0_end : $k0_found3) + 1;
  $k0_memo[$k0_key3] = $k0_fits ? $k0_hit3 : ($k0_hit3 <= 4294967295 ? $k0_hit3 : 0);
  }
  if ($k0_hit3 - 1 < $k0_least) {
  $k0_least = $k0_hit3 - 1;
  }
  $k0_pos = $k0_least;
  }
  } else {
  if ($k0_setLen === 0) {
  $k0_pos = $k0_last;
  } else {
  if ($k0_marks === undefined) {
  $k0_marks = new globalThis.Uint32Array(256);
  }
  if ($k0_set !== $k0_markSet) {
  $k0_stamp = $k0_stamp + 1 >>> 0;
  if ($k0_stamp === 0) {
  $k0_marks.fill(0);
  $k0_stamp = 1;
  }
  for (let $k0_j = 0; $k0_j < $k0_setLen; $k0_j += 1) {
  $k0_marks[$k0_set[$k0_j] ?? 0] = $k0_stamp;
  }
  $k0_markSet = $k0_set;
  }
  while ($k0_pos < $k0_limit && $k0_marks[$k0_bytes[$k0_pos] ?? 0] !== $k0_stamp) {
  $k0_pos = $k0_pos + 1;
  }
  if ($k0_pos === $k0_limit && $k0_pos < $k0_last) {
  if ($k0_memo === undefined) {
  $k0_memo = new globalThis.Uint32Array(256);
  }
  let $k0_least = $k0_last;
  for (let $k0_j = 0; $k0_j < $k0_setLen; $k0_j += 1) {
  const $k0_key = $k0_set[$k0_j] ?? 0;
  let $k0_hit = $k0_memo[$k0_key] ?? 0;
  if ($k0_hit <= $k0_pos) {
  const $k0_found = $k0_bytes.indexOf($k0_key, $k0_pos);
  $k0_hit = ($k0_found < 0 ? $k0_end : $k0_found) + 1;
  $k0_memo[$k0_key] = $k0_fits ? $k0_hit : ($k0_hit <= 4294967295 ? $k0_hit : 0);
  }
  if ($k0_hit - 1 < $k0_least) {
  $k0_least = $k0_hit - 1;
  }
  }
  $k0_pos = $k0_least;
  }
  }
  }
  }
  }
  }
  }
  const $k0_byte = $k0_bytes[$k0_pos] ?? 0;
  const $k0_event = $3($k0_s, $k0_pos, $k0_byte);
  if ($5($k0_s, $k0_pos, $k0_event)) {
  if ($k0_outLen < $k0_used + 3) {
  if ($k0_report === undefined) {
  throw new globalThis.RangeError('record capacity');
  }
  $k0_report('record capacity');
  return [$k0_used / 3, $7($k0_s)] as const;
  }
  const $k0_record = $6($k0_s, $k0_pos, $k0_event);
  const $k0_firstWord = $k0_record[0];
  const $k0_secondWord = $k0_record[1][0];
  const $k0_thirdWord = $k0_record[1][1];
  $k0_out[$k0_used] = $k0_firstWord;
  $k0_out[$k0_used + 1] = $k0_secondWord;
  $k0_out[$k0_used + 2] = $k0_thirdWord;
  $k0_used = $k0_used + 3;
  }
  {
  const $k0_s$next = $4($k0_s, $k0_pos, $k0_event);
  $k0_s = $k0_s$next;
  }
  $k0_pos = $k0_pos + 1;
  }
  return [$k0_used / 3, $7($k0_s)] as const;
  };
  })()`
- Assumes: a disjoint sink receives only complete checked triples in input order
- Vectors: `Falkara.Translation.Vectors.partialRecords`

### `writtenWords`

- Read from: `Falkara.Kernel.writtenWords`
- Written as: `(() => {
  const $k0_writer = $0;
  const $k0_input = $1;
  const $k0_sink = new globalThis.Uint32Array($2);
  $k0_writer($k0_input, $k0_sink, () => {
  });
  return $k0_sink;
  })()`
- Assumes: fresh word storage exposes the prefix written before a capacity fault
- Vectors: `Falkara.Translation.Vectors.partialRecords`

### `wordOfFloat`

- Read from: `Falkara.Kernel.wordOfFloat`
- Written as: `$0 >>> 0`
- Assumes: unsigned shift by zero selects the low word of the truncated binary64 operand
- Vectors: `Falkara.Translation.Vectors.floatWords`

### `floatIsInt32`

- Read from: `Falkara.Kernel.isInt32`
- Written as: `($0 | 0) === $0`
- Assumes: signed word conversion preserves exactly the signed 32-bit integers
- Vectors: `Falkara.Translation.Vectors.floatWords`

## Structural rules

A structural rule maps a constructor of Lean to a constructor of Effect that holds the same values, so it holds by its form.

### `optionSome`

- Read from: `Option.some`
- Written as: `Option.some($0)`
- Vectors: none

### `optionNone`

- Read from: `Option.none`
- Written as: `Option.none()`
- Vectors: none

### `sequenceNil`

- Read from: `Stream'.Seq.nil`
- Written as: `Stream.empty`
- Vectors: none

### `sumRight`

- Read from: `Sum.inr`
- Written as: `Result.succeed($0)`
- Vectors: none

### `sumLeft`

- Read from: `Sum.inl`
- Written as: `Result.fail($0)`
- Vectors: none

### `booleanTrue`

- Read from: `Bool.true`
- Written as: `true`
- Vectors: none

### `booleanFalse`

- Read from: `Bool.false`
- Written as: `false`
- Vectors: none

### `integerOfNatural`

- Read from: `Int.ofNat`, `Nat.cast` at `Int`
- Written as: `$0`
- Vectors: none

### `uint8ToNatural`

- Read from: `UInt8.toNat`
- Written as: `$0`
- Vectors: none

### `uint8ToUInt32`

- Read from: `UInt8.toUInt32`
- Written as: `$0`
- Vectors: none

### `uint32ToNatural`

- Read from: `UInt32.toNat`
- Written as: `$0`
- Vectors: none

### `byteArrayEmpty`

- Read from: `ByteArray.empty`
- Written as: `globalThis.Uint8Array.of()`
- Vectors: `Falkara.Translation.Vectors.byteArrays`

### `floatArrayEmpty`

- Read from: `FloatArray.empty`
- Written as: `globalThis.Float64Array.of()`
- Vectors: `Falkara.Translation.Vectors.floatArrays`

## Erasures

An erasure leaves out a part of Lean that Effect has no counterpart of, so it holds by its form.

None.

## Unavailable primitives

A primitive that Effect does not implement fails the translation of every definition that applies it.

### `sequenceDestruct`

- Read from: `Stream'.Seq.destruct`
- Reason: a stream of Effect gives its first element and the rest only by an effect, which the translator does not write yet

## Exported functions without a theorem

A function that the binding exports and that no theorem that it exports states is checked by its vectors alone, at their own values, as no test of a theorem draws data for it.

- `Falkara.Cli.isPortableFilenameCharacter`
- `Falkara.Cli.isPortableFilename`
- `Falkara.Cli.hasTrailingPeriod`
- `Falkara.Presentation.Chromaticity.z`
- `Falkara.Simulation.MealyMachine.feedback`
- `Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra`
- `Falkara.Simulation.ResumptionCoalgebra.stepsM`

## Harness

A test trusts, beyond the rules, the functions of Effect below, which draw, read, run, and compare its values, as it measures with them and no rule states them.

- `Schema.Literals`
- `Schema.Void`
- `Schema.Rational`
- `Schema.Option`
- `Schema.Tuple`
- `Schema.Result`
- `Schema.Struct`
- `Schema.Array`
- `Schema.NonEmptyArray`
- `Schema.Constraint`
- `Stream.fromIterable`
- `Effect.fromResult`
- `Effect.runSync`
- `Effect.result`
- `Stream.take`
- `Stream.runCollect`
- `Stream.fromChannel`
- `Channel.concatWith`
- `Channel.map`
- `Channel.succeed`
- `Array.map`
- `Array.of`
- `Result.succeed`
- `Result.fail`
- `Equal.equals`

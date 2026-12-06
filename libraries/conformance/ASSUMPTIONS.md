<!-- Written by the translator from the rules of Effect, their vectors, the model, and the harness, so every change by hand is lost when the translator runs. -->

# Assumptions

The register lists everything that Falkara assumes of Effect: the model of an effect, the rule by which Effect writes every primitive of the core that the translator reads the theory into, and the functions of Effect that a test measures with. The translator writes it from the rules of `Binding/Effect/Rules`, the vectors of `Translation/Vectors`, the model of `Binding/Effect/Model`, and the harness of `Binding/Effect/Harness`, beside the tests of the vectors in `Translation.test.ts`, so it lists every rule, the model, and the harness as the binding states them. The lowering of the core into TypeScript is the translator's own, which its checks test, and lies outside the register.

A vector is a closed declaration of the theory that applies a primitive, whose value the kernel of Lean computes, and its test compares that value with the value of the expression that the rule writes. It checks the rule at its own values alone, and a stream and a resumption at their first elements, so the vectors test the assumptions and prove none. A template writes the argument at an index as a hole, such as `$0`.

## Versions

- Lean `4.36.0`, whose kernel computes the value of every vector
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
- Vectors: `Falkara.Translation.Vectors.rationalQuotient`, `Falkara.Translation.Vectors.rationalQuotientZero`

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

### `booleanOr`

- Read from: `Bool.or`, `Max.max` at `Bool`
- Written as: `$0 || $1`
- Assumes: `a || b` holds where either holds
- Vectors: `Falkara.Translation.Vectors.booleanOr`, `Falkara.Translation.Vectors.booleanSup`

### `booleanCond`

- Read from: `cond`, `ite`, `dite`
- Written as: `$0 ? $1 : $2`
- Assumes: `c ? a : b` is `a` where `c` holds and `b` where it does not
- Vectors: `Falkara.Translation.Vectors.booleanCond`, `Falkara.Translation.Vectors.choiceByProposition`, `Falkara.Translation.Vectors.choiceByProof`, `Falkara.Translation.Vectors.choiceByLiterals`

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

### `stringCharacters`

- Read from: `String.toList`
- Written as: `globalThis.Array.from($0)`
- Assumes: `globalThis.Array.from(s)` gives the characters of a well-formed string `s`, one for every code point
- Vectors: `Falkara.Translation.Vectors.stringCharacters`

### `stringOfCharacters`

- Read from: `String.ofList`
- Written as: `$0.join('')`
- Assumes: `cs.join('')` is the string of the characters `cs`
- Vectors: `Falkara.Translation.Vectors.stringOfCharacters`

### `arrayLength`

- Read from: `List.length`
- Written as: `$0.length`
- Assumes: `xs.length` is the number of the elements of `xs`
- Vectors: `Falkara.Translation.Vectors.arrayLength`

### `naturalLessEqual`

- Read from: `LE.le` at `Nat`
- Written as: `$0 <= $1`
- Assumes: `a <= b` holds where `a` is at most `b`
- Vectors: `Falkara.Translation.Vectors.naturalLessEqual`

### `booleanAnd`

- Read from: `Bool.and`, `Min.min` at `Bool`
- Written as: `$0 && $1`
- Assumes: `a && b` holds where both hold
- Vectors: `Falkara.Translation.Vectors.booleanAnd`, `Falkara.Translation.Vectors.booleanInf`

### `booleanNot`

- Read from: `Bool.not`, `Compl.compl` at `Bool`
- Written as: `!$0`
- Assumes: `!a` holds where `a` does not
- Vectors: `Falkara.Translation.Vectors.booleanNot`, `Falkara.Translation.Vectors.booleanCompl`

### `booleanImplies`

- Read from: `HImp.himp` at `Bool`
- Written as: `!$0 || $1`
- Assumes: `!a || b` holds where `a` implies `b`
- Vectors: `Falkara.Translation.Vectors.booleanImplies`

### `booleanExclusiveOr`

- Read from: `symmDiff` at `Bool`
- Written as: `$0 !== $1`
- Assumes: `a !== b` holds where exactly one of the booleans `a` and `b` holds
- Vectors: `Falkara.Translation.Vectors.booleanExclusiveOr`

### `booleanEquivalent`

- Read from: `bihimp` at `Bool`
- Written as: `$0 === $1`
- Assumes: `a === b` holds where the booleans `a` and `b` both hold or neither does
- Vectors: `Falkara.Translation.Vectors.booleanEquivalent`

### `booleanDifference`

- Read from: `SDiff.sdiff` at `Bool`
- Written as: `$0 && !$1`
- Assumes: `a && !b` holds where `a` holds and `b` does not
- Vectors: `Falkara.Translation.Vectors.booleanDifference`

### `arrayEvery`

- Read from: `List.all`
- Written as: `$0.every($1)`
- Assumes: `xs.every(p)` holds where `p` holds of every element of `xs`
- Vectors: `Falkara.Translation.Vectors.arrayEvery`

### `arrayContains`

- Read from: `List.contains` at `String`, `List.contains` at `Char`, `List.contains` at `Nat`, `List.contains` at `Bool`
- Written as: `$0.includes($1)`
- Assumes: `xs.includes(x)` holds where `x` is an element of `xs`
- Vectors: `Falkara.Translation.Vectors.arrayContainsString`, `Falkara.Translation.Vectors.arrayContainsCharacter`, `Falkara.Translation.Vectors.arrayContainsNatural`, `Falkara.Translation.Vectors.arrayContainsBoolean`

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

### `arrayTakeWhile`

- Read from: `List.takeWhile`
- Written as: `(<A>(values: ReadonlyArray<A>, predicate: (value: A) => boolean) => values.every(predicate) ? values : values.slice(0, values.findIndex((value) => !predicate(value))))($1, $0)`
- Assumes: `(<A>(values: ReadonlyArray<A>, predicate: (value: A) => boolean) => values.every(predicate) ? values : values.slice(0, values.findIndex((value) => !predicate(value))))(xs, p)` gives the elements of `xs` before the first of which `p` does not hold
- Vectors: `Falkara.Translation.Vectors.arrayTakeWhile`

### `arrayMap`

- Read from: `List.map`
- Written as: `$1.map($0)`
- Assumes: `xs.map(f)` gives `f` of every element of `xs`, in order
- Vectors: `Falkara.Translation.Vectors.arrayMap`

### `characterToUpper`

- Read from: `Char.toUpper`
- Written as: `'a' <= $0 && $0 <= 'z' ? $0.toUpperCase() : $0`
- Assumes: `'a' <= c && c <= 'z' ? c.toUpperCase() : c` is the capital of a letter `c` from `a` to `z`, and `c` otherwise
- Vectors: `Falkara.Translation.Vectors.arrayMap`

### `characterEquals`

- Read from: `BEq.beq` at `Char`
- Written as: `$0 === $1`
- Assumes: `a === b` holds where the characters `a` and `b` are one
- Vectors: `Falkara.Translation.Vectors.characterEquals`

### `characterNotEquals`

- Read from: `bne` at `Char`
- Written as: `$0 !== $1`
- Assumes: `a !== b` holds where the characters `a` and `b` differ
- Vectors: `Falkara.Translation.Vectors.characterNotEquals`

### `naturalEquals`

- Read from: `Eq` at `Nat`
- Written as: `$0 === $1`
- Assumes: `a === b` holds where the natural numbers `a` and `b` are equal
- Vectors: `Falkara.Translation.Vectors.naturalEquals`

### `naturalNotEquals`

- Read from: `Ne` at `Nat`
- Written as: `$0 !== $1`
- Assumes: `a !== b` holds where the natural numbers `a` and `b` differ
- Vectors: `Falkara.Translation.Vectors.naturalNotEquals`

### `naturalLessThan`

- Read from: `LT.lt` at `Nat`
- Written as: `$0 < $1`
- Assumes: `a < b` holds where `a` is less than `b`
- Vectors: `Falkara.Translation.Vectors.naturalLessThan`

### `naturalAdd`

- Read from: `HAdd.hAdd` at `Nat`
- Written as: `$0 + $1`
- Assumes: `a + b` is the sum of the natural numbers `a` and `b`, exactly where the sum is below 2^53
- Vectors: `Falkara.Translation.Vectors.naturalAdd`

### `naturalSub`

- Read from: `HSub.hSub` at `Nat`
- Written as: `$1 <= $0 ? $0 - $1 : 0`
- Assumes: `b <= a ? a - b : 0` is the difference of the natural numbers `a` and `b`, and 0 where `b` is the greater
- Vectors: `Falkara.Translation.Vectors.naturalSub`

### `naturalMul`

- Read from: `HMul.hMul` at `Nat`
- Written as: `$0 * $1`
- Assumes: `a * b` is the product of the natural numbers `a` and `b`, exactly where the product is below 2^53
- Vectors: `Falkara.Translation.Vectors.naturalMul`

### `naturalMin`

- Read from: `Min.min` at `Nat`
- Written as: `globalThis.Math.min($0, $1)`
- Assumes: `globalThis.Math.min(a, b)` is the lesser of the natural numbers `a` and `b`
- Vectors: `Falkara.Translation.Vectors.naturalMin`

### `naturalMax`

- Read from: `Max.max` at `Nat`
- Written as: `globalThis.Math.max($0, $1)`
- Assumes: `globalThis.Math.max(a, b)` is the greater of the natural numbers `a` and `b`
- Vectors: `Falkara.Translation.Vectors.naturalMax`

### `arrayFoldl`

- Read from: `List.foldl`
- Written as: `$2.reduce($0, $1)`
- Assumes: `xs.reduce(f, a)` gives `a` where `xs` is empty, and otherwise `f` of what the elements before the last give and the last element
- Vectors: `Falkara.Translation.Vectors.arrayFoldl`

### `stringPush`

- Read from: `String.push`
- Written as: `$0 + $1`
- Assumes: `s + c` is the string `s` followed by the character `c`
- Vectors: `Falkara.Translation.Vectors.stringPush`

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

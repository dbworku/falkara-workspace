/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Binding.Rule

meta import Mathlib.Util.VersoRoles -- shake: keep (the documentation uses the citation role)

/-!
# Stream

The module defines the rules by which Effect implements the primitives of the streams, the
sequences, the sums, the computations, the streams in a monad, and the resumptions, by the modules
Stream, Result, Effect, and Channel of Effect.

## Implementation Notes

A stream and a sequence unfold by {lit}`Stream.unfold`, whose step gives an effect, so the step
returns its result under {lit}`Effect.succeed`, after
{lit}`Option.getOrUndefined` for a sequence, whose step gives an option where {lit}`Stream.unfold`
takes a value or {lit}`undefined`. When the step is a lambda, its return expression absorbs the
output map. A pair of simple projections can then supply the two fields directly, following the
stream-fusion principle of {cite "coutts2007stream"}[Section 2].

The accumulating map and the scan of a stream take the stream first, their state lazily by a
capture-free thunk {lit}`() => state`, and a step of both parameters at once. The accumulating map
of Effect gives the next state before the list of the outputs, so the step of the theory composes
with a closed adapter, {lit}`([output, next]) => [next, [output]] as const`. Upon a stream that
ends, both are assumed to give the prefix that the theory states upon every stream that opens
with the elements of the stream, {lit}`Stream'.take_mapAccum_append` and
{lit}`Stream'.take_scanl_append`, and to end after it, which no vector checks.

The first element and the rest of a sequence have no rule, as a stream of Effect gives them only by
an effect, and the equation of a sequence takes the default of the option of its step instead.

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
-/

@[expose] public section

namespace Translator.Effect

namespace Template

/-- The symbol of a member of a module of Effect. -/
abbrev effect (module name : String) : TypeScript.Template := .symbol (.effect module name)
/-- The call of a member of a module of Effect. -/
abbrev call (module name : String) (arguments : List TypeScript.Template) :
    TypeScript.Template :=
  .call (effect module name) arguments
/-- The closed adapter that puts the next state of a step before the list of its output. -/
abbrev swapPair : TypeScript.Expression :=
  .arrow [] [.mk (.array [.identifier "output", .identifier "next"]) none] .inline none
    (.expression (.asConst (.array [.identifier "next", .array [.identifier "output"]])))
/-- Maps the result of a step inside the step, retaining ordinary composition for a named
function. -/
abbrev stepMap (result : TypeScript.Template) (tail : List TypeScript.Template) :
    TypeScript.Template :=
  .mapReturn (.argument 0) result (call "Function" "flow" (.argument 0 :: tail))

/-- Rearranges the two components of a literal transition directly. -/
abbrev outputs : TypeScript.Template :=
  .openPair (.argument 0) (.asConst (.array [.argument 1, .array [.argument 0]]))
    (call "Function" "pipe" [.argument 0, .closed swapPair])
/-- Fuses a mapped step inside the callback of an existing {lit}`Effect.map`. -/
abbrev effectMap (result adapter : TypeScript.Template) : TypeScript.Template :=
  .mapCallback (.effect "Effect" "map") (.argument 0) (stepMap result [adapter])
    (call "Effect" "map" [.argument 0, adapter])

/-- The channel of the pages of a stream that a step composed with functions gives. -/
abbrev paginate (result : TypeScript.Template) (tail : List TypeScript.Template) :
    TypeScript.Template :=
  call "Channel" "flattenTake" [call "Channel" "flattenArray" [call "Stream" "toChannel"
    [call "Stream" "paginate" [.argument 1, stepMap result tail]]]]

end Template

open Template

/-- Gives the rule by which Effect implements a primitive of the streams, the sequences, the sums,
the computations, and the resumptions, and a rule given otherwise. -/
def streamRule (otherwise : Target.Rule) : Core.Primitive → Target.Rule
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
  | .streamUnfold => .implemented
      (call "Stream" "unfold"
        [.argument 1, stepMap (call "Effect" "succeed" [.argument 0]) [effect "Effect" "succeed"]])
      (.assumption "`Stream.unfold(s, Function.flow(f, Effect.succeed))` gives the first \
        components of the pairs that `f` gives from `s` on, each from the second component of the \
        pair before")
  | .sequenceUnfold => .implemented
      (call "Stream" "unfold" [.argument 1, stepMap
        (call "Effect" "succeed" [call "Option" "getOrUndefined" [.argument 0]])
        [effect "Option" "getOrUndefined", effect "Effect" "succeed"]])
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
        [.argument 2, .thunk (.argument 1), stepMap outputs [.closed swapPair]])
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
      (call "Stream" "unfold" [.argument 1, stepMap
        (effectMap (call "Option" "getOrUndefined" [.argument 0])
          (effect "Option" "getOrUndefined"))
        [call "Effect" "map" [effect "Option" "getOrUndefined"]]])
      (.assumption "`Stream.unfold(s, Function.flow(f, Effect.map(Option.getOrUndefined)))` gives \
        the first components of the pairs that the effects of `f` give from `s` on, each from the \
        second component of the pair before, running an effect of `f` for every element in \
        order, ends where an effect gives none, and fails where an effect fails")
  | .monadicStreamMapAccum => .implemented
      (call "Stream" "mapAccumEffect" [.argument 2, .thunk (.argument 1),
        stepMap (effectMap outputs (.closed swapPair)) [call "Effect" "map" [.closed swapPair]]])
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
  | .monadicStreamMap => .implemented (call "Stream" "map" [.argument 1, .argument 0])
      (.assumption "`Stream.map(s, f)` gives `f` of every element of the stream of effects `s`, \
        in order, and fails where `s` fails")
  | .resumptionUnfold => .implemented (paginate
      (call "Effect" "succeed" [call "Function" "pipe" [.argument 0, .closed pageOf]])
      [.closed pageOf, effect "Effect" "succeed"])
      (.assumption "`Channel.flattenTake(Channel.flattenArray(Stream.toChannel(Stream.paginate(s, \
        Function.flow(f, (step) => [[Result.match(step, { onFailure: Exit.succeed, onSuccess: \
        (pair) => Array.of(pair[0]) })], Option.map(Result.getSuccess(step), (pair) => pair[1])] \
        as const, Effect.succeed)))))` emits the first components of the pairs that `f` gives \
        from `s` on, each from the second component of the pair before, one for every pull, and \
        ends with the failure of the result that `f` gives where it gives one")
  | .monadicResumptionUnfold => .implemented (paginate
      (effectMap (call "Function" "pipe" [.argument 0, .closed pageOf]) (.closed pageOf))
      [call "Effect" "map" [.closed pageOf]])
      (.assumption "`Channel.flattenTake(Channel.flattenArray(Stream.toChannel(Stream.paginate(s, \
        Function.flow(f, Effect.map((step) => [[Result.match(step, { onFailure: Exit.succeed, \
        onSuccess: (pair) => Array.of(pair[0]) })], Option.map(Result.getSuccess(step), (pair) => \
        pair[1])] as const))))))` emits the first components of the pairs that the effects of `f` \
        give from `s` on, each from the second component of the pair before, running an effect \
        of `f` for every pull in order, ends with the failure of the result that an effect gives \
        where it gives one, without a further effect, and fails where an effect fails")
  | .monadMap₂ => .implemented
      (call "Effect" "zipWith" [.argument 1, .argument 2, .argument 0])
      (.assumption "`Effect.zipWith(a, b, f)` runs `a` and then `b`, gives `f` of their values, \
        and fails with the first failure")
  | .resumptionOutputs | .monadicResumptionOutputs => .implemented
      (call "Stream" "fromChannel" [.argument 0])
      (.assumption "`Stream.fromChannel(c)` gives the outputs of the channel `c`, in order, and \
        ends where `c` ends, without its result")
  | _ => otherwise
where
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

module

meta import Lean.Meta.Basic
meta import Translator.Fresh
meta import Translator.Target.Effect.Term
meta import TypeScript.Print

/-!
# Term

The module defines the checks of the expressions of Effect that the terms of the core take: a
variable that the test draws reads its value from its data, and a parameter of a function of the
same name shadows it, the data by its name, a record and a tuple of a pair, the component of each,
the call of a function and the construction of a structure of the package after the namespace of its
module, the call of a function without parameters with none, the one value of the type of one value
as {lit}`undefined`, a morphism applied to an argument, and the rules of the primitives, the prefix
of a stream after its first element, the negation of the greatest integer that a number holds, and
the element of an array by its index (falling back to the greatest natural number that a number
holds where it has none) among them, and the functions and bindings of a body: the
structure of a stream coalgebra whose function binds its step, a parameter that takes a pair apart
as an array with its type and as an object with a field renamed, a function of the one value of the
type of one value, a block of constants, a parameter and a constant that shadow a variable that the
test draws, a binding in an argument whose constant comes before the call, a choice of which a
branch binds a value as the choice of two blocks, in an element as well, a default of an option
that binds a value inside the function that defers it, and the call of a function
with the one value of the type of one value as a call without arguments and the type of such a
function as a function type without parameters, while a pattern that takes the one value of the
type of one value as a component, a binding alone in the place of an expression, and an integer
and a natural number beyond $`2^{53} - 1` refuse with the reason.

## Implementation Notes

The checks compare the printed expressions with the text that the translator writes by
{lit}`#guard_msgs` on {lit}`#eval`, as {lit}`#guard` emits no message on success, which the linter
{option}`linter.hashCommand` of Mathlib refuses.
-/

open Translator Translator.Effect

/--
info: Stream.map(Stream.fromIterable(value), (value) => value.tone)
Organ.play(organ, keys[0], { tone: x, next: y })
Point.make({ first: ([x, y] as const)[1] })
Stream.prepend(Stream.drop(Stream.fromIterable(value), 1), [step(key)])
Rational.fromBigInt(3n)
[undefined, Organ.silent()] as const
0 - 9007199254740991
xs[i] ?? 9007199254740991
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let context : TermContext :=
    { theory := `Fixture, readers := [("value", .call (.symbol (.effect "Stream" "fromIterable"))
        [.identifier "value"])] }
  let organ : Core.Reference :=
    { declaration := `Organ.play, module := `Fixture.Organ, words := ["play"] }
  let point : Core.Reference :=
    { declaration := `Point, module := `Fixture.Point, words := ["Point"], takesModuleName := true }
  let terms : List Core.Term :=
    [.primitive .streamMap
        [.lambda [⟨.name "value", none⟩] (.field (.bound "value") "tone"), .bound "value"],
      .global organ
        [.bound "organ", .element (.sample "keys") 0, .pair (some ("tone", "next")) (.bound "x")
          (.bound "y")],
      .construct point none [("first", .element (.pair none (.bound "x") (.bound "y")) 1)],
      .primitive .streamCons
        [.call (.bound "step") [.bound "key"], .primitive .streamTail [.bound "value"]],
      .primitive .rationalLiteral [.natural 3],
      .pair none .unit (.call (.global
        { declaration := `Organ.silent, module := `Fixture.Organ, words := ["silent"] } []) []),
      .primitive .integerNegate [.numeral .integer 9007199254740991 0],
      .primitive .arrayGet [.bound "xs", .bound "i", .number 9007199254740991]]
  match terms.mapM (lowerTerm context) with
  | .ok lowered => IO.print ("\n".intercalate (lowered.map (·.print)))
  | .error refusal => Lean.throwError refusal.render

/--
info: StreamCoalgebra.make({ structure: (state) => {
const step = coalgebra.structure(state);
return { output: f(step.output), next: step.next };
} })
([value, rest]: readonly [Rational.Rational, Rational.Rational]) => ({ output: value, next: rest })
({ output, next: state }) => state
() => Stream.fromIterable(value)
(value) => {
const first = value;
const second = first;
return second;
}
(x) => {
const value = x;
return f(value);
}
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let context : TermContext :=
    { theory := `Fixture, readers := [("value", .call (.symbol (.effect "Stream" "fromIterable"))
        [.identifier "value"])] }
  let streamCoalgebra : Core.Reference := {
    declaration := `StreamCoalgebra
    module := `Fixture.StreamCoalgebra
    words := ["StreamCoalgebra"]
    takesModuleName := true }
  let terms : List Core.Term :=
    [.construct streamCoalgebra none [("structure",
        .lambda [⟨.name "state", none⟩]
          (.bind "step" (.call (.field (.bound "coalgebra") "structure") [.bound "state"])
            (.pair (some ("output", "next"))
              (.call (.bound "f") [.field (.bound "step") "output"])
              (.field (.bound "step") "next"))))],
      .lambda
        [⟨.pair none (.name "value") (.name "rest"),
          some (.product none [.mk "fst" .rational, .mk "snd" .rational])⟩]
        (.pair (some ("output", "next")) (.bound "value") (.bound "rest")),
      .lambda [⟨.pair (some ("output", "next")) (.name "output") (.name "state"), none⟩]
        (.bound "state"),
      .lambda [⟨.unit, none⟩] (.bound "value"),
      .lambda [⟨.name "value", none⟩]
        (.bind "first" (.bound "value") (.bind "second" (.bound "first") (.bound "second"))),
      .lambda [⟨.name "x", none⟩]
        (.call (.bound "f") [.bind "value" (.bound "x") (.bound "value")])]
  match terms.mapM (lowerTerm context) with
  | .ok lowered => IO.print ("\n".intercalate (lowered.map (·.print)))
  | .error refusal => Lean.throwError refusal.render

/--
error: The rule of the target for `sequenceDestruct` names an argument that the application of the primitive does not give.
---
error: A pattern has no parameter in TypeScript, as it takes the one value of the type of one value as a component of a pair, which a parameter binds to no name.
---
error: A term has no expression in TypeScript, as it binds a value or chooses between blocks where its place takes an expression alone.
---
error: The integer `9007199254740992` has no literal in TypeScript, as it lies beyond 2^53 - 1, where a number of JavaScript no longer holds every integer.
---
error: The integer `9007199254740992` has no literal in TypeScript, as it lies beyond 2^53 - 1, where a number of JavaScript no longer holds every integer.
---
error: The integer `1` has no literal in TypeScript, as it lies beyond 2^53 - 1, where a number of JavaScript no longer holds every integer.
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  [Core.Term.primitive .sequenceDestruct [],
      .lambda [⟨.pair none .unit (.name "next"), none⟩] (.bound "next"),
      .bind "value" (.number 1) (.bound "value"),
      .numeral .integer 9007199254740992 0, .number 9007199254740992,
      .numeral .integer 1 16].forM fun term ↦
    match lowerTerm { theory := `Fixture, readers := [] } term with
    | .ok _ => pure ()
    | .error refusal => Lean.logError refusal.render

/--
info: (left, right) => combine(left, right)
(left, right) => ({ first: left, second: right })
(flag, [first, second], fallback) => {
const picked = flag ? first : fallback;
return picked;
}
(value, other) => combine(value, other)
Option.zipWith(left, right, combine)
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let context : TermContext :=
    { theory := `Fixture, readers := [("value", .call (.symbol (.effect "Stream" "fromIterable"))
        [.identifier "value"])] }
  let terms : List Core.Term :=
    [.lambda [⟨.name "left", none⟩, ⟨.name "right", none⟩]
        (.call (.bound "combine") [.bound "left", .bound "right"]),
      .lambda [⟨.name "left", none⟩, ⟨.name "right", none⟩]
        (.pair (some ("first", "second")) (.bound "left") (.bound "right")),
      .lambda [⟨.name "flag", none⟩, ⟨.pair none (.name "first") (.name "second"), none⟩,
          ⟨.name "fallback", none⟩]
        (.bind "picked"
          (.primitive .booleanCond [.bound "flag", .bound "first", .bound "fallback"])
          (.bound "picked")),
      .lambda [⟨.name "value", none⟩, ⟨.name "other", none⟩]
        (.call (.bound "combine") [.bound "value", .bound "other"]),
      .primitive .optionMap₂ [.bound "combine", .bound "left", .bound "right"]]
  match terms.mapM (lowerTerm context) with
  | .ok lowered => IO.print ("\n".intercalate (lowered.map (·.print)))
  | .error refusal => Lean.throwError refusal.render

/--
error: A function or a binding has no body in TypeScript, as it binds a name that strict-mode JavaScript refuses there, a reserved word, `undefined`, `arguments`, `eval`, or `__proto__`, or a name that the function binds more than once or keeps for itself.
---
error: A pattern has no parameter in TypeScript, as it takes the one value of the type of one value as a component of a pair, which a parameter binds to no name.
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  [Core.Term.lambda [⟨.name "left", none⟩, ⟨.name "undefined", none⟩] (.bound "left"),
      .lambda [⟨.unit, none⟩, ⟨.name "right", none⟩] (.bound "right")].forM fun term ↦
    match lowerTerm { theory := `Fixture, readers := [] } term with
    | .ok _ => pure ()
    | .error refusal => Lean.logError refusal.render

/--
info: (flag) => {
if (flag) {
const value = 1;
return value;
} else {
return 2;
}
}
(flag) => {
if (flag) {
const value = 1;
return [value];
} else {
return [2];
}
}
(option) => Option.getOrElse(option, () => (() => {
const value = 1;
return value;
})())
(option) => {
const picked = option;
return Option.getOrElse(picked, () => 2);
}
() => {
const x = 1;
const x_1 = 2;
return [x, x_1] as const;
}
thunk()
Organ.silent()
() => number
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let context : TermContext := { theory := `Fixture, readers := [] }
  let choice : Core.Term :=
    .primitive .booleanCond [.bound "flag", .bind "value" (.number 1) (.bound "value"), .number 2]
  let siblingBind : Core.Term :=
    .pair none (.bind "x" (.number 1) (.bound "x")) (.bind "x" (.number 2) (.bound "x"))
  let silent : Core.Reference :=
    { declaration := `Organ.silent, module := `Fixture.Organ, words := ["silent"] }
  let terms : List Core.Term :=
    [.lambda [⟨.name "flag", none⟩] choice, .lambda [⟨.name "flag", none⟩] (.array [choice]),
      .lambda [⟨.name "option", none⟩]
        (.primitive .optionGetD [.bound "option", .bind "value" (.number 1) (.bound "value")]),
      .lambda [⟨.name "option", none⟩]
        (.primitive .optionGetD [.bind "picked" (.bound "option") (.bound "picked"), .number 2]),
      .lambda [⟨.unit, none⟩] (siblingBind.freshen [] []),
      .call (.bound "thunk") [.unit], .global silent [.unit]]
  match terms.mapM (lowerTerm context) with
  | .ok lowered => IO.println ("\n".intercalate (lowered.map (·.print)))
  | .error refusal => Lean.throwError refusal.render
  let typeContext : Context := { theory := `Fixture, mainModule := `Fixture, channels := false }
  IO.println (lowerType typeContext (.function [] [.mk "a" .unit] .natural)).print

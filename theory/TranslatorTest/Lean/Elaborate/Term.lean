module

public meta import Translation.Rule
public meta import Translator.Lean.Elaborate.Term
public meta import Translator.Lean.Reify
public meta import Translator.Lean.Reify.Term
public meta import Translator.Target.Effect.Term
public meta import TypeScript.Print
import Binding.Effect.Simulation.Coalgebra
import Binding.Effect.Simulation.Coalgebra.MealyMachine
import Binding.Effect.Simulation.Coalgebra.StreamCoalgebra
import Binding.Effect.Simulation.Functor
import Binding.Effect.Simulation.Functor.BinaryProductFunctor
import Binding.Effect.Simulation.Functor.EffectFunctor
import Binding.Effect.Simulation.Functor.ExponentFunctor
import Translation.Rules
import all Falkara.Simulation.Coalgebra
import all Falkara.Simulation.Coalgebra.StreamCoalgebra
import all TranslatorTest.Fixture.Point

/-!
# Term

The module defines the checks of the translation of term trees into the core: a pair as a record
where its type names its fields, a component of a tuple by its index, the first element of a stream
that the test draws as the first element of its data, the map of a stream by a component of a pair
as a function of {lit}`value`, a function of the theory on its explicit arguments, a function of the
theory without parameters as its call with no arguments, a function whose place takes several
parameters at once as a positional function, and a function that a primitive takes as a function of
one parameter, while a zip by a function other than the pair constructor, the first element of a
stream that the test does not draw, a primitive that the target does not implement, and a constant
of which nothing tells refuse with the reason. The body of the map of the outputs of a stream
coalgebra translates into the construction of a stream coalgebra by the function of its state that
maps the step of the coalgebra in its monad by the function that gives the record of the mapped
output and the next state. A choice by a decided proposition, one whose branches take its proof and
never use it, and a match on a natural number by literals and a pattern that takes every other
number, of a local or of a sum, translate into the choice by a boolean, which Effect writes as a
condition, the match as a chain of conditions on the equality of the number to every literal, while
a choice whose branch uses the proof refuses with the reason.

## Implementation Notes

The checks compare the translations with their expected values by {lit}`#guard_msgs` on
{lit}`#eval`, as {lit}`#guard` emits no message on success, which the linter
{option}`linter.hashCommand` of Mathlib refuses.
-/

public section

open Translator Translator.Lean

/-- The rules that the checks translate by, as the list of the rules of the translator gives
them. -/
meta def termRules : List Falkara.Translation.Rule :=
  [{ constant := `Prod.mk, arity := 4, domain := .every, action := .structural .pair },
    { constant := `Prod.fst, arity := 3, domain := .every, action := .structural .first },
    { constant := `Stream'.head, arity := 2, domain := .every, action := .structural .head },
    { constant := `Stream'.map, arity := 4, domain := .every, action := .primitive .streamMap },
    { constant := `Stream'.zip, arity := 6, domain := .every, action := .primitive .streamZip },
    { constant := `Stream'.Seq.destruct, arity := 2, domain := .every,
      action := .primitive .sequenceDestruct }]

/-- The context that the checks translate in, with one stream that the test draws. -/
meta def termContext : Elaborate.TermContext := {
  rules := termRules
  streams := ["keys"]
  unavailable := fun
    | .sequenceDestruct => some "a sequence has no first element in a test"
    | _ => none }

/-- Gives the tree of an argument, explicit or not, at a placeholder source. -/
meta def argumentOf (explicit : Bool) (tree : TermTree) : TermArgument :=
  .mk tree explicit

/-- Gives the tree of a local at a source of its name. -/
meta def localOf (name : String) : TermTree :=
  .bound name (.const (.mkSimple name) [])

/--
info: Except.ok [Translator.Core.Term.pair
   (some ("tone", "next"))
   (Translator.Core.Term.bound "x")
   (Translator.Core.Term.bound "y"),
 Translator.Core.Term.element (Translator.Core.Term.bound "pair") 0,
 Translator.Core.Term.element (Translator.Core.Term.sample "keys") 0,
 Translator.Core.Term.primitive
   (Translator.Core.Primitive.streamMap)
   [Translator.Core.Term.lambda
      [{ pattern := Translator.Core.Pattern.name "value", type := none }]
      (Translator.Core.Term.element (Translator.Core.Term.bound "value") 0)
      none,
    Translator.Core.Term.bound "keys"],
 Translator.Core.Term.global
   { declaration := `play, module := `Organ, words := ["play"], takesModuleName := false }
   [Translator.Core.Term.bound "organ"],
 Translator.Core.Term.call
   (Translator.Core.Term.global
     { declaration := `silent, module := `Organ, words := ["silent"], takesModuleName := false }
     [])
   []]
-/
#guard_msgs in
#eval [TermTree.apply `Prod.mk .plain
      [argumentOf false (localOf "A"), argumentOf false (localOf "B"),
        argumentOf true (localOf "x"), argumentOf true (localOf "y")]
      (some [(`fst, "tone"), (`snd, "next")]) (.const `pair []),
    .apply `Prod.fst .plain
      [argumentOf false (localOf "A"), argumentOf false (localOf "B"),
        argumentOf true (localOf "pair")]
      none (.const `first []),
    .apply `Stream'.head .plain [argumentOf false (localOf "A"), argumentOf true (localOf "keys")]
      none (.const `head []),
    .apply `Stream'.map .plain
      [argumentOf false (localOf "A"), argumentOf false (localOf "B"),
        argumentOf true (.apply `Prod.fst .plain
          [argumentOf false (localOf "A"), argumentOf false (localOf "B")] none (.const `fst [])),
        argumentOf true (localOf "keys")]
      none (.const `map []),
    .apply `play (.function { declaration := `play, module := `Organ, words := ["play"] } false)
      [argumentOf false (localOf "A"), argumentOf true (localOf "organ")] none (.const `play []),
    .apply `silent
      (.function { declaration := `silent, module := `Organ, words := ["silent"] } true)
      [argumentOf false (localOf "A")] none (.const `silent [])
  ].mapM (TermTree.toTerm termContext 16) |>.mapError fun _ ↦ "refused"

/--
error: `zip` has no expression in a test of TypeScript, as a test zips two streams into pairs alone and `choose` is no `Prod.mk`.
---
error: `head` has no expression in a test of TypeScript, as the first element of a stream that the test does not draw takes an effect.
---
error: `destruct` has no expression in a test of TypeScript, as a sequence has no first element in a test.
---
error: `unknown` has no expression in a test of TypeScript.
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let trees := [TermTree.apply `Stream'.zip .plain
      [argumentOf false (localOf "A"), argumentOf false (localOf "B"),
        argumentOf false (localOf "C"), argumentOf true (localOf "choose"),
        argumentOf true (localOf "keys"), argumentOf true (localOf "keys")]
      none (.const `zip []),
    .apply `Stream'.head .plain [argumentOf false (localOf "A"), argumentOf true (localOf "rests")]
      none (.const `head []),
    .apply `Stream'.Seq.destruct .plain
      [argumentOf false (localOf "A"), argumentOf true (localOf "rests")] none
      (.const `destruct []),
    .apply `unknown .plain [argumentOf true (localOf "x")] none (.const `unknown [])]
  trees.forM fun tree ↦
    match tree.toTerm termContext 16 with
    | .ok _ => pure ()
    | .error refusal => Lean.logError refusal.render

/-- info: true -/
#guard_msgs in
#eval show Lean.MetaM Bool from do
  let information ← Lean.getConstInfo ``Falkara.Simulation.StreamCoalgebra.mapOutput
  let some value := information.value? | return false
  Lean.Meta.lambdaTelescope value fun parameters body ↦ do
    let rules ← rulesOf
    let tree ← reifyTerm rules `Falkara.Simulation (fuelOf body)
      (some (← Lean.Meta.instantiateForall information.type parameters)) body
    let streamCoalgebra : Core.Reference := {
      declaration := `Falkara.Simulation.StreamCoalgebra
      module := `Falkara.Simulation.Coalgebra.StreamCoalgebra
      words := ["StreamCoalgebra"]
      takesModuleName := true }
    match tree.toTerm { rules, streams := [], unavailable := fun _ ↦ none } (fuelOf body) with
    | .ok term =>
      return term == .construct streamCoalgebra none [("structure",
        .morphism (.lambda [⟨.name "state", none⟩]
          (.primitive .monadMap
            [.lambda [⟨.name "step", none⟩]
              (.pair (some ("output", "next"))
                (.call (.bound "f") [.field (.bound "step") "output"])
                (.field (.bound "step") "next")),
              .applyMorphism (.field (.bound "coalgebra") "structure") (.bound "state")])))]
    | .error refusal => Lean.throwError refusal.render

/-- A helper that applies a two-argument callback through a higher-order parameter. -/
private def higherOrderExample (fold : (init : Nat) → (step : (acc : Nat) → (item : Nat) → Nat) →
    Nat) (combine : (left : Nat) → (right : Nat) → Nat) : Nat :=
  fold 0 (fun acc item ↦ combine acc item)

/-- A helper whose conditional branches expect a two-argument positional function. -/
private def conditionalPositionalExample (flag : Bool) : (left : Nat) → (right : Nat) → Nat :=
  bif flag then (fun left _right ↦ left) else (fun _left right ↦ right)

/-- A helper whose map takes a function of one parameter that gives a two-argument positional
function. -/
private def mappedPositionalExample (value : Option Nat) : Option (Nat → Nat → Nat) :=
  value.map fun offset left _right ↦ cond (decide (offset ≤ left)) left offset

/-- A type alias for a binary function on natural numbers. -/
private abbrev BinNat := Nat → Nat → Nat

/-- A helper passing a named positional variable directly to {name}`Option.map₂`. -/
private def namedCallbackExample (combine : BinNat) (left right : Option Nat) : Option Nat :=
  Option.map₂ combine left right

/-- A helper that partially applies a positional local and over-applies a conditional. -/
private def partialAndOverAppliedExample (flag : Bool) (left right : BinNat) (x y : Nat) :
    (Nat → Nat) × Nat :=
  (left x, (bif flag then left else right) x y)

/-- A helper whose polymorphic higher-order function instantiates its result to a binary
function. -/
private def applyTo {α β : Type} (f : α → β) (x : α) : β := f x

/-- A helper calling a polymorphic higher-order function with a binary-returning lambda. -/
private def polymorphicHofExample (x : Nat) : Nat → Nat → Nat :=
  applyTo (fun a b c ↦ cond (decide (a ≤ b)) b c) x

/-- A helper returning a two-argument function with an eta-short lambda. -/
private def etaShortExample (combine : BinNat) : Nat → Nat → Nat :=
  fun a ↦ combine a

/-- A helper passing an unapplied exported function as a callback. -/
private def unappliedExportedExample (coordinate : Option Geometry.Coordinate) :
    Option (Option Geometry.Point) :=
  coordinate.map Geometry.pointAt

/-- A helper passing an under-applied primitive rule as a callback. -/
private def underAppliedPrimitiveExample (flag : Option Bool) : Option Bool :=
  flag.map Bool.not

/-- A helper destructuring a pair in a non-final and a final positional parameter. -/
private def pairPositionalExample :
    Bool → Nat × Nat → Nat → Bool × (Nat × Nat → Nat) :=
  fun flag (first, second) fallback ↦
    (flag, fun (left, right) ↦ cond flag (cond (decide (first ≤ left)) second right) fallback)

/-- A helper destructuring a pair in the final parameter of a multi-argument lambda. -/
private def trailingPairPositionalExample : Bool → Nat × Nat → Nat :=
  fun flag (first, second) ↦ cond flag first second

/-- info: [true, true, true, true, true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval show Lean.MetaM (List Bool) from do
  let rules ← rulesOf
  let check := fun (name : Lean.Name) (arity : Nat) (expectedTerm : Core.Term) ↦ do
    let information ← Lean.getConstInfo name
    let some value := information.value? | return false
    Lean.Meta.lambdaBoundedTelescope value arity fun parameters body ↦ do
      let expected ← Lean.Meta.instantiateForall information.type parameters
      let tree ← reifyTerm rules `TranslatorTest (fuelOf body) (some expected) body
      match tree.toTerm { rules, streams := [], unavailable := fun _ ↦ none } (fuelOf body) with
      | .ok term => return term == expectedTerm
      | .error refusal => Lean.throwError refusal.render
  let first ← check ``higherOrderExample 2
    (.call (.bound "fold")
      [.number 0,
        .lambda [⟨.name "acc", none⟩, ⟨.name "item", none⟩]
          (.call (.bound "combine") [.bound "acc", .bound "item"])])
  let second ← check ``conditionalPositionalExample 1
    (.primitive .booleanCond
      [.bound "flag",
        .lambda [⟨.name "left", none⟩, ⟨.name "_right", none⟩] (.bound "left"),
        .lambda [⟨.name "_left", none⟩, ⟨.name "right", none⟩] (.bound "right")])
  let third ← check ``mappedPositionalExample 1
    (.primitive .optionMap
      [.lambda [⟨.name "offset", none⟩]
        (.lambda [⟨.name "left", none⟩, ⟨.name "_right", none⟩]
          (.primitive .booleanCond
            [.primitive .naturalLessEqual [.bound "offset", .bound "left"], .bound "left",
              .bound "offset"])),
        .bound "value"])
  let fourth ← check ``namedCallbackExample 3
    (.primitive .optionMap₂ [.bound "combine", .bound "left", .bound "right"])
  let fifth ← check ``partialAndOverAppliedExample 5
    (.pair none
      (.lambda [⟨.name "argument", none⟩] (.call (.bound "left") [.bound "x", .bound "argument"]))
      (.call (.primitive .booleanCond [.bound "flag", .bound "left", .bound "right"])
        [.bound "x", .bound "y"]))
  let sixth : Bool ← do
    let information ← Lean.getConstInfo ``polymorphicHofExample
    let some value := information.value? | pure false
    Lean.Meta.lambdaBoundedTelescope value 1 fun parameters body ↦ do
      let expected ← Lean.Meta.instantiateForall information.type parameters
      let tree ← reifyTerm rules `TranslatorTest (fuelOf body) (some expected) body
      match tree with
      | .apply _ _ args _ _ =>
        match args[2]? with
        | some (.mk (.lambda [_] (.lambda [_, _] _ _ _) _ _) _) =>
          pure true
        | _ => pure false
      | _ => pure false
  let seventh ← check ``etaShortExample 1
    (.lambda [⟨.name "a", none⟩, ⟨.name "argument", none⟩]
      (.call (.bound "combine") [.bound "a", .bound "argument"]))
  let pointAtRef ← declarationReferenceOf `TranslatorTest ``Geometry.pointAt
  let eighth ← check ``unappliedExportedExample 1
    (.primitive .optionMap [.global pointAtRef [], .bound "coordinate"])
  let ninth ← check ``underAppliedPrimitiveExample 1
    (.primitive .optionMap
      [.lambda [⟨.name "x", none⟩] (.primitive .booleanNot [.bound "x"]), .bound "flag"])
  let tenth ← check ``pairPositionalExample 0
    (.lambda [⟨.name "flag", none⟩, ⟨.pair none (.name "first") (.name "second"), none⟩,
        ⟨.name "fallback", none⟩]
      (.pair none (.bound "flag")
        (.lambda [⟨.pair none (.name "left") (.name "right"), none⟩]
          (.primitive .booleanCond
            [.bound "flag",
              .primitive .booleanCond
                [.primitive .naturalLessEqual [.bound "first", .bound "left"],
                  .bound "second", .bound "right"],
              .bound "fallback"]))))
  let eleventh ← check ``trailingPairPositionalExample 0
    (.lambda [⟨.name "flag", none⟩, ⟨.pair none (.name "first") (.name "second"), none⟩]
      (.primitive .booleanCond [.bound "flag", .bound "first", .bound "second"]))
  let twelfth :=
    match Core.Term.atIdentity `unitBind 16
        (.primitive .monadBind
          [.bound "action", .lambda [⟨.unit, none⟩] (.bound "result")]) with
    | .ok (.bound "result") => true
    | _ => false
  return [first, second, third, fourth, fifth, sixth, seventh, eighth, ninth, tenth, eleventh,
    twelfth]

/-- A helper that chooses between the two differences of two natural numbers by their order. -/
private def choiceByProposition (a b : Nat) : Nat :=
  if a < b then b - a else a - b

/-- A helper that chooses the greater of two natural numbers by branches that take the proof of
their order and never use it. -/
private def choiceByProof (a b : Nat) : Nat :=
  if _ordered : a ≤ b then b else a

/-- A helper that matches a natural number by the literals 0 and 1 and a pattern that takes every
other number. -/
private def choiceByLiterals (n : Nat) : Nat :=
  match n with
  | 0 => 7
  | 1 => 8
  | other => other + 1

/-- A helper that matches the sum of two natural numbers by the literal 0 and a pattern that takes
every other number. -/
private def choiceBySum (a b : Nat) : Nat :=
  match a + b with
  | 0 => 1
  | total => total * 2

/-- A helper that matches the sum of two natural numbers by the literal 0 and a wildcard pattern. -/
private def choiceByWildcard (a b : Nat) : Nat :=
  match a + b with
  | 0 => 1
  | _ => 2

/-- A helper whose dependent choice returns a function applied to an argument, with no expected
type on the choice itself. -/
private def choiceByDependentFunction (a b : Nat) : Nat :=
  (if _ordered : a < b then fun x ↦ x + 1 else fun x ↦ x + 2) a

/-- A helper that checks membership in a list of natural numbers. -/
private def naturalMembership (states : List Nat) (state : Nat) : Bool :=
  states.contains state

/-- A helper whose branch uses the proof of its condition. -/
private def choiceByUsedProof (values : List Nat) (index : Nat) : Nat :=
  if bounded : index < values.length then values[index] else 0

/--
info: (a, b) => a < b ? (a <= b ? b - a : 0) : (b <= a ? a - b : 0)
(a, b) => a <= b ? b : a
(n) => n === 0 ? 7 : (n === 1 ? 8 : n + 1)
(a, b) => {
const total = a + b;
return total === 0 ? 1 : total * 2;
}
(a, b) => {
const value = a + b;
return value === 0 ? 1 : 2;
}
(a, b) => (a < b ? ((x) => x + 1) : ((x) => x + 2))(a)
(states, state) => states.includes(state)
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let rules ← rulesOf
  let write := fun (name : Lean.Name) ↦ do
    let information ← Lean.getConstInfo name
    let some value := information.value? | Lean.throwError "no value"
    let tree ← reifyTerm rules `TranslatorTest (fuelOf value) (some information.type) value
    match tree.toTerm { rules, streams := [], unavailable := fun _ ↦ none } (fuelOf value) with
    | .ok term =>
      match Effect.lowerTerm { theory := `TranslatorTest, readers := [] } term with
      | .ok expression => IO.println expression.print
      | .error refusal => Lean.throwError refusal.render
    | .error refusal => Lean.throwError refusal.render
  [``choiceByProposition, ``choiceByProof, ``choiceByLiterals, ``choiceBySum, ``choiceByWildcard,
    ``choiceByDependentFunction, ``naturalMembership].forM write

/--
error: `if bounded : index < values.length then values[index]
else
  0` has no expression in TypeScript, as a branch of the choice uses the proof of its condition, which TypeScript holds no value of.
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let rules ← rulesOf
  let information ← Lean.getConstInfo ``choiceByUsedProof
  let some value := information.value? | Lean.throwError "no value"
  discard <| reifyTerm rules `TranslatorTest (fuelOf value) (some information.type) value

module

public meta import Translation.Rule
public meta import Translator.Lean.Term
public meta import Translator.Target.Effect.Term
public meta import TypeScript.Print
meta import Core.Term.Simplification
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

The module defines the checks of the single-pass translation of expressions of Lean into terms of
the core: the body of the map of outputs of a stream coalgebra, positional callbacks and
higher-order functions, partial and over-applied calls, eta-expansion of unapplied exports and
primitives, single- and multi-binder pair destructuring, unit-binder monad erasure, dependent
choices whose branches ignore or use their proofs, literal natural-number matches, and refusals on
real expressions of Lean.
-/

public section

open Translator Translator.Lean

/-- A helper that applies a two-argument callback through a higher-order parameter. -/
def higherOrderExample (fold : (init : Nat) → (step : (acc : Nat) → (item : Nat) → Nat) →
    Nat) (combine : (left : Nat) → (right : Nat) → Nat) : Nat :=
  fold 0 (fun acc item ↦ combine acc item)

/-- A helper whose conditional branches expect a two-argument positional function. -/
def conditionalPositionalExample (flag : Bool) : (left : Nat) → (right : Nat) → Nat :=
  bif flag then (fun left _right ↦ left) else (fun _left right ↦ right)

/-- A helper whose map takes a function of one parameter that gives a two-argument positional
function. -/
def mappedPositionalExample (value : Option Nat) : Option (Nat → Nat → Nat) :=
  value.map fun offset left _right ↦ cond (decide (offset ≤ left)) left offset

/-- A type alias for a binary function on natural numbers. -/
abbrev BinNat := Nat → Nat → Nat

/-- A helper passing a named positional variable directly to {name}`Option.map₂`. -/
def namedCallbackExample (combine : BinNat) (left right : Option Nat) : Option Nat :=
  Option.map₂ combine left right

/-- A helper that partially applies a positional local and over-applies a conditional. -/
def partialAndOverAppliedExample (flag : Bool) (left right : BinNat) (x y : Nat) :
    (Nat → Nat) × Nat :=
  (left x, (bif flag then left else right) x y)

/-- A helper calling a higher-order local with a three-argument lambda through a type alias. -/
def aliasArityExample (applyTo : (Nat → BinNat) → Nat → Nat) (x : Nat) : Nat :=
  applyTo (fun a b c ↦ cond (decide (a ≤ b)) b c) x

/-- A helper returning a two-argument function with an eta-short lambda. -/
def etaShortExample (combine : BinNat) : Nat → Nat → Nat :=
  fun a ↦ combine a

/-- A helper passing an unapplied exported function as a callback. -/
private def unappliedExportedExample (coordinate : Option Geometry.Coordinate) :
    Option (Option Geometry.Point) :=
  coordinate.map Geometry.pointAt

/-- A helper passing an under-applied primitive rule as a callback. -/
def underAppliedPrimitiveExample (flag : Option Bool) : Option Bool :=
  flag.map Bool.not

/-- A helper destructuring a pair in a non-final and a final positional parameter. -/
def pairPositionalExample :
    Bool → Nat × Nat → Nat → Bool × (Nat × Nat → Nat) :=
  fun flag (first, second) fallback ↦
    (flag, fun (left, right) ↦ cond flag (cond (decide (first ≤ left)) second right) fallback)

/-- A helper destructuring a pair in the final parameter of a multi-argument lambda. -/
def trailingPairPositionalExample : Bool → Nat × Nat → Nat :=
  fun flag (first, second) ↦ cond flag first second

/-- info: true -/
#guard_msgs in
#eval show Lean.MetaM Bool from do
  let information ← Lean.getConstInfo ``Falkara.Simulation.StreamCoalgebra.mapOutput
  let some value := information.value? | return false
  Lean.Meta.lambdaTelescope value fun parameters body ↦ do
    let rules ← rulesOf
    let ctx : TermContext :=
      { rules, packageNamespace := `Falkara.Simulation, unavailable := fun _ ↦ none }
    let term ← termOf ctx (fuelOf body)
      (some (← Lean.Meta.instantiateForall information.type parameters)) body
    let streamCoalgebra : Core.Reference := {
      declaration := `Falkara.Simulation.StreamCoalgebra
      module := `Falkara.Simulation.Coalgebra.StreamCoalgebra
      words := ["StreamCoalgebra"]
      takesModuleName := true }
    return term == .construct streamCoalgebra none [("structure",
      .morphism (.lambda [⟨.name "state", none⟩]
        (.primitive .monadMap
          [.lambda [⟨.name "step", none⟩]
            (.pair (some ("output", "next"))
              (.call (.bound "f") [.field (.bound "step") "output"])
              (.field (.bound "step") "next")),
            .applyMorphism (.field (.bound "coalgebra") "structure") (.bound "state")])))]

/-- info: [true, true, true, true, true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval show Lean.MetaM (List Bool) from do
  let rules ← rulesOf
  let ctx : TermContext :=
    { rules, packageNamespace := `TranslatorTest, unavailable := fun _ ↦ none }
  let check := fun (name : Lean.Name) (arity : Nat) (expectedTerm : Core.Term) ↦ do
    let information ← Lean.getConstInfo name
    let some value := information.value? | return false
    Lean.Meta.lambdaBoundedTelescope value arity fun parameters body ↦ do
      let expected ← Lean.Meta.instantiateForall information.type parameters
      let term ← termOf ctx (fuelOf body) (some expected) body
      return term == expectedTerm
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
  let sixth ← check ``aliasArityExample 2
    (.call (.bound "applyTo")
      [.lambda [⟨.name "a", none⟩, ⟨.name "b", none⟩, ⟨.name "c", none⟩]
        (.primitive .booleanCond
          [.primitive .naturalLessEqual [.bound "a", .bound "b"], .bound "b", .bound "c"]),
        .bound "x"])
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
    match Core.Term.atIdentity 16
        (.primitive .monadBind
          [.bound "action", .lambda [⟨.unit, none⟩] (.bound "result")]) with
    | some (.bound "result") => true
    | _ => false
  return [first, second, third, fourth, fifth, sixth, seventh, eighth, ninth, tenth, eleventh,
    twelfth]

/-- Matches a compound sum by literals and a wildcard, combining {lit}`if` and {lit}`dite` with
an unused proof. -/
private def choiceBySum (a b : Nat) : Nat :=
  match a + b with
  | 0 => if _ordered : a ≤ b then b else a
  | _ => 2

/-- A dependent choice returning a function applied to an argument, with no expected type on the
choice itself. -/
private def choiceByDependentFunction (a b : Nat) : Nat :=
  (if _ordered : a < b then fun x ↦ x + 1 else fun x ↦ x + 2) a

/-- A helper whose branch uses the proof of its condition. -/
private def choiceByUsedProof (values : List Nat) (index : Nat) : Nat :=
  if bounded : index < values.length then values[index] else 0

/--
info: (a, b) => {
const value = a + b;
return value === 0 ? (a <= b ? b : a) : 2;
}
(a, b) => (a < b ? ((x) => x + 1) : ((x) => x + 2))(a)
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let rules ← rulesOf
  let ctx : TermContext :=
    { rules, packageNamespace := `TranslatorTest, unavailable := fun _ ↦ none }
  let write := fun (name : Lean.Name) ↦ do
    let information ← Lean.getConstInfo name
    let some value := information.value? | Lean.throwError "no value"
    let term ← termOf ctx (fuelOf value) (some information.type) value
    match Effect.lowerTerm { theory := `TranslatorTest, readers := [] } term with
    | .ok expression => IO.println expression.print
    | .error refusal => Lean.throwError refusal.render
  [``choiceBySum, ``choiceByDependentFunction].forM write

/--
error: `if bounded : index < values.length then values[index]
else
  0` has no expression in TypeScript, as a branch of the choice uses the proof of its condition, which TypeScript holds no value of.
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let rules ← rulesOf
  let ctx : TermContext :=
    { rules, packageNamespace := `TranslatorTest, unavailable := fun _ ↦ none }
  let information ← Lean.getConstInfo ``choiceByUsedProof
  let some value := information.value? | Lean.throwError "no value"
  discard <| termOf ctx (fuelOf value) (some information.type) value

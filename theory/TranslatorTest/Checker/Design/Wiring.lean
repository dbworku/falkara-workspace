module

public import Checker.Design.Wiring.Trace

meta import all Checker.Design.Read
meta import all Checker.Design.Wiring

import all Checker.Design.Read
import all Checker.Design.Wiring
import all Checker.Design.Wiring.Trace

/-!
# Wiring

The module defines the checks of the compiler of a diagram of signals: the running sum by a
feedback, {lit}`Accumulator`, compiles into the feedback around the machine of one step, which pairs
the environment with the input of its leaf, runs the leaf beside the environment, and gives the
output and the value of the delay, from the state of the units, the leaf, and the initial value of
the delay, while a diagram without a delay compiles into the machine of one step alone. The compiler
refuses a box of an unknown primitive, a wire into an unknown port, an input port without a wire, a
diagram without an input or an output, a loop of wires through no delay, a type that no wire fixes,
a component of a value that is no pair, and a wire into a leaf that carries a type that the leaf
does not take, each with its reason. The compiler and the term of Lean reach no constant of the
elaborator of Lean or of its metaprograms.

## Implementation Notes

The checks compile with constants that stand for the types and the combinators of the theory, as the
compiler compares and builds terms of Lean without elaborating or reducing them, and print a product
of two types as {lit}`A × B` and a selection by the projections {lit}`.1` and {lit}`.2` of the
argument {lit}`x`.

The checks compare the results with their expected values by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of
Mathlib refuses.
-/

open Translator Translator.Wiring

/--
info: feedback (series (series (ofFunction (Rat × Rat) (x.1, x.2)) (box-4)) (ofFunction Rat (x, x)))
state: (((unit, box-4), unit), delay box-2)
input: Rat, output: Rat, inputs: box-1, delays: box-2 Rat
box-4
state: box-4
input: Rat, output: Rat, inputs: box-1, delays: none
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let rational := Lean.mkConst `Rat
  let product := Lean.mkConst `Prod
  let grammar : Grammar := {
    unit := .const `PUnit []
    unitValue := .const `PUnit.unit []
    product
    pair := .const `Prod.mk []
    first := .const `Prod.fst []
    second := .const `Prod.snd []
    zip := .const `Stream'.zip []
    identity := .const `identity []
    ofFunction := .const `ofFunction []
    series := .const `series []
    parallel := .const `parallel []
    feedback := .const `feedback []
    behavior := .const `behavior []
    rational
    natural := .const `natural []
    negate := .const `negate []
    fraction := .const `fraction []
    stream := .const `Stream' []
    cons := .const `Stream'.cons []
    constant := .const `Stream'.const []
    boolean := .const `Bool []
    booleanTrue := .const `Bool.true []
    booleanFalse := .const `Bool.false [] }
  let boxOf := fun (id primitive : String) ↦ ({ id, primitive, parameters := [] } : Design.Box)
  let wireOf := fun (source sourcePort target targetPort : String) ↦ ({
    «from» := { box := source, port := sourcePort }
    to := { box := target, port := targetPort } } : Design.Wire)
  let rec typeTextOf : Lean.Expr → String
    | .app (.app _ first) second => s!"({typeTextOf first} × {typeTextOf second})"
    | type => (type.constName?.getD .anonymous).toString
  let typeOf := fun (type : Lean.Expr) ↦
    let text := typeTextOf type
    if text.startsWith "(" then String.ofList ((text.toList.drop 1).dropLast) else text
  let rec selectionTextOf : Selection → String
    | .whole => "x"
    | .first of => s!"{selectionTextOf of}.1"
    | .second of => s!"{selectionTextOf of}.2"
    | .pair first second => s!"({selectionTextOf first}, {selectionTextOf second})"
    | .constant id => s!"constant {id}"
  let rec termTextOf : Term → String
    | .box id => id
    | .identity type => s!"identity {typeTextOf type}"
    | .ofFunction domain selection => s!"ofFunction {typeTextOf domain} {selectionTextOf selection}"
    | .series first second => s!"series ({termTextOf first}) ({termTextOf second})"
    | .parallel first second => s!"parallel ({termTextOf first}) ({termTextOf second})"
    | .feedback body => s!"feedback ({termTextOf body})"
  let rec stateTextOf : State → String
    | .unit => "unit"
    | .box id => id
    | .delay id => s!"delay {id}"
    | .pair first second => s!"({stateTextOf first}, {stateTextOf second})"
  let accumulator : Design := {
    name := "Accumulator"
    boxes := [boxOf "box-1" "Wiring.input", boxOf "box-2" "Wiring.delay",
      boxOf "box-3" "Wiring.pair", boxOf "box-4" "MealyMachine.ofFunction",
      boxOf "box-5" "Wiring.output"]
    wires := [wireOf "box-1" "signal" "box-3" "first", wireOf "box-2" "output" "box-3" "second",
      wireOf "box-3" "pair" "box-4" "input", wireOf "box-4" "output" "box-5" "signal",
      wireOf "box-4" "output" "box-2" "input"] }
  let running : Design := {
    name := "Running"
    boxes := [boxOf "box-1" "Wiring.input", boxOf "box-4" "MealyMachine.make",
      boxOf "box-5" "Wiring.output"]
    wires := [wireOf "box-1" "signal" "box-4" "input", wireOf "box-4" "output" "box-5" "signal"] }
  [(accumulator, Lean.mkApp2 product rational rational), (running, rational)].forM
    fun (design, input) ↦ do
      let leaves : Leaves := {
        machines := [("box-4", { input, output := rational, state := .const `PUnit [] })]
        inputs := [("box-1", rational)] }
      match compile grammar leaves design with
      | .ok compiled =>
        IO.println (termTextOf compiled.term)
        IO.println s!"state: {stateTextOf compiled.state}"
        let delays := compiled.delays.map fun (id, type) ↦ s!"{id} {typeOf type}"
        IO.println s!"input: {typeOf compiled.input}, output: {typeOf compiled.output}, \
          inputs: {", ".intercalate compiled.inputs}, \
          delays: {if delays.isEmpty then "none" else ", ".intercalate delays}"
      | .error _ => IO.println "refused"

/--
info: The primitive `Wiring.unknown` of `box-2` is no primitive of the theory.
`box-2` has no port `unknown`.
The input `signal` of `box-2` takes no wire.
The diagram has no input, so it gives no machine of its signals.
The diagram has no output, so it gives no machine of its signals.
The wires lead around a loop without a delay among `box-2`, `box-3`, `box-4`, `box-5`, so none of them has a value at a step before the others.
A type of `box-3` stays open, as neither its wires nor its parameters fix it: `output`
`box-2` takes a component of the value at `pair`, whose type `Rat` is no product.
The wire into `input` of `leaf` carries `Rat`, and the port takes `Rat × Rat`.
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let rational := Lean.mkConst `Rat
  let product := Lean.mkConst `Prod
  let grammar : Grammar := {
    unit := .const `PUnit []
    unitValue := .const `PUnit.unit []
    product
    pair := .const `Prod.mk []
    first := .const `Prod.fst []
    second := .const `Prod.snd []
    zip := .const `Stream'.zip []
    identity := .const `identity []
    ofFunction := .const `ofFunction []
    series := .const `series []
    parallel := .const `parallel []
    feedback := .const `feedback []
    behavior := .const `behavior []
    rational
    natural := .const `natural []
    negate := .const `negate []
    fraction := .const `fraction []
    stream := .const `Stream' []
    cons := .const `Stream'.cons []
    constant := .const `Stream'.const []
    boolean := .const `Bool []
    booleanTrue := .const `Bool.true []
    booleanFalse := .const `Bool.false [] }
  let leaf : Leaf :=
    { input := Lean.mkApp2 product rational rational, output := rational, state := rational }
  let leaves : Leaves := { machines := [("leaf", leaf)], inputs := [("box-1", rational)] }
  let boxOf := fun (id primitive : String) ↦ ({ id, primitive, parameters := [] } : Design.Box)
  let wireOf := fun (source sourcePort target targetPort : String) ↦ ({
    «from» := { box := source, port := sourcePort }
    to := { box := target, port := targetPort } } : Design.Wire)
  let designOf := fun (boxes : List (String × String)) (wires : List Design.Wire) ↦
    ({ name := "Refused", boxes := boxes.map fun (id, primitive) ↦ boxOf id primitive, wires } :
      Design)
  let typeTextOf := fun (type : Lean.Expr) ↦ match type.getAppArgs with
    | #[first, second] => s!"{first.constName?.getD .anonymous} × \
        {second.constName?.getD .anonymous}"
    | _ => (type.constName?.getD .anonymous).toString
  [designOf [("box-1", "Wiring.input"), ("box-2", "Wiring.unknown"), ("box-3", "Wiring.output")]
      [wireOf "box-1" "signal" "box-3" "signal"],
    designOf [("box-1", "Wiring.input"), ("box-2", "Wiring.output")]
      [wireOf "box-1" "signal" "box-2" "unknown"],
    designOf [("box-1", "Wiring.input"), ("box-2", "Wiring.output")] [],
    designOf [("box-2", "Wiring.delay"), ("box-3", "Wiring.output")]
      [wireOf "box-2" "output" "box-2" "input", wireOf "box-2" "output" "box-3" "signal"],
    designOf [("box-1", "Wiring.input")] [],
    designOf [("box-1", "Wiring.input"), ("box-2", "Wiring.pair"), ("box-3", "Wiring.first"),
        ("box-4", "Wiring.pair"), ("box-5", "Wiring.output")]
      [wireOf "box-1" "signal" "box-2" "first", wireOf "box-4" "pair" "box-2" "second",
        wireOf "box-2" "pair" "box-3" "pair", wireOf "box-3" "value" "box-4" "first",
        wireOf "box-1" "signal" "box-4" "second", wireOf "box-2" "pair" "box-5" "signal"],
    designOf [("box-1", "Wiring.input"), ("box-3", "Wiring.delay"), ("box-4", "Wiring.output")]
      [wireOf "box-3" "output" "box-3" "input", wireOf "box-1" "signal" "box-4" "signal"],
    designOf [("box-1", "Wiring.input"), ("box-2", "Wiring.first"), ("box-3", "Wiring.output")]
      [wireOf "box-1" "signal" "box-2" "pair", wireOf "box-2" "value" "box-3" "signal"],
    designOf [("box-1", "Wiring.input"), ("leaf", "MealyMachine.ofFunction"),
        ("box-3", "Wiring.output")]
      [wireOf "box-1" "signal" "leaf" "input", wireOf "leaf" "output" "box-3" "signal"]].forM
    fun design ↦ do
      match compile grammar leaves design with
      | .ok _ => IO.println "compiled"
      | .error (.design refusal) => IO.println refusal.render
      | .error (.wireMismatch box port actual expected) =>
        IO.println (DesignRefusal.wireMismatch box port (typeTextOf actual)
          (typeTextOf expected)).render
      | .error (.notAPair box port type) =>
        IO.println (DesignRefusal.notAPair box port (typeTextOf type)).render

/-- info: (true, []) -/
#guard_msgs in
#eval show Lean.CoreM (Bool × List Lean.Name) from do
  let environment ← Lean.getEnv
  -- Every constant that the compiler and the term of Lean reach through the values of the
  -- definitions that they use, each once, a step of the fuel for every constant.
  let rec reached : Nat → List Lean.Name → Lean.NameSet → Lean.NameSet
    | 0, _, visited => visited
    | _ + 1, [], visited => visited
    | fuel + 1, name :: rest, visited =>
      if visited.contains name then reached fuel rest visited
      else reached fuel
        ((((environment.find? name).bind (·.value?)).map (·.getUsedConstants.toList)).getD [] ++
          rest)
        (visited.insert name)
  let all := reached 1000000
    [``compile, ``Term.toExpr, ``State.toExpr, ``Grammar.inputsOf, ``Term.stateOf] {}
  return (all.contains ``Design.orderOf, all.toList.filter fun name ↦
    (`Lean.Elab).isPrefixOf name || (`Lean.Meta).isPrefixOf name)

namespace TranslatorTest.Wiring

private def boxOf (id primitive : String) : Design.Box := { id, primitive, parameters := [] }

private def wireOf (source sourcePort target targetPort : String) : Design.Wire :=
  ⟨⟨source, sourcePort⟩, ⟨target, targetPort⟩⟩

/-- A delay line with both taps connected to its output. -/
public def twoDelays : Design := {
  name := "TwoDelays"
  boxes := [boxOf "in" "Wiring.input", boxOf "a" "Wiring.delay", boxOf "b" "Wiring.delay",
    boxOf "pair" "Wiring.pair", boxOf "out" "Wiring.output"]
  wires := [wireOf "in" "signal" "a" "input", wireOf "a" "output" "b" "input",
    wireOf "a" "output" "pair" "first", wireOf "b" "output" "pair" "second",
    wireOf "pair" "pair" "out" "signal"] }

set_option maxRecDepth 8192 in
/-- The two taps of the compiled diagram carry the input one and two ticks ago. -/
public theorem behavior_twoDelays (grammar : Grammar) (type : Lean.Expr) (a b : Value)
    (x y : Signal)
    (leaf : String → Signal → Signal → Prop) (constants : String → Option Value) :
    ∃ compiled, compile grammar ⟨[], [("in", type)], [], []⟩ twoDelays = .ok compiled ∧
      (compiled.term.Behavior leaf constants (.pair a b) x y ↔
        y = pairSignals (delaySignal a x) (delaySignal b (delaySignal a x))) := by
  refine ⟨_, rfl, ?_⟩
  let first := Selection.first (.second .whole)
  let second := Selection.second (.second .whole)
  let ports := Selection.pair (.pair first second) (.pair (.first .whole) first)
  change (∃ loop, ∀ n, ports.read constants (.pair (x n) (delaySignal (.pair a b) loop n)) =
    some (.pair (y n) (loop n))) ↔ _
  constructor
  · rintro ⟨loop, step⟩
    have emit (n : Nat) (state : delaySignal (.pair a b) loop n =
        .pair (delaySignal a x n) (delaySignal b (delaySignal a x) n)) :
        pairSignals (delaySignal a x) (delaySignal b (delaySignal a x)) n = y n ∧
          Value.pair (x n) (delaySignal a x n) = loop n := by
      have h := step n
      rw [state] at h
      exact Value.pair.inj (Option.some.inj h)
    have stored (n : Nat) : delaySignal (.pair a b) loop n =
        .pair (delaySignal a x n) (delaySignal b (delaySignal a x) n) := by
      induction n with
      | zero => rfl
      | succ n ih => exact (emit n ih).2.symm
    exact funext fun n ↦ (emit n (stored n)).1.symm
  · rintro rfl
    refine ⟨pairSignals x (delaySignal a x), fun n ↦ ?_⟩
    cases n <;> rfl

end TranslatorTest.Wiring

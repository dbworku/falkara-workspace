module

meta import Checker.Design.Derived

/-!
# Derived

The module defines the checks of the unfolding of the derived boxes of a design: two accumulators
in series between an input and an output unfold into the boxes of their diagrams, each under the id
of its derived box, the input of the first wired from the input of the design, the input of the
second from the sum of the first, and the output of the design from the sum of the second, while a
design without a derived box unfolds into itself.

## Implementation Notes

The checks compare the unfolding with the text that it prints by {lit}`#guard_msgs` on
{lit}`#eval`, as {lit}`#guard` emits no message on success, which the linter
{option}`linter.hashCommand` of Mathlib refuses.
-/

open Translator

/-- Two accumulators in series between an input and an output. -/
meta def twoAccumulators : Design where
  name := "Twice accumulated"
  boxes := [
    { id := "values", primitive := "Wiring.input", parameters := [],
      values := [("inputs", .stream [.rational 1 1] (.rational 2 1))] },
    { id := "first", primitive := "Derived.accumulator", parameters := [] },
    { id := "second", primitive := "Derived.accumulator", parameters := [] },
    { id := "result", primitive := "Wiring.output", parameters := [] }]
  wires := [
    { «from» := { box := "values", port := "signal" }, to := { box := "first", port := "input" } },
    { «from» := { box := "first", port := "output" }, to := { box := "second", port := "input" } },
    { «from» := { box := "second", port := "output" },
      to := { box := "result", port := "signal" } }]

/-- Prints the boxes and the wires of a design. -/
meta def printOf (design : Design) : IO Unit := do
  design.boxes.forM fun box ↦ IO.println s!"{box.id} {box.primitive}"
  design.wires.forM fun wire ↦ IO.println
    s!"{wire.from.box} {wire.from.port} → {wire.to.box} {wire.to.port}"

/--
info: values Wiring.input
first-previous Wiring.delay
first-sum Operation.add
second-previous Wiring.delay
second-sum Operation.add
result Wiring.output
second-sum output → result signal
values signal → first-sum first
first-previous output → first-sum second
first-sum output → first-previous input
first-sum output → second-sum first
second-previous output → second-sum second
second-sum output → second-previous input
-/
#guard_msgs in
#eval printOf twoAccumulators.unfold

/-- info: true -/
#guard_msgs in
#eval (Design.accumulator.design.unfold == Design.accumulator.design : Bool)

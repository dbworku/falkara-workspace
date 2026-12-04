/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Checker.Design.Read

/-!
# Derived

The module defines the derived forms of a diagram of signals, each a box that stands for a diagram
of other boxes, as a derived form of a language stands for a phrase of its core, and the unfolding
of a design, which puts the diagram of every derived box in the place of the box, so that the
checker, the program {lit}`design`, and the export read the core alone.

A derived form is a diagram whose inputs, {lit}`Wiring.input` without a value, are the input ports
of its box, and whose outputs, {lit}`Wiring.output`, are its output ports, each by the id of its
box in the diagram. The first is the accumulator, the running sum of a signal of rational numbers;
the gates NAND and NOR, the multiplexer of bits, the half adder, and the full adder, made of two
half adders, follow, the first circuits built of the Boolean algebra of the booleans.

## Implementation Notes

The unfolding gives every box of the diagram of a derived box the id of the derived box, a hyphen,
and its id in the diagram, so the ids of a design stay distinct and each still gives a name of
TypeScript, as the ids of the editor do, and wires every source of an input
port of the derived box to the boxes that its input feeds in the diagram, and every box that an
output port of the derived box feeds to the source of that output in the diagram. A source that is
itself an output of a derived box, or an input of the diagram that a derived box passes on, is
followed to the box that gives the value, a step for every box of the design at most.

An unfolding replaces one level of derived boxes, and the unfolding of a design repeats it once for
every derived form and once more, so a derived form may hold the boxes of another, and a form that
holds itself stays folded where the repetitions end, which the compiler then refuses as a primitive
that it does not know. An input port of a derived box that no wire enters leaves the boxes that its
input feeds without the wire, which the compiler refuses as it refuses an input port of any box that
no wire enters.
-/

public section

namespace Translator

/-- A derived form: a box that stands for a diagram of other boxes. -/
structure Design.Derived where
  /-- The name of the form, which its primitive takes after {lit}`Derived.`, such as
  {lit}`accumulator`. -/
  name : String
  /-- What the form gives, in a sentence. -/
  description : String
  /-- The diagram that the box of the form stands for. -/
  design : Design
  deriving Repr, BEq

/-- Gives the name of the primitive of a derived form. -/
def Design.Derived.primitive (form : Design.Derived) : String :=
  s!"Derived.{form.name}"

/-- Gives the boxes of a diagram that are inputs, the input ports of the box of its form. -/
def Design.Derived.inputs (form : Design.Derived) : List Design.Box :=
  form.design.boxes.filter (·.primitive == "Wiring.input")

/-- Gives the boxes of a diagram that are outputs, the output ports of the box of its form. -/
def Design.Derived.outputs (form : Design.Derived) : List Design.Box :=
  form.design.boxes.filter (·.primitive == "Wiring.output")

/-- The accumulator: the running sum of a signal of rational numbers, the sum of its value and the
sum at the step before, which starts from 0. -/
def Design.accumulator : Design.Derived where
  name := "accumulator"
  description := "The running sum of a signal of rational numbers, from 0."
  design := {
    name := "Accumulator"
    boxes := [
      { id := "input", primitive := "Wiring.input", parameters := [] },
      { id := "previous", primitive := "Wiring.delay", parameters := [],
        values := [("initial", .rational 0 1)] },
      { id := "sum", primitive := "Operation.add", parameters := [] },
      { id := "output", primitive := "Wiring.output", parameters := [] }]
    wires := [
      { «from» := { box := "input", port := "signal" }, to := { box := "sum", port := "first" } },
      { «from» := { box := "previous", port := "output" },
        to := { box := "sum", port := "second" } },
      { «from» := { box := "sum", port := "output" }, to := { box := "output", port := "signal" } },
      { «from» := { box := "sum", port := "output" },
        to := { box := "previous", port := "input" } }] }

/-- Gives the diagram of a gate that negates an operation of two booleans: the operation of its
inputs {lit}`first` and {lit}`second`, and the negation of its value at {lit}`output`. -/
def Design.negated (name operation description : String) : Design.Derived where
  name := name
  description := description
  design := {
    name := name
    boxes := [
      { id := "first", primitive := "Wiring.input", parameters := [] },
      { id := "second", primitive := "Wiring.input", parameters := [] },
      { id := "operation", primitive := operation, parameters := [] },
      { id := "negation", primitive := "Operation.not", parameters := [] },
      { id := "output", primitive := "Wiring.output", parameters := [] }]
    wires := [
      { «from» := { box := "first", port := "signal" },
        to := { box := "operation", port := "first" } },
      { «from» := { box := "second", port := "signal" },
        to := { box := "operation", port := "second" } },
      { «from» := { box := "operation", port := "output" },
        to := { box := "negation", port := "value" } },
      { «from» := { box := "negation", port := "output" },
        to := { box := "output", port := "signal" } }] }

/-- The NAND gate: whether two booleans do not both hold, the negation of their conjunction. -/
def Design.nand : Design.Derived :=
  Design.negated "nand" "Operation.and"
    "Whether two booleans do not both hold, the negation of their conjunction."

/-- The NOR gate: whether neither of two booleans holds, the negation of their disjunction. -/
def Design.nor : Design.Derived :=
  Design.negated "nor" "Operation.or"
    "Whether neither of two booleans holds, the negation of their disjunction."

/-- The multiplexer of bits: its first input where its selector holds and its second where it does
not, the disjunction of the conjunction of the selector with the first and of its negation with the
second. -/
def Design.multiplexer : Design.Derived where
  name := "multiplexer"
  description := "The first bit where the selector holds, and the second where it does not."
  design := {
    name := "Multiplexer"
    boxes := [
      { id := "selector", primitive := "Wiring.input", parameters := [] },
      { id := "first", primitive := "Wiring.input", parameters := [] },
      { id := "second", primitive := "Wiring.input", parameters := [] },
      { id := "negation", primitive := "Operation.not", parameters := [] },
      { id := "chosen", primitive := "Operation.and", parameters := [] },
      { id := "otherwise", primitive := "Operation.and", parameters := [] },
      { id := "or", primitive := "Operation.or", parameters := [] },
      { id := "output", primitive := "Wiring.output", parameters := [] }]
    wires := [
      { «from» := { box := "selector", port := "signal" },
        to := { box := "negation", port := "value" } },
      { «from» := { box := "selector", port := "signal" },
        to := { box := "chosen", port := "first" } },
      { «from» := { box := "first", port := "signal" },
        to := { box := "chosen", port := "second" } },
      { «from» := { box := "negation", port := "output" },
        to := { box := "otherwise", port := "first" } },
      { «from» := { box := "second", port := "signal" },
        to := { box := "otherwise", port := "second" } },
      { «from» := { box := "chosen", port := "output" }, to := { box := "or", port := "first" } },
      { «from» := { box := "otherwise", port := "output" },
        to := { box := "or", port := "second" } },
      { «from» := { box := "or", port := "output" }, to := { box := "output", port := "signal" } }] }

/-- The half adder: the sum bit of two bits, their exclusive or, and their carry bit, their
conjunction. -/
def Design.halfAdder : Design.Derived where
  name := "halfAdder"
  description := "The sum bit and the carry bit of two bits."
  design := {
    name := "Half adder"
    boxes := [
      { id := "first", primitive := "Wiring.input", parameters := [] },
      { id := "second", primitive := "Wiring.input", parameters := [] },
      { id := "exclusiveOr", primitive := "Operation.exclusiveOr", parameters := [] },
      { id := "and", primitive := "Operation.and", parameters := [] },
      { id := "sum", primitive := "Wiring.output", parameters := [] },
      { id := "carry", primitive := "Wiring.output", parameters := [] }]
    wires := [
      { «from» := { box := "first", port := "signal" },
        to := { box := "exclusiveOr", port := "first" } },
      { «from» := { box := "second", port := "signal" },
        to := { box := "exclusiveOr", port := "second" } },
      { «from» := { box := "first", port := "signal" }, to := { box := "and", port := "first" } },
      { «from» := { box := "second", port := "signal" },
        to := { box := "and", port := "second" } },
      { «from» := { box := "exclusiveOr", port := "output" },
        to := { box := "sum", port := "signal" } },
      { «from» := { box := "and", port := "output" }, to := { box := "carry", port := "signal" } }] }

/-- The full adder: the sum bit and the carry bit of two bits and a carry bit, of two half adders,
the second adding the carry to the sum of the first, and the disjunction of their carries. -/
def Design.fullAdder : Design.Derived where
  name := "fullAdder"
  description := "The sum bit and the carry bit of two bits and a carry bit."
  design := {
    name := "Full adder"
    boxes := [
      { id := "first", primitive := "Wiring.input", parameters := [] },
      { id := "second", primitive := "Wiring.input", parameters := [] },
      { id := "carryIn", primitive := "Wiring.input", parameters := [] },
      { id := "bits", primitive := "Derived.halfAdder", parameters := [] },
      { id := "withCarry", primitive := "Derived.halfAdder", parameters := [] },
      { id := "or", primitive := "Operation.or", parameters := [] },
      { id := "sum", primitive := "Wiring.output", parameters := [] },
      { id := "carryOut", primitive := "Wiring.output", parameters := [] }]
    wires := [
      { «from» := { box := "first", port := "signal" }, to := { box := "bits", port := "first" } },
      { «from» := { box := "second", port := "signal" },
        to := { box := "bits", port := "second" } },
      { «from» := { box := "bits", port := "sum" }, to := { box := "withCarry", port := "first" } },
      { «from» := { box := "carryIn", port := "signal" },
        to := { box := "withCarry", port := "second" } },
      { «from» := { box := "bits", port := "carry" }, to := { box := "or", port := "first" } },
      { «from» := { box := "withCarry", port := "carry" },
        to := { box := "or", port := "second" } },
      { «from» := { box := "withCarry", port := "sum" },
        to := { box := "sum", port := "signal" } },
      { «from» := { box := "or", port := "output" },
        to := { box := "carryOut", port := "signal" } }] }

/-- The derived forms that a diagram of signals takes, in the order of the palette, a form after
every form that its diagram holds. -/
def Design.derivedForms : List Design.Derived :=
  [Design.accumulator, Design.nand, Design.nor, Design.multiplexer, Design.halfAdder,
    Design.fullAdder]

/-- Gives the design with one level of derived boxes unfolded, given the derived forms. -/
def Design.unfoldOnce (forms : List Design.Derived) (design : Design) : Design :=
  let formOf := fun (box : Design.Box) ↦ forms.find? (·.primitive == box.primitive)
  let derived := design.boxes.filterMap fun box ↦ (formOf box).map (box, ·)
  -- The port of a box of the diagram of a derived box, by its id in the design.
  let rebase := fun (box : Design.Box) (port : Design.Port) ↦
    ({ box := s!"{box.id}-{port.box}", port := port.port } : Design.Port)
  -- The source of a port of the design that a wire enters.
  let sourceOf := fun (port : Design.Port) ↦ (design.wires.find? (·.to == port)).map (·.from)
  -- The source of a port of the diagram of a derived box, the source of the input port of the
  -- derived box where the port is an input of the diagram.
  let innerSourceOf := fun (box : Design.Box) (form : Design.Derived) (port : Design.Port) ↦
    if form.inputs.any (·.id == port.box) then sourceOf { box := box.id, port := port.box }
    else some (rebase box port)
  -- Follows a source through the derived boxes that give it, a step for every box at most.
  let resolve := fun (source : Design.Port) ↦
    (List.range design.boxes.length).foldl (fun current _ ↦ current.bind fun port ↦
      match derived.find? (·.1.id == port.box) with
      | some (box, form) =>
        (form.design.wires.find? (·.to == { box := port.port, port := "signal" })).bind
          fun wire ↦ innerSourceOf box form wire.from
      | none => some port) (some source)
  let isDerived := fun (id : String) ↦ derived.any (·.1.id == id)
  let boxes := design.boxes.flatMap fun box ↦ match formOf box with
    | some form => (form.design.boxes.filter fun inner ↦
        inner.primitive != "Wiring.input" && inner.primitive != "Wiring.output").map
          fun inner ↦ { inner with id := s!"{box.id}-{inner.id}" }
    | none => [box]
  let outer := (design.wires.filter (!isDerived ·.to.box)).filterMap fun wire ↦
    (resolve wire.from).map fun source ↦ { wire with «from» := source }
  let inner := derived.flatMap fun (box, form) ↦
    (form.design.wires.filter fun wire ↦ !form.outputs.any (·.id == wire.to.box)).filterMap
      fun wire ↦ ((innerSourceOf box form wire.from).bind resolve).map fun source ↦
        ({ «from» := source, to := rebase box wire.to } : Design.Wire)
  { design with boxes, wires := outer ++ inner }

/-- Gives the design with every derived box unfolded, given the derived forms, by an unfolding for
every derived form and one more. -/
def Design.unfold (design : Design) (forms : List Design.Derived := Design.derivedForms) :
    Design :=
  (List.range (forms.length + 1)).foldl (fun current _ ↦ current.unfoldOnce forms) design

end Translator

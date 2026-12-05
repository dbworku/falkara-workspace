module

meta import Checker.Image
meta import Design.Check
import Binding.Effect.Simulation.Coalgebra
import Binding.Effect.Simulation.Coalgebra.MealyMachine
import Binding.Effect.Simulation.Functor
import Binding.Effect.Simulation.Functor.BinaryProductFunctor
import Binding.Effect.Simulation.Functor.EffectFunctor
import Binding.Effect.Simulation.Functor.ExponentFunctor
import Translation.Rules
import all Binding.Effect.Model
import all Falkara.Simulation.Coalgebra
import all Falkara.Simulation.Coalgebra.MealyMachine
-- The boxes, which the palette names and a program brings into its environment, whole, as this
-- check runs the design in its own environment and the operation of every box reads its comment.
import all Workspace.Box.Bool.If
import all Workspace.Box.BooleanAlgebra.And
import all Workspace.Box.BooleanAlgebra.Difference
import all Workspace.Box.BooleanAlgebra.Equivalent
import all Workspace.Box.BooleanAlgebra.ExclusiveOr
import all Workspace.Box.BooleanAlgebra.Implies
import all Workspace.Box.BooleanAlgebra.Not
import all Workspace.Box.BooleanAlgebra.Or
import all Workspace.Box.Field.Add
import all Workspace.Box.Field.Divide
import all Workspace.Box.Field.Multiply
import all Workspace.Box.Field.Subtract
import all Workspace.Box.LinearOrder.AtMost
import all Workspace.Box.LinearOrder.Equal
import all Workspace.Box.LinearOrder.LessThan
import all Workspace.Box.LinearOrder.Maximum
import all Workspace.Box.LinearOrder.Minimum

/-!
# Wiring

The module defines the checks of the program {lit}`design` on the diagrams of signals in
{lit}`applications/editor/designs`, which take values and no text of Lean. Lean accepts the running
sum by a feedback, {lit}`Accumulator`, gives the type and the term of its operation, the addition,
and of the machine, the state, the inputs, and the outputs of the diagram, and its run, and the
program {lit}`design` writes the program of the diagram, which binds every term, and its test, which
checks the first five inputs and outputs against the values that the kernel of Lean computes, the
running sum {lit}`1, 3, 5, 7, 9`. The diagram {lit}`Twice` of the two running sums in a row and the
product of the second with a constant 2 gives the outputs of the box {lit}`box-5` of the design
{lit}`Twice`, {lit}`2, 8, 18, 32, 50`, and the diagram {lit}`Threshold` of a running sum that falls
back to 0 once it exceeds a constant 5, by a comparison and a choice, gives {lit}`1, 3, 5, 0, 2`.
The checker gives the run of the three diagrams that the program {lit}`design` gives, against the
image of the checker, refuses a text of Lean, and refuses an image whose last definition takes its
type as its value, which the kernel refuses as it replays the image. Lean refuses a delay without an
initial value, a text of a leaf that does not elaborate, a wire of a type that its leaf does not
take, and a loop through no delay, each with its kind, its box, its port or its parameter, and its
message.

## Implementation Notes

The checks read the accepted diagrams from the files of the editor, so that the fixtures that CI
translates and the checks are the same diagrams.
-/

/--
info: {
  "design": "Accumulator",
  "accepted": true,
  "refusals": [],
  "types": {
    "box-3": "MealyMachine (Rat × Rat) Rat Id",
    "machine": "MealyMachine Rat Rat Id",
    "state": "((PUnit.{1} × PUnit.{1}) × PUnit.{1}) × Rat",
    "inputs": "Stream' Rat",
    "outputs": "Stream' Rat"
  },
  "terms": {
    "box-3": {
      "lean": "MealyMachine.ofFunction fun operands ↦ operands.1 + operands.2",
      "effect": "MealyMachine.ofFunction((operands: readonly [Rational.Rational, Rational.Rational]) => Rational.sum(operands[0], operands[1]))",
      "binding": "box3"
    },
    "machine": {
      "lean": "MealyMachine.feedback\n  (MealyMachine.series (MealyMachine.series (MealyMachine.ofFunction fun value ↦ (value.1, value.2)) box3)\n    (MealyMachine.ofFunction fun value ↦ (value, value)))",
      "effect": "MealyMachine.feedback(MealyMachine.series(MealyMachine.series(MealyMachine.ofFunction((value: readonly [Rational.Rational, Rational.Rational]) => [value[0], value[1]] as const), box3), MealyMachine.ofFunction((value: Rational.Rational) => [value, value] as const)))",
      "binding": "machine"
    },
    "state": {
      "lean": "(((PUnit.unit, PUnit.unit), PUnit.unit), 0)",
      "effect": "[[[undefined, undefined] as const, undefined] as const, Rational.fromBigInt(0n)] as const",
      "binding": "state"
    },
    "inputs": {
      "lean": "Stream'.cons 1 (Stream'.const 2)",
      "effect": "Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(2n))), [Rational.fromBigInt(1n)])",
      "binding": "inputs"
    },
    "outputs": {
      "lean": "MealyMachine.behavior machine state inputs",
      "effect": "MealyMachine.behavior(machine, state, inputs)",
      "binding": "outputs"
    }
  },
  "run": {"inputs":["box-1"],"outputs":[{"denominator":"1","numerator":"1"},{"denominator":"1","numerator":"3"},{"denominator":"1","numerator":"5"},{"denominator":"1","numerator":"7"},{"denominator":"1","numerator":"9"}],"state":{"_tag":"Pair","first":{"_tag":"Pair","first":{"_tag":"Pair","first":{"_tag":"Unit"},"second":{"_tag":"Box","id":"box-3"}},"second":{"_tag":"Unit"}},"second":{"_tag":"Delay","id":"box-2"}},"term":{"_tag":"Feedback","body":{"_tag":"Series","first":{"_tag":"Series","first":{"_tag":"OfFunction","domain":{"_tag":"Pair","first":{"_tag":"Rational"},"second":{"_tag":"Rational"}},"selection":{"_tag":"Pair","first":{"_tag":"First","of":{"_tag":"Whole"}},"second":{"_tag":"Second","of":{"_tag":"Whole"}}}},"second":{"_tag":"Box","id":"box-3"}},"second":{"_tag":"OfFunction","domain":{"_tag":"Rational"},"selection":{"_tag":"Pair","first":{"_tag":"Whole"},"second":{"_tag":"Whole"}}}}}}
}
// Written by the design program from the design `Accumulator`, so every change by hand is lost when the design program runs.
import { MealyMachine } from '@falkara/simulation';
import { Rational, Stream } from 'effect';

/** The term of the box `box-3` of the design, which the kernel of Lean checks. */
export const box3 = MealyMachine.ofFunction((operands: readonly [Rational.Rational, Rational.Rational]) => Rational.sum(operands[0], operands[1]));

/** The term of the box `machine` of the design, which the kernel of Lean checks. */
export const machine = MealyMachine.feedback(MealyMachine.series(MealyMachine.series(MealyMachine.ofFunction((value: readonly [Rational.Rational, Rational.Rational]) => [value[0], value[1]] as const), box3), MealyMachine.ofFunction((value: Rational.Rational) => [value, value] as const)));

/** The term of the box `state` of the design, which the kernel of Lean checks. */
export const state = [[[undefined, undefined] as const, undefined] as const, Rational.fromBigInt(0n)] as const;

/** The term of the box `inputs` of the design, which the kernel of Lean checks. */
export const inputs = Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(2n))), [Rational.fromBigInt(1n)]);

/** The term of the box `outputs` of the design, which the kernel of Lean checks. */
export const outputs = MealyMachine.behavior(machine, state, inputs);
// Written by the design program from the design `Accumulator`, so every change by hand is lost when the design program runs.
import { describe, expect, it } from '@effect/vitest';
import { Effect, Rational, Stream } from 'effect';

import * as Design from './Accumulator.wiring';

describe('Accumulator', () => {
/** Checks that the box `inputs` gives the first elements that the kernel of Lean computes for its term, which checks the chain from the design to the program and not the correctness of the program, as a prefix of a stream is no proof of the stream. */
it('inputs', () => {
const actual = Effect.runSync(Stream.runCollect(Stream.take(Design.inputs, 5)));
const expected = [Rational.fromBigInt(1n), Rational.fromBigInt(2n), Rational.fromBigInt(2n), Rational.fromBigInt(2n), Rational.fromBigInt(2n)];
expect(actual).toEqual(expected);
});

/** Checks that the box `outputs` gives the first elements that the kernel of Lean computes for its term, which checks the chain from the design to the program and not the correctness of the program, as a prefix of a stream is no proof of the stream. */
it('outputs', () => {
const actual = Effect.runSync(Stream.runCollect(Stream.take(Design.outputs, 5)));
const expected = [Rational.fromBigInt(1n), Rational.fromBigInt(3n), Rational.fromBigInt(5n), Rational.fromBigInt(7n), Rational.fromBigInt(9n)];
expect(actual).toEqual(expected);
});
});
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let (diagnostics, program) ← Translator.wiringOf `Falkara.Simulation "@falkara/simulation"
    [(`Falkara.Simulation.Coalgebra.MealyMachine,
      include_str "../../../Falkara/Simulation/Coalgebra/MealyMachine.lean")]
    "Accumulator" (include_str "../../../../applications/editor/designs/Accumulator.wiring.json")
  IO.print diagnostics
  if let some (program, test) := program then
    IO.print program
    IO.print (test.getD "")

/--
info: const expected = [Rational.fromBigInt(2n), Rational.fromBigInt(8n), Rational.fromBigInt(18n), Rational.fromBigInt(32n), Rational.fromBigInt(50n)];
the same values as the box `box-5` of the design: true
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let sources := [(`Falkara.Simulation.Coalgebra.MealyMachine,
    include_str "../../../Falkara/Simulation/Coalgebra/MealyMachine.lean")]
  let (_, wiring) ← Translator.wiringOf `Falkara.Simulation "@falkara/simulation" sources "Twice"
    (include_str "../../../../applications/editor/designs/Twice.wiring.json")
  let (_, design) ← Translator.designOf `Falkara.Simulation "@falkara/simulation" sources "Twice"
    (include_str "../../../../applications/editor/designs/Twice.design.json")
  -- The values that the last test of a program checks, the outputs of the diagram and the stream
  -- of the box `box-5` of the design.
  let valuesOf := fun (program : Option (String × Option String)) ↦
    ((((program.bind (·.2)).getD "").splitOn "\n").filter (·.startsWith "const expected")).getLast?
  IO.println ((valuesOf wiring).getD "")
  IO.println s!"the same values as the box `box-5` of the design: \
    {(valuesOf wiring).isSome && valuesOf wiring == valuesOf design}"

/--
info: {
  "design": "Refused",
  "accepted": false,
  "refusals": [
    {
      "kind": "missingParameter",
      "box": "box-2",
      "parameter": "initial",
      "message": "The parameter `initial` of `box-2` has no text."
    }
  ],
  "types": {},
  "terms": {}
}
{
  "design": "Refused",
  "accepted": false,
  "refusals": [
    {
      "kind": "parameterType",
      "box": "box-2",
      "parameter": "f",
      "message": "The text of `f` of `box-2` does not elaborate at `?Input → ?Output`: Invalid projection: Type of\n  pair\nis not known; cannot resolve projection `3`"
    }
  ],
  "types": {},
  "terms": {}
}
{
  "design": "Refused",
  "accepted": false,
  "refusals": [
    {
      "kind": "wireMismatch",
      "box": "box-2",
      "port": "input",
      "message": "The wire into `input` of `box-2` carries `Rat`, and the port takes `Rat × Rat`."
    }
  ],
  "types": {},
  "terms": {}
}
{
  "design": "Refused",
  "accepted": false,
  "refusals": [
    {
      "kind": "loopWithoutDelay",
      "message": "The wires lead around a loop without a delay among `box-2`, `box-4`, `box-3`, so none of them has a value at a step before the others."
    }
  ],
  "types": {},
  "terms": {}
}
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  -- A diagram of boxes, each by its id, its primitive, and its parameters, and of wires, each from
  -- a port of a box to a port of a box, as the editor writes a design.
  let diagramOf := fun (boxes : List (String × String × List (String × String)))
      (wires : List (String × String × String × String)) ↦
    let boxes := boxes.map fun (id, primitive, parameters) ↦
      s!"\{\"id\":\"{id}\",\"primitive\":\"{primitive}\",\"position\":\{\"x\":0,\"y\":0},\
        \"parameters\":\{{",".intercalate (parameters.map fun (name, text) ↦
          s!"\"{name}\":{Lean.Json.compress (.str text)}")}}}"
    let wires := wires.map fun (source, sourcePort, box, port) ↦
      s!"\{\"from\":\{\"box\":\"{source}\",\"port\":\"{sourcePort}\"},\
        \"to\":\{\"box\":\"{box}\",\"port\":\"{port}\"}}"
    s!"\{\"boxes\":[{",".intercalate boxes}],\"wires\":[{",".intercalate wires}]}"
  let input := ("box-1", "Wiring.input", [("inputs", "Stream'.const (1 : Rat)")])
  let sum :=
    ("box-2", "MealyMachine.ofFunction", [("f", "fun (pair : Rat × Rat) => pair.1 + pair.2")])
  let output := ("box-3", "Wiring.output", [])
  let diagrams := [
    diagramOf [input, ("box-2", "Wiring.delay", []), output]
      [("box-1", "signal", "box-2", "input"), ("box-2", "output", "box-3", "signal")],
    diagramOf [input, ("box-2", "MealyMachine.ofFunction", [("f", "fun pair => pair.3")]), output]
      [("box-1", "signal", "box-2", "input"), ("box-2", "output", "box-3", "signal")],
    diagramOf [input, sum, output]
      [("box-1", "signal", "box-2", "input"), ("box-2", "output", "box-3", "signal")],
    diagramOf [input, sum, ("box-4", "Wiring.pair", []), output]
      [("box-1", "signal", "box-4", "first"), ("box-2", "output", "box-4", "second"),
        ("box-4", "pair", "box-2", "input"), ("box-2", "output", "box-3", "signal")]]
  diagrams.forM fun text ↦ do
    let (diagnostics, program) ← Translator.wiringOf `Falkara.Simulation "@falkara/simulation"
      [(`Falkara.Simulation.Coalgebra.MealyMachine,
        include_str "../../../Falkara/Simulation/Coalgebra/MealyMachine.lean")]
      "Refused" text
    IO.print diagnostics
    if program.isSome then IO.println "a program"

/--
info: Accumulator: accepted by both, the same run: true
Twice: accepted by both, the same run: true
Threshold: accepted by both, the same run: true
Text: elaborationUnavailable
Corrupted: refused
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let bytes ← IO.FS.readBinFile "../applications/checker/assets/Simulation.export"
  let .ok image ← Translator.Image.load bytes | IO.println "the image is refused"
  let sources := [(`Falkara.Simulation.Coalgebra.MealyMachine,
    include_str "../../../Falkara/Simulation/Coalgebra/MealyMachine.lean")]
  -- The run in the diagnostics of the translator and in those of the checker.
  let runOf := fun (text : String) ↦ (Lean.Json.parse text).toOption.bind
    fun json ↦ (json.getObjVal? "run").toOption
  [("Accumulator", include_str "../../../../applications/editor/designs/Accumulator.wiring.json"),
    ("Twice", include_str "../../../../applications/editor/designs/Twice.wiring.json"),
    ("Threshold", include_str "../../../../applications/editor/designs/Threshold.wiring.json")].forM
    fun (name, text) ↦ do
      let (local_, _) ← Translator.wiringOf `Falkara.Simulation "@falkara/simulation" sources
        name text
      let checked := (image.check name text).render
      IO.println s!"{name}: accepted by both, the same run: \
        {(runOf local_).isSome && runOf local_ == runOf checked}"
  -- A leaf with a text of Lean, which the checker does not elaborate.
  let text :=
    (include_str "../../../../applications/editor/designs/Accumulator.wiring.json").replace
    "\"primitive\": \"Operation.add\",\n      \"name\": \"Sum\",\n      \"position\": {\n        \
      \"x\": 320,\n        \"y\": 128\n      },\n      \"parameters\": {}"
    "\"primitive\": \"Operation.add\",\n      \"name\": \"Sum\",\n      \"position\": {\n        \
      \"x\": 320,\n        \"y\": 128\n      },\n      \"parameters\": {\"f\": \
      \"fun pair => pair.1\"}"
  IO.println s!"Text: {((image.check "Text" text).refusals.map (·.kind)).headD "accepted"}"
  -- An image whose last definition takes its type as its value, which the kernel refuses.
  let text := String.fromUTF8! bytes
  let some last := ((text.splitOn "\n").filter (·.startsWith "{\"def\":")).getLast?
    | IO.println "the image holds no definition"
  let field := fun (name : String) ↦ ((Lean.Json.parse last).toOption.bind fun json ↦
    ((json.getObjValD "def").getObjValD name).getNum?.toOption).map toString
  let (some type, some value) := (field "type", field "value") | IO.println "no definition"
  let corrupted := text.replace last (last.replace s!"\"value\":{value}" s!"\"value\":{type}")
  match ← Translator.Image.load corrupted.toUTF8 with
  | .ok _ => IO.println "Corrupted: accepted"
  | .error _ => IO.println "Corrupted: refused"

module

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
# Check

The module defines the checks of the program {lit}`design` on the designs of the editor in
{lit}`applications/editor/designs`. Lean accepts the sample design {lit}`Twice`, gives the type and
the term of every box, and the program {lit}`design` writes the program of the design, which binds
the term of every box, and its test, which checks the first five elements of the stream of
{lit}`box-5` against the values that the kernel of Lean computes. Lean refuses a wire that carries
a machine whose type its port does not take, a text that does not elaborate at the type of its
parameter, and an input port without a wire, each with its kind, its box, its port or its
parameter, and its message. It refuses as well a text that is no design, a box of an unknown
primitive, a wire into an unknown port, a parameter without a text, wires around a cycle, a text
that is no term, and a term of no program, as its text names a constant that no rule of the
translator reads.

## Implementation Notes

The checks read the designs from the files of the editor, so that the editor and the program
{lit}`design` check the same designs.
-/

/--
info: {
  "design": "Twice",
  "accepted": true,
  "refusals": [],
  "types": {
    "box-1": "MealyMachine Rat Rat Id",
    "box-2": "MealyMachine Rat Rat Id",
    "box-3": "MealyMachine Rat Rat Id",
    "box-4": "MealyMachine Rat Rat Id",
    "box-5": "Stream' Rat"
  },
  "terms": {
    "box-1": {
      "lean": "{ V := Rat, str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun input ↦ (state + input, state + input) }",
      "effect": "MealyMachine.make({ structure: (state: Rational.Rational) => (input: Rational.Rational) => ({ output: Rational.sum(state, input), next: Rational.sum(state, input) }) })",
      "binding": "box1"
    },
    "box-2": {
      "lean": "{ V := Rat, str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun input ↦ (state + input, state + input) }",
      "effect": "MealyMachine.make({ structure: (state: Rational.Rational) => (input: Rational.Rational) => ({ output: Rational.sum(state, input), next: Rational.sum(state, input) }) })",
      "binding": "box2"
    },
    "box-3": {
      "lean": "MealyMachine.mapOutput box2 fun total ↦ total * 2",
      "effect": "MealyMachine.mapOutput(box2, (total: Rational.Rational) => Rational.multiply(total, Rational.fromBigInt(2n)))",
      "binding": "box3"
    },
    "box-4": {
      "lean": "MealyMachine.series box1 box3",
      "effect": "MealyMachine.series(box1, box3)",
      "binding": "box4"
    },
    "box-5": {
      "lean": "MealyMachine.behavior box4 (0, 0) (Stream'.cons 1 (Stream'.const 2))",
      "effect": "MealyMachine.behavior(box4, [Rational.fromBigInt(0n), Rational.fromBigInt(0n)] as const, Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(2n))), [Rational.fromBigInt(1n)]))",
      "binding": "box5"
    }
  }
}
// Written by the design program from the design `Twice`, so every change by hand is lost when the design program runs.
import { MealyMachine } from '@falkara/simulation';
import { Rational, Stream } from 'effect';

/** The term of the box `box-1` of the design, which the kernel of Lean checks. */
export const box1 = MealyMachine.make({ structure: (state: Rational.Rational) => (input: Rational.Rational) => ({ output: Rational.sum(state, input), next: Rational.sum(state, input) }) });

/** The term of the box `box-2` of the design, which the kernel of Lean checks. */
export const box2 = MealyMachine.make({ structure: (state: Rational.Rational) => (input: Rational.Rational) => ({ output: Rational.sum(state, input), next: Rational.sum(state, input) }) });

/** The term of the box `box-3` of the design, which the kernel of Lean checks. */
export const box3 = MealyMachine.mapOutput(box2, (total: Rational.Rational) => Rational.multiply(total, Rational.fromBigInt(2n)));

/** The term of the box `box-4` of the design, which the kernel of Lean checks. */
export const box4 = MealyMachine.series(box1, box3);

/** The term of the box `box-5` of the design, which the kernel of Lean checks. */
export const box5 = MealyMachine.behavior(box4, [Rational.fromBigInt(0n), Rational.fromBigInt(0n)] as const, Stream.prepend(Stream.forever(Stream.succeed(Rational.fromBigInt(2n))), [Rational.fromBigInt(1n)]));
// Written by the design program from the design `Twice`, so every change by hand is lost when the design program runs.
import { describe, expect, it } from '@effect/vitest';
import { Effect, Rational, Stream } from 'effect';

import * as Design from './Twice.design';

describe('Twice', () => {
/** Checks that the box `box-5` gives the first elements that the kernel of Lean computes for its term, which checks the chain from the design to the program and not the correctness of the program, as a prefix of a stream is no proof of the stream. */
it('box-5', () => {
const actual = Effect.runSync(Stream.runCollect(Stream.take(Design.box5, 5)));
const expected = [Rational.fromBigInt(2n), Rational.fromBigInt(8n), Rational.fromBigInt(18n), Rational.fromBigInt(32n), Rational.fromBigInt(50n)];
expect(actual).toEqual(expected);
});
});
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let (diagnostics, program) ← Translator.designOf `Falkara.Simulation "@falkara/simulation"
    [(`Falkara.Simulation.Coalgebra.MealyMachine,
      include_str "../../Falkara/Simulation/Coalgebra/MealyMachine.lean")]
    "Twice" (include_str "../../../applications/editor/designs/Twice.design.json")
  IO.print diagnostics
  if let some (program, test) := program then
    IO.print program
    IO.print (test.getD "")

/--
info: {
  "design": "wireMismatch",
  "accepted": false,
  "refusals": [
    {
      "kind": "wireMismatch",
      "box": "box-3",
      "port": "second",
      "message": "The wire into `second` of `box-3` carries `MealyMachine String Rat Id`, and the port takes `MealyMachine Rat ?Output Id`."
    }
  ],
  "types": {
    "box-1": "MealyMachine Rat Rat Id",
    "box-2": "MealyMachine String Rat Id"
  },
  "terms": {
    "box-1": {
      "lean": "{ V := Rat, str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun input ↦ (state + input, state + input) }",
      "effect": "MealyMachine.make({ structure: (state: Rational.Rational) => (input: Rational.Rational) => ({ output: Rational.sum(state, input), next: Rational.sum(state, input) }) })",
      "binding": "box1"
    },
    "box-2": {
      "lean": "{ V := Rat, str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun input ↦ (state, state) }",
      "effect": "MealyMachine.make({ structure: (state: Rational.Rational) => (input: string) => ({ output: state, next: state }) })",
      "binding": "box2"
    }
  }
}
{
  "design": "parameterType",
  "accepted": false,
  "refusals": [
    {
      "kind": "parameterType",
      "box": "box-1",
      "parameter": "structure",
      "message": "The text of `structure` of `box-1` does not elaborate at `?State → ?Input → ?Output × ?State`: Type mismatch\n  (state, state)\nhas type\n  Rat × Rat\nbut is expected to have type\n  ?Input → ?Output × Rat"
    }
  ],
  "types": {},
  "terms": {}
}
{
  "design": "missingInput",
  "accepted": false,
  "refusals": [
    {
      "kind": "missingInput",
      "box": "box-1",
      "port": "machine",
      "message": "The input `machine` of `box-1` takes no wire."
    }
  ],
  "types": {},
  "terms": {}
}
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let designs := [
    ("wireMismatch", include_str "../../../applications/editor/designs/wireMismatch.design.json"),
    ("parameterType", include_str "../../../applications/editor/designs/parameterType.design.json"),
    ("missingInput", include_str "../../../applications/editor/designs/missingInput.design.json")]
  designs.forM fun (name, text) ↦ do
    let (diagnostics, program) ← Translator.designOf `Falkara.Simulation "@falkara/simulation"
      [(`Falkara.Simulation.Coalgebra.MealyMachine,
        include_str "../../Falkara/Simulation/Coalgebra/MealyMachine.lean")]
      name text
    IO.print diagnostics
    if program.isSome then IO.println "a program"

/--
info: {
  "design": "Refused",
  "accepted": false,
  "refusals": [
    {
      "kind": "designJson",
      "message": "The file is no design: the text is no JSON."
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
      "kind": "unknownPrimitive",
      "box": "box-1",
      "message": "The primitive `MealyMachine.unknown` of `box-1` is no primitive of the theory."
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
      "kind": "unknownPort",
      "box": "box-2",
      "port": "input",
      "message": "`box-2` has no port `input`."
    }
  ],
  "types": {
    "box-1": "MealyMachine Rat Rat Id"
  },
  "terms": {
    "box-1": {
      "lean": "{ V := Rat, str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun input ↦ (input, state) }",
      "effect": "MealyMachine.make({ structure: (state: Rational.Rational) => (input: Rational.Rational) => ({ output: input, next: state }) })",
      "binding": "box1"
    }
  }
}
{
  "design": "Refused",
  "accepted": false,
  "refusals": [
    {
      "kind": "missingParameter",
      "box": "box-1",
      "parameter": "structure",
      "message": "The parameter `structure` of `box-1` has no text."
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
      "kind": "cyclicDesign",
      "message": "The wires lead around a cycle among `box-1`, `box-2`, so none of them has a term."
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
      "kind": "parameterSyntax",
      "box": "box-1",
      "parameter": "structure",
      "message": "The text of `structure` of `box-1` is no term of Lean: <input>:1:12: unexpected end of input"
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
      "kind": "untranslatable",
      "box": "box-2",
      "message": "The term of `box-2` has no program: `x⁻¹` has no expression in a test of TypeScript."
    }
  ],
  "types": {
    "box-1": "MealyMachine Rat Rat Id",
    "box-2": "MealyMachine Rat Rat Id"
  },
  "terms": {
    "box-1": {
      "lean": "{ V := Rat, str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun input ↦ (input, state) }",
      "effect": "MealyMachine.make({ structure: (state: Rational.Rational) => (input: Rational.Rational) => ({ output: input, next: state }) })",
      "binding": "box1"
    }
  }
}
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  -- A design of boxes, each by its id, its primitive, and its parameters, and of wires, each from
  -- a box to a port of a box, as the editor writes it.
  let designOf := fun (boxes : List (String × String × List (String × String)))
      (wires : List (String × String × String)) ↦
    let boxes := boxes.map fun (id, primitive, parameters) ↦
      s!"\{\"id\":\"{id}\",\"primitive\":\"{primitive}\",\"position\":\{\"x\":0,\"y\":0},\
        \"parameters\":\{{",".intercalate (parameters.map fun (name, text) ↦
          s!"\"{name}\":{Lean.Json.compress (.str text)}")}}}"
    let wires := wires.map fun (source, box, port) ↦
      s!"\{\"from\":\{\"box\":\"{source}\",\"port\":\"machine\"},\
        \"to\":\{\"box\":\"{box}\",\"port\":\"{port}\"}}"
    s!"\{\"boxes\":[{",".intercalate boxes}],\"wires\":[{",".intercalate wires}]}"
  let counter := ("MealyMachine.make", [("structure", "fun (state input : Rat) => (input, state)")])
  let designs := [
    "{\"boxes\":",
    designOf [("box-1", "MealyMachine.unknown", [])] [],
    designOf [("box-1", counter), ("box-2", "MealyMachine.mapOutput", [("f", "fun x => x")])]
      [("box-1", "box-2", "input")],
    designOf [("box-1", "MealyMachine.make", [("structure", " ")])] [],
    designOf [("box-1", "MealyMachine.series", []), ("box-2", "MealyMachine.series", [])]
      [("box-1", "box-2", "first"), ("box-2", "box-1", "first")],
    designOf [("box-1", "MealyMachine.make", [("structure", "fun state =>")])] [],
    designOf [("box-1", counter), ("box-2", "MealyMachine.mapOutput", [("f", "fun x => x⁻¹")])]
      [("box-1", "box-2", "machine")]]
  designs.forM fun text ↦ do
    let (diagnostics, _) ← Translator.designOf `Falkara.Simulation "@falkara/simulation"
      [(`Falkara.Simulation.Coalgebra.MealyMachine,
        include_str "../../Falkara/Simulation/Coalgebra/MealyMachine.lean")]
      "Refused" text
    IO.print diagnostics

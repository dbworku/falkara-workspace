module

meta import Translator.Design.Read

/-!
# Read

The module defines the checks of the reading of a design from the JSON text of its file: the sample
design `Twice` of the editor gives its five boxes, each with its primitive and the texts of its
parameters, and its four wires, while a text that is no JSON, a box without a position, two boxes
of one id, a wire to a box that the design lacks, and two wires into one input port refuse with the
reason.

## Implementation Notes

The checks compare the reading with the text that it prints by `#guard_msgs` on `#eval`, as
`#guard` emits no message on success, which the linter `linter.hashCommand` of Mathlib refuses.
-/

/--
info: Twice
box-1 MealyMachine.make structure: fun (state input : Rat) => (state + input, state + input)
box-2 MealyMachine.make structure: fun (state input : Rat) => (state + input, state + input)
box-3 MealyMachine.mapOutput f: fun total => total * 2
box-4 MealyMachine.series
box-5 MealyMachine.behavior inputs: Stream'.cons 1 (Stream'.const 2), state: (0, 0)
box-2 machine → box-3 machine
box-1 machine → box-4 first
box-3 machine → box-4 second
box-4 machine → box-5 machine
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  match Translator.Design.read "Twice"
      (include_str "../../../applications/editor/designs/Twice.design.json") with
  | .ok design =>
    IO.println design.name
    design.boxes.forM fun box ↦ IO.println (" ".intercalate ([box.id, box.primitive] ++
      [", ".intercalate (box.parameters.map fun (name, text) ↦ s!"{name}: {text}")].filter
        (!·.isEmpty)))
    design.wires.forM fun wire ↦ IO.println
      s!"{wire.from.box} {wire.from.port} → {wire.to.box} {wire.to.port}"
  | .error refusal => IO.println refusal.render

/--
info: The file is no design: the text is no JSON.
The file is no design: the box `a` takes a position of numbers.
The file is no design: two boxes share an id, while a wire names its boxes by id.
The file is no design: a wire joins a box that the design lacks.
The file is no design: two wires enter one input port, while an input takes one value.
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let box := "{\"id\":\"a\",\"primitive\":\"MealyMachine.make\",\"position\":{\"x\":0,\"y\":0},\
    \"parameters\":{}}"
  let wire := "{\"from\":{\"box\":\"a\",\"port\":\"machine\"},\"to\":{\"box\":\"b\",\
    \"port\":\"machine\"}}"
  let other := box.replace "\"a\"" "\"b\""
  [ "{\"boxes\":",
    "{\"boxes\":[{\"id\":\"a\",\"primitive\":\"MealyMachine.make\",\"parameters\":{}}],\
      \"wires\":[]}",
    s!"\{\"boxes\":[{box},{box}],\"wires\":[]}",
    s!"\{\"boxes\":[{box}],\"wires\":[{wire}]}",
    s!"\{\"boxes\":[{box},{other}],\"wires\":[{wire},{wire}]}"].forM fun text ↦
    match Translator.Design.read "Refused" text with
    | .ok _ => IO.println "a design"
    | .error refusal => IO.println refusal.render

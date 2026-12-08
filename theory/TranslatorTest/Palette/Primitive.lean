module

meta import Lean.Meta.Basic
meta import Palette.Primitive.Declaration

/-!
# Primitive

The module defines the checks of the primitives of the palette that a module of the core takes: a
name in camel case and one in Pascal case take their words as a title, a walker, a bundled
structure with the monad of a kind of system at the identity, takes a primitive of its constructor
without the monad among its type parameters, whose output port takes the last word of its name and
whose source of TypeScript is its constructor, and a function of a walker takes the walker as its
input port, its other parameter as a parameter, and an output port of the walker it gives, while a
function whose type parameter occurs in the type of no parameter and a declaration without a
definition refuse. In a diagram of signals, a primitive that takes no input and gives a machine
alone takes the inputs of the machine at {lit}`input`, gives its outputs at {lit}`output`, and takes
its state as the parameter {lit}`state` where the state holds more than the one value of the type of
one value, while a primitive with an input takes no ports of signals, and of the plumbing the delay
alone is marked as the delay.

## Implementation Notes

The checks compare the primitives with their expected values by {lit}`#guard_msgs` on
{lit}`#eval`, as {lit}`#guard` emits no message on success, which the linter
{option}`linter.hashCommand` of Mathlib refuses.

The checks state their module of the core by hand, so that a kind of system and a function of it
stand apart from the reading of the theory.
-/

open Translator

/-- info: ["Map output", "Mealy machine", "Behavior"] -/
#guard_msgs in
#eval ["mapOutput", "MealyMachine", "behavior"].map Palette.titleOf

/--
info: [("Walker.make",
  ["Input", "State"],
  [],
  ["walker"],
  ["structure"],
  "export const make = <Input, State>(fields: {\n/** The step. */\nreadonly structure: (state: State) => (input: Input) => HKT.Kind<Geometry.Id, never, never, never, State>;\n}): Walker<Input, State> => of(fields);"),
 ("Walker.retrace",
  ["Input", "State"],
  ["walker"],
  ["walker"],
  ["reverse"],
  "export interface Retrace {\n<Input, State>(walker: Walker<Input, State>, reverse: (input: Input) => Input): Walker<Input, State>;\n<Input>(reverse: (input: Input) => Input): <State>(walker: Walker<Input, State>) => Walker<Input, State>;\n}")]
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  let walker : Core.Reference :=
    { declaration := `Geometry.Walker, module := `Geometry.Walker, words := ["Walker"],
      takesModuleName := true }
  let walkerOf : Core.TypeTerm :=
    .named walker [.type (.parameter "Input"), .type (.parameter "State")] [[false], []]
  let module : Core.Module Core.TypeTerm Core.Argument Core.Schema := {
    module := `Geometry.Walker
    functorClass := none
    declarations := [
      .bundle walker ⟨"A walker.", []⟩ ⟨"Creates a walker.", []⟩
        (.own ⟨"Creates a walker from its fields.", []⟩ ⟨"Tells whether a value is a walker.", []⟩)
        [⟨"Input", .type, none⟩, ⟨"State", .type, none⟩,
          ⟨"Monad", .constructor,
            some (.constructor (.identity
              { declaration := `Geometry.id, module := `Geometry, words := ["id"] }))⟩]
        none
        [⟨"structure", ⟨"The step.", []⟩,
          .function [] [.mk "state" (.parameter "State")]
            (.function [] [.mk "input" (.parameter "Input")]
              (.apply (.parameter "Monad") (.parameter "State")))⟩],
      .function
        { declaration := `Geometry.Walker.retrace, module := `Geometry.Walker,
          words := ["retrace"] }
        ⟨"The walker that reverses every input.", []⟩ ["Input"] ["State"] none
        (.function [] [.mk "walker" walkerOf,
          .mk "reverse" (.function [] [.mk "input" (.parameter "Input")] (.parameter "Input"))]
          walkerOf)
        none] }
  match Palette.primitivesOf `Geometry `Geometry
      [(`Geometry.Walker, "abbrev Walker"), (`Geometry.Walker.retrace, "def Walker.retrace")]
      module with
  | .ok primitives => IO.println (repr (primitives.map fun primitive ↦
    (primitive.name, primitive.typeParameters, primitive.inputs.map (·.name),
      primitive.outputs.map (·.name), primitive.parameters.map (·.name),
      primitive.source.effect)))
  | .error refusal => Lean.throwError refusal.render

/-- error: `Geometry.Walker.drift` has no primitive in the palette, as its type parameter `Trace` occurs in the type of no port and no parameter, so no wire determines it. -/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  if let .error refusal := Palette.primitivesOf `Geometry `Geometry
      [(`Geometry.Walker.drift, "def Walker.drift")]
      { module := `Geometry.Walker, functorClass := none, declarations := [
        .function
          { declaration := `Geometry.Walker.drift, module := `Geometry.Walker, words := ["drift"] }
          ⟨"The trace of a state.", []⟩ ["State", "Trace"] [] none
          (.function [] [.mk "state" (.parameter "State")] (.parameter "Trace")) none] }
  then Lean.throwError refusal.render

/--
info: ([some (["input"], ["output"], ["factor"]), some (["input"], ["output"], ["factor", "state"]), none], ["Wiring.delay"])
-/
#guard_msgs in
#eval
  let machine := fun (state : Palette.TypeTerm) ↦
    ({ name := "machine", type := .named "MealyMachine" [.rational, .rational, state] } :
      Palette.Port)
  let primitiveOf := fun (inputs : List Palette.Port) (state : Palette.TypeTerm) ↦
    ({  name := "MealyMachine.scale", declaration := .anonymous, title := "Scale"
        description := "", typeParameters := [], inputs, outputs := [machine state]
        parameters := [{ name := "factor", type := .rational }]
        source := { lean := "", effect := "" } } : Palette.Primitive)
  let namesOf := fun (signals : Palette.Signals) ↦
    (signals.inputs.map (·.name), signals.outputs.map (·.name), signals.parameters.map (·.name))
  ([(primitiveOf [] .unit).signals?.map namesOf, (primitiveOf [] .rational).signals?.map namesOf,
    (primitiveOf [machine .unit] .unit).signals?.map namesOf],
    (Palette.plumbing.filter (·.delay)).map (·.name))

/-- error: `Geometry.Walker.drift` has no primitive in the palette, as Lean holds no range of its source. -/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  if let .error refusal := Palette.primitivesOf `Geometry `Geometry []
      { module := `Geometry.Walker, functorClass := none, declarations := [
        .function
          { declaration := `Geometry.Walker.drift, module := `Geometry.Walker, words := ["drift"] }
          ⟨"The state after a state.", []⟩ ["State"] [] none
          (.function [] [.mk "state" (.parameter "State")] (.parameter "State")) none] }
  then Lean.throwError refusal.render

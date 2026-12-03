module

meta import Translator.Target.Effect.Shape
meta import TypeScript.Print

/-!
# Shape

The module defines the checks of the idioms of Effect that a declaration of the core takes beyond
its types: the variance of a type parameter that a function takes, that a function gives, that it
both takes and gives, that a declaration takes at the variances it declares, and that occurs
nowhere; a type parameter that is a functor with its default value; and the signature of a function
as a type alias, as an interface that pipes a stream into the function with the channels {lit}`E`
and {lit}`R`, and as an interface without its first parameter, as {lit}`Function.dual` of Effect
gives it, where the function is an operation on a type. A function at the monad of Effect gives
every parameter that names the monad channels of its own, {lit}`E` and {lit}`R` and then {lit}`E2`
and {lit}`R2`, and its result their unions, and a function at a monad that is a type parameter
takes the monad as a type lambda.

## Implementation Notes

The checks compare the variances and the printed declarations with their expected values by
{lit}`#guard_msgs` on {lit}`#eval`, as {lit}`#guard` emits no message on success, which the linter
{option}`linter.hashCommand` of Mathlib refuses.
-/

open Translator Translator.Effect

/-- info: ["in", "out", "in out", "in out", ""] -/
#guard_msgs in
#eval
  let printed := fun (variance : TypeScript.Variance) ↦ match variance with
    | .contravariant => "in"
    | .covariant => "out"
    | .invariant => "in out"
    | .inferred => ""
  let function : Core.TypeTerm :=
    .function [] [.mk "input" (.parameter "Input")] (.parameter "Output")
  let pair : Core.TypeTerm :=
    .named { declaration := `Pair, module := `Pair, words := ["Pair"] }
      [.type (.parameter "First")] [[true, false]]
  (["Input", "Output", "State"].map fun parameter ↦
    printed (varianceOf parameter
      [function, .function [] [.mk "state" (.parameter "State")] (.parameter "State")])) ++
    [printed (varianceOf "First" [pair]), printed (varianceOf "Other" [function])]

/-- info: "Monad extends HKT.TypeLambda = Functor.Id" -/
#guard_msgs in
#eval
  (typeParameterOf { theory := .anonymous, mainModule := `Kind, channels := false } .inferred
    { name := "Monad", kind := .functor
      default := some (.constructor (.identity
        { declaration := `Functor.id, module := `Functor, words := ["Id"] })) }).print

/--
info: /** Gives the outputs of a system. */
export interface Outputs {
<Input, Output, E = never, R = never>(system: System, inputs: Stream.Stream<Input, E, R>): Stream.Stream<Output, E, R>;
<Input, Output>(system: System): <E = never, R = never>(inputs: Stream.Stream<Input, E, R>) => Stream.Stream<Output, E, R>;
}

/** Shifts a coordinate by an offset. */
export interface Shift {
<X>(coordinate: Coordinate<X>, offset: X): Coordinate<X>;
<X>(offset: X): (coordinate: Coordinate<X>) => Coordinate<X>;
}

/** Tells whether a value is positive. */
export type IsPositive = (value: Rational.Rational) => boolean;
-/
#guard_msgs in
#eval
  let context : Context := { theory := .anonymous, mainModule := `System, channels := false }
  let system : Core.TypeTerm :=
    .named { declaration := `System, module := `System, words := ["System"] } [] []
  let coordinate : Core.TypeTerm :=
    .named { declaration := `Coordinate, module := `System, words := ["Coordinate"] }
      [.type (.parameter "X")] [[true]]
  IO.print (TypeScript.Statement.printBlock
    [functionStatementOf context { text := "Gives the outputs of a system.", addresses := [] }
        "Outputs" ["Input", "Output"] none
        (.function []
          [.mk "system" system, .mk "inputs" (.stream (.parameter "Input"))]
          (.stream (.parameter "Output"))),
      functionStatementOf context { text := "Shifts a coordinate by an offset.", addresses := [] }
        "Shift" ["X"] none
        (.function [] [.mk "coordinate" coordinate, .mk "offset" (.parameter "X")] coordinate),
      functionStatementOf context { text := "Tells whether a value is positive.", addresses := [] }
        "IsPositive" [] none (.function [] [.mk "value" .rational] .boolean)])

/--
info: /** Joins two machines in a monad. */
export interface Join {
<Input, E, R, E2, R2>(first: Machine<Input, Effect<E, R>>, second: Machine<Input, Effect<E2, R2>>): Machine<Input, Effect<E | E2, R | R2>>;
<Input, E2, R2>(second: Machine<Input, Effect<E2, R2>>): <E, R>(first: Machine<Input, Effect<E, R>>) => Machine<Input, Effect<E | E2, R | R2>>;
}

/** Relabels the inputs of a machine in any monad. */
export interface Relabel {
<Input, Monad extends HKT.TypeLambda>(machine: Machine<Input, Monad>, label: Input): Machine<Input, Monad>;
<Input>(label: Input): <Monad extends HKT.TypeLambda>(machine: Machine<Input, Monad>) => Machine<Input, Monad>;
}
-/
#guard_msgs in
#eval
  let context : Context := { theory := .anonymous, mainModule := `System, channels := false }
  let machine := fun (monad : Core.Constructor) ↦ Core.TypeTerm.named
    { declaration := `Machine, module := `System, words := ["Machine"] }
    [.type (.parameter "Input"), .constructor monad] [[true], [true]]
  let effect : Core.Constructor := .named
    { declaration := `Effect, module := `System, words := ["Effect"] }
    [.type (.parameter "E"), .type (.parameter "R")] [[true], [true]]
  IO.print (TypeScript.Statement.printBlock
    [functionStatementOf context { text := "Joins two machines in a monad.", addresses := [] }
        "Join" ["E", "R", "Input"] (some (.computation "E" "R"))
        (.function [] [.mk "first" (machine effect), .mk "second" (machine effect)]
          (machine effect)),
      functionStatementOf context
        { text := "Relabels the inputs of a machine in any monad.", addresses := [] }
        "Relabel" ["Input", "Monad"] (some (.parameter "Monad"))
        (.function []
          [.mk "machine" (machine (.parameter "Monad")), .mk "label" (.parameter "Input")]
          (machine (.parameter "Monad")))])

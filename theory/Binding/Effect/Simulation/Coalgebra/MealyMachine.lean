/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Binding.Effect.ExportTypeScript
import Falkara.Simulation.Coalgebra.MealyMachine

/-!
# Mealy Machine

The module gives the declarations of `Falkara.Simulation.Coalgebra.MealyMachine` that the translator
writes as TypeScript their names and their comments there.

## Implementation Notes

TypeScript writes both streams of the behavior as streams of Effect, which takes a stream of inputs
that may fail or need services and passes both on to the outputs, and the behavior and the steps by
the accumulating map of Effect. A stream of Effect may end, and the translator assumes that the
accumulating map of Effect gives upon inputs that end the outputs that the behavior opens with upon
every stream that opens with them, as many as the inputs, and ends after them, which no test of a
rule checks, as no test draws inputs that fail or need services.

TypeScript writes the behavior and the steps in a monad at the monad of `EffectFunctor` alone, by
the accumulating map of Effect whose step is an effect.

The translator writes every machine that a machine maps into or that two machines compose into at
the identity monad and at the monad of `EffectFunctor`, and the map of the inputs, which applies no
operation of the monad, for every monad. TypeScript takes every one of them with its machine last,
so that a machine pipes into it.

The translator writes the machine of a function, the identity machine, and the feedback at the
identity monad and at the monad of `EffectFunctor` as well, the identity machine as a function
without parameters, as a constant of TypeScript takes no type parameters. The laws of the machine
of a function and of the identity machine in a monad, whose right sides are the computation of a
prefix rather than a stream in the monad, and the laws of the feedback, which speak of a stream that
solves an equation or of a machine upon pairs, which no test draws, take no test.
-/

export_typescript Falkara.Simulation.MealyMachine
  r"A Mealy machine, which gives from every state upon every input an output and the next state in
  a monad."
  (m → "Monad")
  constructor
    r"Creates a Mealy machine from the function that gives from every state upon every input an
    output and the next state."
  effectConstructor
    r"Creates a Mealy machine whose every step is an effect from the function that gives from
    every state upon every input the effect of an output and the next state, taking its types
    from the annotations of the parameters of the function and from the effects it gives."

export_typescript Falkara.Simulation.MealyMachine.behavior
  r"The behavior of a Mealy machine, which gives from every state upon a stream of inputs the
  stream of the outputs that the machine gives upon the inputs one after another."

export_typescript Falkara.Simulation.MealyMachine.steps
  r"The steps of a Mealy machine, which gives from every state upon a stream of inputs the stream
  of the steps that the machine takes upon the inputs one after another, each an output with the
  next state, the behavior of the machine whose output is the whole step."

export_typescript Falkara.Simulation.MealyMachine.mapOutput
  r"The machine that maps every output of a Mealy machine by a function, upon the state space of
  the machine."
  effect
    r"The machine that maps every output of a Mealy machine whose every step is an effect by a
    function, upon the state space of the machine."

export_typescript Falkara.Simulation.MealyMachine.mapInput
  r"The machine that maps every input by a function before a Mealy machine takes it, upon the
  state space of the machine."
  (m → "Monad")

export_typescript Falkara.Simulation.MealyMachine.series
  r"The machine that feeds every output of a Mealy machine into another as its input, upon the
  pairs of the states of the two machines."
  effect
    r"The machine that feeds every output of a Mealy machine whose every step is an effect into
    another as its input, upon the pairs of the states of the two machines, running the effect of
    the first machine before the effect of the second."

export_typescript Falkara.Simulation.MealyMachine.parallel
  r"The machine that runs two Mealy machines side by side, each upon its part of every input, upon
  the pairs of the states of the two machines."
  effect
    r"The machine that runs two Mealy machines whose every step is an effect side by side, each
    upon its part of every input, upon the pairs of the states of the two machines, running the
    effect of the first machine before the effect of the second."

export_typescript Falkara.Simulation.MealyMachine.ofFunction
  r"The machine that gives upon every input the value of a function at the input, upon a state
  that holds nothing."
  effect
    r"The machine whose every step is an effect that gives upon every input the value of a
    function at the input and fails with nothing, upon a state that holds nothing."

export_typescript Falkara.Simulation.MealyMachine.identity
  r"The machine that gives every input as its output, upon a state that holds nothing."
  effect
    r"The machine whose every step is an effect that gives every input as its output and fails
    with nothing, upon a state that holds nothing."

export_typescript Falkara.Simulation.MealyMachine.add
  r"The machine that adds the two components of every input, upon a state that holds nothing."
  effect
    r"The machine whose every step is an effect that adds the two components of every input and
    fails with nothing, upon a state that holds nothing."

export_typescript Falkara.Simulation.MealyMachine.scale
  r"The machine that multiplies every input by a factor, upon a state that holds nothing."
  effect
    r"The machine whose every step is an effect that multiplies every input by a factor and fails
    with nothing, upon a state that holds nothing."

export_typescript Falkara.Simulation.MealyMachine.feedback
  r"The machine that feeds the second part of every output of a Mealy machine back as the second
  part of its next input, upon the pairs of a state of the machine and the value fed back, so the
  first value fed back is a part of the state that it starts from."
  effect
    r"The machine that feeds the second part of every output of a Mealy machine whose every step
    is an effect back as the second part of its next input, upon the pairs of a state of the
    machine and the value fed back, so the first value fed back is a part of the state that it
    starts from."

export_typescript Falkara.Simulation.MealyMachine.behaviorM
  r"The behavior of a Mealy machine in a monad, which gives from every state upon a stream of
  inputs the stream in the monad of the outputs that the machine gives upon the inputs one after
  another."
  effect
    r"The behavior of a Mealy machine whose every step is an effect, which gives from every state
    upon a stream of inputs the stream of the outputs that the machine gives upon the inputs one
    after another, and fails where a step or the inputs fail."

export_typescript Falkara.Simulation.MealyMachine.stepsM
  r"The steps of a Mealy machine in a monad, which gives from every state upon a stream of inputs
  the stream in the monad of the steps that the machine takes upon the inputs one after another,
  each an output with the next state."
  effect
    r"The steps of a Mealy machine whose every step is an effect, which gives from every state
    upon a stream of inputs the stream of the steps that the machine takes upon the inputs one
    after another, each an output with the next state, and fails where a step or the inputs
    fail."

export_typescript Falkara.Simulation.MealyMachine.behaviorM_eq_map_stepsM
  r"Running a Mealy machine whose every step is an effect gives the outputs of its steps, and the
  same failure."

export_typescript Falkara.Simulation.MealyMachine.behaviorM_mapOutput
  r"Running a Mealy machine whose every step is an effect with mapped outputs gives the outputs
  of running it, mapped, and the same failure."

export_typescript Falkara.Simulation.MealyMachine.behaviorM_mapInput
  r"Running a Mealy machine whose every step is an effect with mapped inputs gives what running
  it upon the mapped inputs gives, and the same failure."

export_typescript Falkara.Simulation.MealyMachine.behaviorM_ofFunction_series
  r"Running the machine of a function in series with a Mealy machine whose every step is an
  effect gives what running the machine with inputs mapped by the function gives, and the same
  failure."

export_typescript Falkara.Simulation.MealyMachine.behaviorM_series_ofFunction
  r"Running a Mealy machine whose every step is an effect in series with the machine of a
  function gives what running the machine with outputs mapped by the function gives, and the same
  failure."

export_typescript Falkara.Simulation.MealyMachine.behaviorM_identity_series
  r"Running the identity machine in series with a Mealy machine whose every step is an effect
  gives what running the machine gives, and the same failure."

export_typescript Falkara.Simulation.MealyMachine.behaviorM_series_identity
  r"Running a Mealy machine whose every step is an effect in series with the identity machine
  gives what running the machine gives, and the same failure."

export_typescript Falkara.Simulation.MealyMachine.behaviorM_series_assoc
  r"Running three Mealy machines whose every step is an effect in series gives the same outputs
  and the same failure whichever two of them are put in series first."

export_typescript Falkara.Simulation.MealyMachine.behavior_eq
  r"Running a Mealy machine upon inputs gives first its output upon the first input and then what
  running it from the next state gives upon the rest of the inputs."

export_typescript Falkara.Simulation.MealyMachine.steps_eq
  r"Running the steps of a Mealy machine upon inputs gives first its step upon the first input
  and then what running them from the next state gives upon the rest of the inputs."

export_typescript Falkara.Simulation.MealyMachine.behavior_eq_map_steps
  r"Running a Mealy machine gives the outputs of its steps."

export_typescript Falkara.Simulation.MealyMachine.behavior_mapOutput
  r"Running a Mealy machine with mapped outputs gives the outputs of running it, mapped."

export_typescript Falkara.Simulation.MealyMachine.behavior_mapInput
  r"Running a Mealy machine with mapped inputs gives what running it upon the mapped inputs
  gives."

export_typescript Falkara.Simulation.MealyMachine.behavior_series
  r"Running two Mealy machines in series gives what running the second upon the outputs of the
  first gives."

export_typescript Falkara.Simulation.MealyMachine.behavior_parallel
  r"Running two Mealy machines side by side gives the pairs of what each gives upon its part of
  the inputs."

export_typescript Falkara.Simulation.MealyMachine.behavior_ofFunction
  r"Running the machine of a function gives the value of the function at every input."

export_typescript Falkara.Simulation.MealyMachine.behavior_identity
  r"Running the identity machine gives the inputs as they are."

export_typescript Falkara.Simulation.MealyMachine.behavior_add
  r"Running the machine of the sum gives the sum of the two components of every input."

export_typescript Falkara.Simulation.MealyMachine.behavior_scale
  r"Running the machine of the product with a factor gives every input times the factor."

export_typescript Falkara.Simulation.MealyMachine.behavior_identity_series
  r"Running the identity machine in series with a Mealy machine gives what running the machine
  gives."

export_typescript Falkara.Simulation.MealyMachine.behavior_series_identity
  r"Running a Mealy machine in series with the identity machine gives what running the machine
  gives."

export_typescript Falkara.Simulation.MealyMachine.behavior_ofFunction_series
  r"Running the machine of a function in series with a Mealy machine gives what running the
  machine with inputs mapped by the function gives."

export_typescript Falkara.Simulation.MealyMachine.behavior_series_ofFunction
  r"Running a Mealy machine in series with the machine of a function gives what running the
  machine with outputs mapped by the function gives."

export_typescript Falkara.Simulation.MealyMachine.behavior_series_assoc
  r"Running three Mealy machines in series gives the same outputs whichever two of them are put
  in series first."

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

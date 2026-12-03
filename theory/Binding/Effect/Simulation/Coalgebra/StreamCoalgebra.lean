/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Binding.Effect.ExportTypeScript
import Falkara.Simulation.Coalgebra.StreamCoalgebra

/-!
# Stream Coalgebra

The module gives the declarations of {module}`Falkara.Simulation.Coalgebra.StreamCoalgebra` that
the translator writes as TypeScript their names and their comments there.

## Implementation Notes

TypeScript writes the steps of a coalgebra in the identity monad as values alone, and the behavior
as a stream of Effect. The inputs of the Mealy machine of a coalgebra, of the type with one value,
take the type {lit}`void` in TypeScript.
-/

export_typescript Falkara.Simulation.StreamCoalgebra
  r"A stream coalgebra, which gives from every state an output and the next state in a monad."
  (m → "Monad")
  constructor
    r"Creates a stream coalgebra from the function that gives from every state an output and the
    next state."
  effectConstructor
    r"Creates a stream coalgebra whose every step is an effect from the function that gives from
    every state the effect of an output and the next state, taking its types from the
    annotations of the parameters of the function and from the effects it gives."

export_typescript Falkara.Simulation.StreamCoalgebra.behavior
  r"The behavior of a stream coalgebra, which gives from every state the stream of the outputs
  that the coalgebra gives from the state on."

export_typescript Falkara.Simulation.StreamCoalgebra.steps
  r"The steps of a stream coalgebra, which gives from every state the stream of the steps that the
  coalgebra takes from the state on, each an output with the next state, the behavior of the
  coalgebra whose output is the whole step."

export_typescript Falkara.Simulation.StreamCoalgebra.mapOutput
  r"The coalgebra that maps every output of a stream coalgebra by a function, upon the state space
  of the coalgebra."
  effect
    r"The coalgebra that maps every output of a stream coalgebra whose every step is an effect by
    a function, upon the state space of the coalgebra."

export_typescript Falkara.Simulation.StreamCoalgebra.toMealyMachine
  r"The Mealy machine that a stream coalgebra runs as, which takes inputs that carry nothing and
  gives upon every one of them the step of the coalgebra, upon the state space of the coalgebra."
  (m → "Monad")

export_typescript Falkara.Simulation.StreamCoalgebra.behaviorM
  r"The behavior of a stream coalgebra in a monad, which gives from every state the stream in the
  monad of the outputs that the coalgebra gives from the state on."
  effect
    r"The behavior of a stream coalgebra whose every step is an effect, which gives from every
    state the stream of the outputs that the coalgebra gives from the state on, and fails where a
    step fails."

export_typescript Falkara.Simulation.StreamCoalgebra.stepsM
  r"The steps of a stream coalgebra in a monad, which gives from every state the stream in the
  monad of the steps that the coalgebra takes from the state on, each an output with the next
  state."
  effect
    r"The steps of a stream coalgebra whose every step is an effect, which gives from every state
    the stream of the steps that the coalgebra takes from the state on, each an output with the
    next state, and fails where a step fails."

export_typescript Falkara.Simulation.StreamCoalgebra.behaviorM_eq_map_stepsM
  r"Running a stream coalgebra whose every step is an effect gives the outputs of its steps, and
  the same failure."

export_typescript Falkara.Simulation.StreamCoalgebra.behaviorM_mapOutput
  r"Running a stream coalgebra whose every step is an effect with mapped outputs gives the
  outputs of running it, mapped, and the same failure."

export_typescript Falkara.Simulation.StreamCoalgebra.behaviorM_toMealyMachine
  r"Running the Mealy machine of a stream coalgebra whose every step is an effect upon any inputs
  gives what running the coalgebra gives, and the same failure."

export_typescript Falkara.Simulation.StreamCoalgebra.behavior_eq
  r"Running a stream coalgebra from a state gives first the output of the state and then what
  running it from the next state gives."

export_typescript Falkara.Simulation.StreamCoalgebra.steps_eq
  r"Running the steps of a stream coalgebra from a state gives first the step from the state and
  then what running them from the next state gives."

export_typescript Falkara.Simulation.StreamCoalgebra.behavior_eq_map_steps
  r"Running a stream coalgebra gives the outputs of its steps."

export_typescript Falkara.Simulation.StreamCoalgebra.behavior_mapOutput
  r"Running a stream coalgebra with mapped outputs gives the outputs of running it, mapped."

export_typescript Falkara.Simulation.StreamCoalgebra.behavior_toMealyMachine
  r"Running the Mealy machine of a stream coalgebra upon any inputs gives what running the
  coalgebra gives."

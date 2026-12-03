/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Binding.Effect.ExportTypeScript
import Falkara.Simulation.Coalgebra.ResumptionCoalgebra

/-!
# Resumption Coalgebra

The module gives the declarations of {module}`Falkara.Simulation.Coalgebra.ResumptionCoalgebra`
that the translator writes as TypeScript their names and their comments there.

## Implementation Notes

The result of a resumption coalgebra takes the type parameter {lit}`Done` in TypeScript, as Effect
names the value that a channel ends with, and the step takes {lit}`Result.Result` of Effect, which
succeeds with an output and the next state and fails with the result, as a coalgebra of the functor
either goes on or ends. The channel takes its name from the channel of Effect, which emits the
outputs and ends with the result.
-/

export_typescript Falkara.Simulation.ResumptionCoalgebra
  r"A resumption coalgebra, which gives from every state either a result or an output and the next
  state in a monad."
  (m → "Monad")
  constructor
    r"Creates a resumption coalgebra from the function that gives from every state either a
    result or an output and the next state."
  effectConstructor
    r"Creates a resumption coalgebra whose every step is an effect from the function that gives
    from every state the effect of either a result or an output and the next state, taking its
    types from the annotations of the parameters of the function and from the effects it
    gives."

export_typescript Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra
  r"The sequence coalgebra that a resumption coalgebra runs as without its result, which gives
  nothing where the resumption coalgebra gives a result, upon the state space of the coalgebra."
  effect
    r"The sequence coalgebra that a resumption coalgebra whose every step is an effect runs as
    without its result, which gives nothing where the resumption coalgebra gives a result, upon
    the state space of the coalgebra."

export_typescript Falkara.Simulation.ResumptionCoalgebra.behavior
  r"The behavior of a resumption coalgebra, which gives from every state the sequence of the
  outputs that the coalgebra gives from the state on until it gives a result."

export_typescript Falkara.Simulation.ResumptionCoalgebra.steps
  r"The steps of a resumption coalgebra, which gives from every state the sequence of the steps
  that the coalgebra takes from the state on until it gives a result, each an output with the next
  state."

export_typescript Falkara.Simulation.ResumptionCoalgebra.behaviorM
  r"The behavior of a resumption coalgebra in a monad, which gives from every state the stream in
  the monad of the outputs that the coalgebra gives from the state on until it gives a result."
  effect
    r"The behavior of a resumption coalgebra whose every step is an effect, which gives from
    every state the sequence of the outputs that the coalgebra gives from the state on until it
    gives a result, and fails where a step fails."

export_typescript Falkara.Simulation.ResumptionCoalgebra.stepsM
  r"The steps of a resumption coalgebra in a monad, which gives from every state the stream in the
  monad of the steps that the coalgebra takes from the state on until it gives a result, each an
  output with the next state."
  effect
    r"The steps of a resumption coalgebra whose every step is an effect, which gives from every
    state the sequence of the steps that the coalgebra takes from the state on until it gives a
    result, each an output with the next state, and fails where a step fails."

export_typescript Falkara.Simulation.ResumptionCoalgebra.channel
  r"The channel of a resumption coalgebra, which emits from every state the outputs that the
  coalgebra gives from the state on and ends with the result that the coalgebra gives at last."

export_typescript Falkara.Simulation.ResumptionCoalgebra.channelM
  r"The channel of a resumption coalgebra in a monad, which emits from every state the outputs
  that the coalgebra gives from the state on and ends with the result that the coalgebra gives at
  last."
  effect
    r"The channel of a resumption coalgebra whose every step is an effect, which emits from every
    state the outputs that the coalgebra gives from the state on, ends with the result that the
    coalgebra gives at last, and fails where a step fails."

export_typescript Falkara.Simulation.ResumptionCoalgebra.channelM_outputs
  r"The outputs of the channel of a resumption coalgebra whose every step is an effect are what
  running it gives, and the same failure."

export_typescript Falkara.Simulation.ResumptionCoalgebra.channel_outputs
  r"The outputs of the channel of a resumption coalgebra are what running it gives."

export_typescript Falkara.Simulation.ResumptionCoalgebra.behavior_eq_map_steps
  r"Running a resumption coalgebra gives the outputs of its steps."

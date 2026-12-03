/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Binding.Effect.ExportTypeScript
import Falkara.Simulation.Coalgebra.SequenceCoalgebra

/-!
# Sequence Coalgebra

The module gives the declarations of {module}`Falkara.Simulation.Coalgebra.SequenceCoalgebra` that
the translator writes as TypeScript their names and their comments there.

## Implementation Notes

TypeScript writes the sequence of the behavior as a stream of Effect, which ends where the sequence
does.
-/

export_typescript Falkara.Simulation.SequenceCoalgebra
  r"A sequence coalgebra, which gives from every state either nothing or an output and the next
  state in a monad."
  (m → "Monad")
  constructor
    r"Creates a sequence coalgebra from the function that gives from every state either nothing
    or an output and the next state."
  effectConstructor
    r"Creates a sequence coalgebra whose every step is an effect from the function that gives from
    every state the effect of either nothing or an output and the next state, taking its types
    from the annotations of the parameters of the function and from the effects it gives."

export_typescript Falkara.Simulation.SequenceCoalgebra.behavior
  r"The behavior of a sequence coalgebra, which gives from every state the sequence of the outputs
  that the coalgebra gives from the state on until it gives nothing."

export_typescript Falkara.Simulation.SequenceCoalgebra.steps
  r"The steps of a sequence coalgebra, which gives from every state the sequence of the steps that
  the coalgebra takes from the state on until it gives nothing, each an output with the next
  state, the behavior of the coalgebra whose output is the whole step."

export_typescript Falkara.Simulation.SequenceCoalgebra.mapOutput
  r"The coalgebra that maps every output of a sequence coalgebra by a function, upon the state
  space of the coalgebra."
  effect
    r"The coalgebra that maps every output of a sequence coalgebra whose every step is an effect
    by a function, upon the state space of the coalgebra."

export_typescript Falkara.Simulation.SequenceCoalgebra.behaviorM
  r"The behavior of a sequence coalgebra in a monad, which gives from every state the stream in
  the monad of the outputs that the coalgebra gives from the state on until it gives nothing."
  effect
    r"The behavior of a sequence coalgebra whose every step is an effect, which gives from every
    state the sequence of the outputs that the coalgebra gives from the state on until it gives
    nothing, and fails where a step fails."

export_typescript Falkara.Simulation.SequenceCoalgebra.stepsM
  r"The steps of a sequence coalgebra in a monad, which gives from every state the stream in the
  monad of the steps that the coalgebra takes from the state on until it gives nothing, each an
  output with the next state."
  effect
    r"The steps of a sequence coalgebra whose every step is an effect, which gives from every
    state the sequence of the steps that the coalgebra takes from the state on until it gives
    nothing, each an output with the next state, and fails where a step fails."

export_typescript Falkara.Simulation.SequenceCoalgebra.behaviorM_eq_map_stepsM
  r"Running a sequence coalgebra whose every step is an effect gives the outputs of its steps, and
  the same failure."

export_typescript Falkara.Simulation.SequenceCoalgebra.behaviorM_mapOutput
  r"Running a sequence coalgebra whose every step is an effect with mapped outputs gives the
  outputs of running it, mapped, and the same failure."

export_typescript Falkara.Simulation.SequenceCoalgebra.behavior_eq
  r"Running a sequence coalgebra gives nothing where its structure gives nothing, and otherwise
  the output of its structure and then what running it from the next state gives."

export_typescript Falkara.Simulation.SequenceCoalgebra.steps_eq
  r"Running the steps of a sequence coalgebra gives nothing where its structure gives nothing,
  and otherwise the step of its structure and then what running them from the next state gives."

export_typescript Falkara.Simulation.SequenceCoalgebra.behavior_eq_map_steps
  r"Running a sequence coalgebra gives the outputs of its steps."

export_typescript Falkara.Simulation.SequenceCoalgebra.behavior_mapOutput
  r"Running a sequence coalgebra with mapped outputs gives the outputs of running it, mapped."

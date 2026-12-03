/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Binding.Effect.ExportTypeScript
import Falkara.Simulation.Coalgebra.DeterministicAutomaton

/-!
# Deterministic Automaton

The module gives the declarations of {module}`Falkara.Simulation.Coalgebra.DeterministicAutomaton`
that the translator writes as TypeScript their names and their comments there.

## Implementation Notes

TypeScript writes both streams of the behavior as streams of Effect, which takes a stream of inputs
that may fail or need services and passes both on to the outputs, and the behavior by the scan of
Effect. A stream of Effect may end, and the translator assumes that the scan of Effect gives upon
inputs that end the prefix that
{name}`Falkara.Simulation.DeterministicAutomaton.take_behavior_append` states and ends after it,
which no test of a rule checks.
-/

export_typescript Falkara.Simulation.DeterministicAutomaton
  r"A deterministic automaton, which gives from every state an output and the next state upon
  every input in a monad."
  (m → "Monad")
  constructor
    r"Creates a deterministic automaton from the function that gives from every state an output
    and the next state upon every input."
  effectConstructor
    r"Creates a deterministic automaton whose every transition is an effect from the function
    that gives from every state an output and the effect of the next state upon every input,
    taking its types from the annotations of the parameters of the function and from the effects
    it gives."

export_typescript Falkara.Simulation.DeterministicAutomaton.behavior
  r"The behavior of a deterministic automaton, which gives from every state upon a stream of
  inputs the stream of the outputs of the state and of every state that the inputs lead to one
  after another."

export_typescript Falkara.Simulation.DeterministicAutomaton.mapOutput
  r"The automaton that maps every output of a deterministic automaton by a function, upon the
  state space of the automaton."
  (m → "Monad")

export_typescript Falkara.Simulation.DeterministicAutomaton.mapInput
  r"The automaton that maps every input by a function before a deterministic automaton takes it,
  upon the state space of the automaton."
  (m → "Monad")

export_typescript Falkara.Simulation.DeterministicAutomaton.toMealyMachine
  r"The Mealy machine that a deterministic automaton runs as, which gives upon every input the
  output of the state and the state that the input leads to, upon the state space of the
  automaton."
  effect
    r"The Mealy machine that a deterministic automaton whose every transition is an effect runs
    as, which gives upon every input the output of the state and the state that the input leads
    to, upon the state space of the automaton."

export_typescript Falkara.Simulation.DeterministicAutomaton.behaviorM
  r"The behavior of a deterministic automaton in a monad, which gives from every state upon a
  stream of inputs the stream in the monad of the outputs of the state and of every state that
  the inputs lead to one after another."
  effect
    r"The behavior of a deterministic automaton whose every transition is an effect, which gives
    from every state upon a stream of inputs the stream of the outputs of the state and of every
    state that the inputs lead to one after another, and fails where a transition or the inputs
    fail."

export_typescript Falkara.Simulation.DeterministicAutomaton.behaviorM_mapOutput
  r"Running a deterministic automaton whose every transition is an effect with mapped outputs
  gives the outputs of running it, mapped, and the same failure."

export_typescript Falkara.Simulation.DeterministicAutomaton.behaviorM_mapInput
  r"Running a deterministic automaton whose every transition is an effect with mapped inputs
  gives what running it upon the mapped inputs gives, and the same failure."

export_typescript Falkara.Simulation.DeterministicAutomaton.behavior_eq
  r"Running a deterministic automaton upon inputs gives first the output of its state and then
  what running it from the state that the first input leads to gives upon the rest of the
  inputs."

export_typescript Falkara.Simulation.DeterministicAutomaton.behavior_mapOutput
  r"Running a deterministic automaton with mapped outputs gives the outputs of running it,
  mapped."

export_typescript Falkara.Simulation.DeterministicAutomaton.behavior_mapInput
  r"Running a deterministic automaton with mapped inputs gives what running it upon the mapped
  inputs gives."

export_typescript Falkara.Simulation.DeterministicAutomaton.behavior_toMealyMachine
  r"Running the Mealy machine of a deterministic automaton gives what running the automaton
  gives."

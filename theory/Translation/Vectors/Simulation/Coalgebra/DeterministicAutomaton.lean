/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Simulation.Coalgebra.DeterministicAutomaton

import Translation.Command

/-!
# Deterministic Automaton

The module gives every function of {module}`Falkara.Simulation.Coalgebra.DeterministicAutomaton`
that the binding exports a vector: a closed declaration that applies the function to values, whose
value the kernel of Lean computes, against which a target checks the function that it writes from
the definition.

## Implementation Notes

A vector observes an automaton as a vector of a Mealy machine observes the machine, by its first
three outputs at the identity monad and by the results of the prefixes of every count up to four in
the model of the computations.

The automaton of a vector gives twice its state as its output and the sum of its state and the
input as its next state, from 1, so that a target that gives the output of the next state rather
than of the state, or that swaps the state and the input, fails its vector. In the model of the
computations its input is an option, and it fails with its state upon an input that holds none.
-/

@[expose] public section

namespace Falkara.Translation.Vectors.Simulation.DeterministicAutomaton

open Falkara.Simulation

/-- The outputs of the automaton of doubled sums from 1 upon 1, 2, and then 3 without end. -/
def behavior : Stream' Rat :=
  Falkara.Simulation.DeterministicAutomaton.behavior
    ({ V := Rat
       str := TypeCat.ofHom fun state ↦ (state * 2, TypeCat.ofHom fun input ↦ state + input) } :
      DeterministicAutomaton Rat Rat)
    (1 : Rat) (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3)))

/-- The outputs of the automaton of doubled sums from 1, each less 1, upon 1, 2, and then 3 without
end. -/
def mapOutput : Stream' Rat :=
  Falkara.Simulation.DeterministicAutomaton.behavior
    (Falkara.Simulation.DeterministicAutomaton.mapOutput
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ (state * 2, TypeCat.ofHom fun input ↦ state + input) } :
        DeterministicAutomaton Rat Rat)
      fun output ↦ output - 1)
    (1 : Rat) (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3)))

/-- The outputs of the automaton of doubled sums from 1 upon 1, 2, and then 3 without end, each
tripled before the automaton takes it. -/
def mapInput : Stream' Rat :=
  Falkara.Simulation.DeterministicAutomaton.behavior
    (Falkara.Simulation.DeterministicAutomaton.mapInput
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ (state * 2, TypeCat.ofHom fun input ↦ state + input) } :
        DeterministicAutomaton Rat Rat)
      fun input ↦ input * 3)
    (1 : Rat) (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3)))

/-- The outputs of the machine of the automaton of doubled sums from 1 upon 1, 2, and then 3 without
end. -/
def toMealyMachine : Stream' Rat :=
  Falkara.Simulation.MealyMachine.behavior
    (Falkara.Simulation.DeterministicAutomaton.toMealyMachine
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ (state * 2, TypeCat.ofHom fun input ↦ state + input) } :
        DeterministicAutomaton Rat Rat))
    (1 : Rat) (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3)))

/-- The outputs of the automaton of doubled sums from 1 whose every transition is a computation upon
1, 2, and then none, which fails with its state upon none. -/
def behaviorM : MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.DeterministicAutomaton.behaviorM
    ({ V := Rat
       str := TypeCat.ofHom fun state ↦
         (state * 2, TypeCat.ofHom fun (input : Option Rat) ↦
           ((input.map fun number ↦ (pure (state + number) : ReaderT PUnit (Except Rat) Rat)).getD
             (throw state) : ReaderT PUnit (Except Rat) Rat)) } :
      DeterministicAutomaton (Option Rat) Rat (ReaderT PUnit (Except Rat)))
    (1 : Rat) (Stream'.cons (some 1) (Stream'.cons (some 2) (Stream'.const none)))

/-- The outputs of the machine of the automaton of doubled sums from 1 whose every transition is a
computation upon 1, 2, and then none, which fails with its state upon none. -/
def toMealyMachineEffect : MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.MealyMachine.behaviorM
    (Falkara.Simulation.DeterministicAutomaton.toMealyMachine
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦
           (state * 2, TypeCat.ofHom fun (input : Option Rat) ↦
             ((input.map fun number ↦
                 (pure (state + number) : ReaderT PUnit (Except Rat) Rat)).getD
               (throw state) : ReaderT PUnit (Except Rat) Rat)) } :
        DeterministicAutomaton (Option Rat) Rat (ReaderT PUnit (Except Rat))))
    (1 : Rat) (Stream'.cons (some 1) (Stream'.cons (some 2) (Stream'.const none)))

end Falkara.Translation.Vectors.Simulation.DeterministicAutomaton

translation_vector Falkara.Simulation.DeterministicAutomaton.behavior
  Falkara.Translation.Vectors.Simulation.DeterministicAutomaton.behavior
translation_vector Falkara.Simulation.DeterministicAutomaton.mapOutput
  Falkara.Translation.Vectors.Simulation.DeterministicAutomaton.mapOutput
translation_vector Falkara.Simulation.DeterministicAutomaton.mapInput
  Falkara.Translation.Vectors.Simulation.DeterministicAutomaton.mapInput
translation_vector Falkara.Simulation.DeterministicAutomaton.toMealyMachine
  Falkara.Translation.Vectors.Simulation.DeterministicAutomaton.toMealyMachine
translation_vector Falkara.Simulation.DeterministicAutomaton.toMealyMachine
  Falkara.Translation.Vectors.Simulation.DeterministicAutomaton.toMealyMachineEffect
translation_vector Falkara.Simulation.DeterministicAutomaton.behaviorM
  Falkara.Translation.Vectors.Simulation.DeterministicAutomaton.behaviorM

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Simulation.Coalgebra.StreamCoalgebra

import Translation.Command

/-!
# Stream Coalgebra

The module gives every function of {module}`Falkara.Simulation.Coalgebra.StreamCoalgebra` that the
binding exports a vector: a closed declaration that applies the function to values, whose value the
kernel of Lean computes, against which a target checks the function that it writes from the
definition.

## Implementation Notes

A vector observes a coalgebra as a vector of a Mealy machine observes the machine, by its first
three outputs at the identity monad and by the results of the prefixes of every count up to four in
the model of the computations, and a step as the pair of its fields.

The coalgebra of a vector at the identity monad gives the square of its state and the next number,
so that a target that swaps the output and the next state fails its vector. In the model of the
computations its state is three options, of which every step gives the number of the first and moves
the others first, the last staying, and fails with 7 once the first holds none, after two outputs,
as the vectors of the streams of the primitives in that model do. The last option holds none from
the start, so a step names no option that holds none, of which a target would infer no type.
-/

@[expose] public section

namespace Falkara.Translation.Vectors.Simulation.StreamCoalgebra

open Falkara.Simulation

/-- The outputs of the coalgebra of the squares from 0 on. -/
def behavior : Stream' Rat :=
  Falkara.Simulation.StreamCoalgebra.behavior
    ({ V := Rat
       str := TypeCat.ofHom fun state ↦ (state * state, state + 1) } : StreamCoalgebra Rat)
    (0 : Rat)

/-- The steps of the coalgebra of the squares from 0 on, each as the pair of its output and its next
state. -/
def steps : Stream' (Rat × Rat) :=
  Stream'.map (fun (step : (binaryProductFunctor.obj Rat).obj Rat) ↦ (step.1, step.2))
    (Falkara.Simulation.StreamCoalgebra.steps
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ (state * state, state + 1) } : StreamCoalgebra Rat)
      (0 : Rat))

/-- The outputs of the coalgebra of the squares from 0 on, each less 1. -/
def mapOutput : Stream' Rat :=
  Falkara.Simulation.StreamCoalgebra.behavior
    (Falkara.Simulation.StreamCoalgebra.mapOutput
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ (state * state, state + 1) } : StreamCoalgebra Rat)
      fun output ↦ output - 1)
    (0 : Rat)

/-- The outputs of the machine of the coalgebra of the squares from 0 on, upon inputs that hold
nothing. -/
def toMealyMachine : Stream' Rat :=
  Falkara.Simulation.MealyMachine.behavior
    (Falkara.Simulation.StreamCoalgebra.toMealyMachine
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ (state * state, state + 1) } : StreamCoalgebra Rat))
    (0 : Rat) (Stream'.const PUnit.unit)

/-- The outputs of the coalgebra whose every step is a computation of the numbers of three options,
which fails once the first holds none. -/
def behaviorM : MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.StreamCoalgebra.behaviorM
    ({ V := Option Rat × Option Rat × Option Rat
       str := TypeCat.ofHom
         fun (state : Option Rat × Option Rat × Option Rat) ↦
           ((fun (number : Rat) ↦ (number, state.2.1, state.2.2, state.2.2)) <$>
             (state.1.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
               (throw 7) :
             ReaderT PUnit (Except Rat)
               ((binaryProductFunctor.obj Rat).obj (Option Rat × Option Rat × Option Rat))) } :
      StreamCoalgebra Rat (ReaderT PUnit (Except Rat)))
    (some 1, some 2, none)

/-- The steps of the coalgebra whose every step is a computation of the numbers of three options,
each as the pair of its output and the number that the first option of its next state holds, or
0, which fail once the first option holds none. -/
def stepsM : MonadicStream (ReaderT PUnit (Except Rat)) (Rat × Rat) :=
  MonadicStream.map
    (fun (step : (binaryProductFunctor.obj Rat).obj (Option Rat × Option Rat × Option Rat)) ↦
      (step.1, step.2.1.getD 0))
    (Falkara.Simulation.StreamCoalgebra.stepsM
      ({ V := Option Rat × Option Rat × Option Rat
         str := TypeCat.ofHom
           fun (state : Option Rat × Option Rat × Option Rat) ↦
             ((fun (number : Rat) ↦ (number, state.2.1, state.2.2, state.2.2)) <$>
               (state.1.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
                 (throw 7) :
               ReaderT PUnit (Except Rat)
                 ((binaryProductFunctor.obj Rat).obj (Option Rat × Option Rat × Option Rat))) } :
        StreamCoalgebra Rat (ReaderT PUnit (Except Rat)))
      (some 1, some 2, none))

/-- The outputs of the coalgebra whose every step is a computation of the numbers of three options,
each tripled, which fail once the first option holds none. -/
def mapOutputEffect : MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.StreamCoalgebra.behaviorM
    (Falkara.Simulation.StreamCoalgebra.mapOutput
      ({ V := Option Rat × Option Rat × Option Rat
         str := TypeCat.ofHom
           fun (state : Option Rat × Option Rat × Option Rat) ↦
             ((fun (number : Rat) ↦ (number, state.2.1, state.2.2, state.2.2)) <$>
               (state.1.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
                 (throw 7) :
               ReaderT PUnit (Except Rat)
                 ((binaryProductFunctor.obj Rat).obj (Option Rat × Option Rat × Option Rat))) } :
        StreamCoalgebra Rat (ReaderT PUnit (Except Rat)))
      fun output ↦ output * 3)
    (some 1, some 2, none)

end Falkara.Translation.Vectors.Simulation.StreamCoalgebra

translation_vector Falkara.Simulation.StreamCoalgebra.behavior
  Falkara.Translation.Vectors.Simulation.StreamCoalgebra.behavior
translation_vector Falkara.Simulation.StreamCoalgebra.steps
  Falkara.Translation.Vectors.Simulation.StreamCoalgebra.steps
translation_vector Falkara.Simulation.StreamCoalgebra.mapOutput
  Falkara.Translation.Vectors.Simulation.StreamCoalgebra.mapOutput
translation_vector Falkara.Simulation.StreamCoalgebra.mapOutput
  Falkara.Translation.Vectors.Simulation.StreamCoalgebra.mapOutputEffect
translation_vector Falkara.Simulation.StreamCoalgebra.toMealyMachine
  Falkara.Translation.Vectors.Simulation.StreamCoalgebra.toMealyMachine
translation_vector Falkara.Simulation.StreamCoalgebra.behaviorM
  Falkara.Translation.Vectors.Simulation.StreamCoalgebra.behaviorM
translation_vector Falkara.Simulation.StreamCoalgebra.stepsM
  Falkara.Translation.Vectors.Simulation.StreamCoalgebra.stepsM

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Simulation.Coalgebra.SequenceCoalgebra

import Translation.Command

/-!
# Sequence Coalgebra

The module gives every function of {module}`Falkara.Simulation.Coalgebra.SequenceCoalgebra` that
the binding exports a vector: a closed declaration that applies the function to values, whose value
the kernel of Lean computes, against which a target checks the function that it writes from the
definition.

## Implementation Notes

A vector observes a coalgebra as a vector of a Mealy machine observes the machine, by its outputs
at the identity monad, every one of them as the sequence ends before three, and by the results of
the prefixes of every count up to four in the model of the computations, and a step as the pair of
its output and the number that the first option of its next state holds, or 0.

The state of the coalgebra of a vector is three options, of which every step gives the number of the
first and moves the others first, the last staying: at the identity monad the coalgebra ends once
the first holds none, after two outputs, so that a target that ends a step early or late fails its
vector, and in the model of the computations it fails with 7 there instead, as the vectors of the
streams of the primitives in that model do. The last option holds none from the start, so a step
names no option that holds none, of which a target would infer no type.
-/

@[expose] public section

namespace Falkara.Translation.Vectors.Simulation.SequenceCoalgebra

open Falkara.Simulation

/-- The outputs of the coalgebra of the numbers of three options, which ends once the first holds
none. -/
def behavior : Stream'.Seq Rat :=
  Falkara.Simulation.SequenceCoalgebra.behavior
    ({ V := Option Rat × Option Rat × Option Rat
       str := TypeCat.ofHom
         fun (state : Option Rat × Option Rat × Option Rat) ↦
           state.1.map fun number ↦ (number, state.2.1, state.2.2, state.2.2) } :
      SequenceCoalgebra Rat)
    (some 1, some 2, none)

/-- The steps of the coalgebra of the numbers of three options, which end once the first holds
none. -/
def steps : Stream'.Seq (Rat × Rat) :=
  Stream'.Seq.map
    (fun (step : (binaryProductFunctor.obj Rat).obj (Option Rat × Option Rat × Option Rat)) ↦
      (step.1, step.2.1.getD 0))
    (Falkara.Simulation.SequenceCoalgebra.steps
      ({ V := Option Rat × Option Rat × Option Rat
         str := TypeCat.ofHom
           fun (state : Option Rat × Option Rat × Option Rat) ↦
             state.1.map fun number ↦ (number, state.2.1, state.2.2, state.2.2) } :
        SequenceCoalgebra Rat)
      (some 1, some 2, none))

/-- The outputs of the coalgebra of the numbers of three options, each less 1, which end once the
first holds none. -/
def mapOutput : Stream'.Seq Rat :=
  Falkara.Simulation.SequenceCoalgebra.behavior
    (Falkara.Simulation.SequenceCoalgebra.mapOutput
      ({ V := Option Rat × Option Rat × Option Rat
         str := TypeCat.ofHom
           fun (state : Option Rat × Option Rat × Option Rat) ↦
             state.1.map fun number ↦ (number, state.2.1, state.2.2, state.2.2) } :
        SequenceCoalgebra Rat)
      fun output ↦ output - 1)
    (some 1, some 2, none)

/-- The outputs of the coalgebra whose every step is a computation of the numbers of three options,
which fails once the first holds none. -/
def behaviorM : MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.SequenceCoalgebra.behaviorM
    ({ V := Option Rat × Option Rat × Option Rat
       str := TypeCat.ofHom
         fun (state : Option Rat × Option Rat × Option Rat) ↦
           ((fun (number : Rat) ↦ some (number, state.2.1, state.2.2, state.2.2)) <$>
             (state.1.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
               (throw 7) :
             ReaderT PUnit (Except Rat)
               (Option ((binaryProductFunctor.obj Rat).obj
                 (Option Rat × Option Rat × Option Rat)))) } :
      SequenceCoalgebra Rat (ReaderT PUnit (Except Rat)))
    (some 1, some 2, none)

/-- The steps of the coalgebra whose every step is a computation of the numbers of three options,
each as the pair of its output and the number that the first option of its next state holds, or 0,
which fail once the first option holds none. -/
def stepsM : MonadicStream (ReaderT PUnit (Except Rat)) (Rat × Rat) :=
  MonadicStream.map
    (fun (step : (binaryProductFunctor.obj Rat).obj (Option Rat × Option Rat × Option Rat)) ↦
      (step.1, step.2.1.getD 0))
    (Falkara.Simulation.SequenceCoalgebra.stepsM
      ({ V := Option Rat × Option Rat × Option Rat
         str := TypeCat.ofHom
           fun (state : Option Rat × Option Rat × Option Rat) ↦
             ((fun (number : Rat) ↦ some (number, state.2.1, state.2.2, state.2.2)) <$>
               (state.1.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
                 (throw 7) :
               ReaderT PUnit (Except Rat)
                 (Option ((binaryProductFunctor.obj Rat).obj
                   (Option Rat × Option Rat × Option Rat)))) } :
        SequenceCoalgebra Rat (ReaderT PUnit (Except Rat)))
      (some 1, some 2, none))

/-- The outputs of the coalgebra whose every step is a computation of the numbers of three options,
each tripled, which fail once the first option holds none. -/
def mapOutputEffect : MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.SequenceCoalgebra.behaviorM
    (Falkara.Simulation.SequenceCoalgebra.mapOutput
      ({ V := Option Rat × Option Rat × Option Rat
         str := TypeCat.ofHom
           fun (state : Option Rat × Option Rat × Option Rat) ↦
             ((fun (number : Rat) ↦ some (number, state.2.1, state.2.2, state.2.2)) <$>
               (state.1.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
                 (throw 7) :
               ReaderT PUnit (Except Rat)
                 (Option ((binaryProductFunctor.obj Rat).obj
                   (Option Rat × Option Rat × Option Rat)))) } :
        SequenceCoalgebra Rat (ReaderT PUnit (Except Rat)))
      fun output ↦ output * 3)
    (some 1, some 2, none)

end Falkara.Translation.Vectors.Simulation.SequenceCoalgebra

translation_vector Falkara.Simulation.SequenceCoalgebra.behavior
  Falkara.Translation.Vectors.Simulation.SequenceCoalgebra.behavior
translation_vector Falkara.Simulation.SequenceCoalgebra.steps
  Falkara.Translation.Vectors.Simulation.SequenceCoalgebra.steps
translation_vector Falkara.Simulation.SequenceCoalgebra.mapOutput
  Falkara.Translation.Vectors.Simulation.SequenceCoalgebra.mapOutput
translation_vector Falkara.Simulation.SequenceCoalgebra.mapOutput
  Falkara.Translation.Vectors.Simulation.SequenceCoalgebra.mapOutputEffect
translation_vector Falkara.Simulation.SequenceCoalgebra.behaviorM
  Falkara.Translation.Vectors.Simulation.SequenceCoalgebra.behaviorM
translation_vector Falkara.Simulation.SequenceCoalgebra.stepsM
  Falkara.Translation.Vectors.Simulation.SequenceCoalgebra.stepsM

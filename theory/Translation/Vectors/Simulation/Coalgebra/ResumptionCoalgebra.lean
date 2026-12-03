/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Simulation.Coalgebra.ResumptionCoalgebra

import Translation.Command

/-!
# Resumption Coalgebra

The module gives every function of {module}`Falkara.Simulation.Coalgebra.ResumptionCoalgebra` that
the binding exports a vector: a closed declaration that applies the function to values, whose value
the kernel of Lean computes, against which a target checks the function that it writes from the
definition.

## Implementation Notes

A vector observes a coalgebra as a vector of a Mealy machine observes the machine, by its outputs
at the identity monad, every one of them as they end before three, by the results of the prefixes
of every count up to four in the model of the computations, and its channel by the prefixes of every
count of steps up to four, as the vectors of the resumptions of the primitives do, and a step as the
pair of its output and the number that the first option of its next state holds, or 0.

The state of the coalgebra of a vector is three options, of which every step gives the number of the
first and moves the others first, the last staying, and ends with 7 once the first holds none, after
two outputs. In the model of the computations the last two options hold options, and the coalgebra
ends with the number of the step where the second holds none and fails with 7 where the first holds
none, so the channel from a second option that holds an option ends after two outputs, and the
behavior from one that holds none fails in its second step, after an output. The last option holds
none from the start, so a step names no option that holds none, of which a target would infer no
type.
-/

@[expose] public section

namespace Falkara.Translation.Vectors.Simulation.ResumptionCoalgebra

open Falkara.Simulation

/-- The outputs of the sequence coalgebra of the coalgebra of the numbers of three options, which
end once the first holds none. -/
def toSequenceCoalgebra : Stream'.Seq Rat :=
  Falkara.Simulation.SequenceCoalgebra.behavior
    (Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra
      ({ V := Option Rat × Option Rat × Option Rat
         str := TypeCat.ofHom
           fun (state : Option Rat × Option Rat × Option Rat) ↦
             (state.1.map fun number ↦
               (Sum.inr (number, state.2.1, state.2.2, state.2.2) :
                 Rat ⊕ (binaryProductFunctor.obj Rat).obj
                   (Option Rat × Option Rat × Option Rat))).getD (Sum.inl 7) } :
        ResumptionCoalgebra Rat Rat))
    (some 1, some 2, none)

/-- The outputs of the coalgebra of the numbers of three options, which end once the first holds
none. -/
def behavior : Stream'.Seq Rat :=
  Falkara.Simulation.ResumptionCoalgebra.behavior
    ({ V := Option Rat × Option Rat × Option Rat
       str := TypeCat.ofHom
         fun (state : Option Rat × Option Rat × Option Rat) ↦
           (state.1.map fun number ↦
             (Sum.inr (number, state.2.1, state.2.2, state.2.2) :
               Rat ⊕ (binaryProductFunctor.obj Rat).obj
                 (Option Rat × Option Rat × Option Rat))).getD (Sum.inl 7) } :
      ResumptionCoalgebra Rat Rat)
    (some 1, some 2, none)

/-- The steps of the coalgebra of the numbers of three options, which end once the first holds
none. -/
def steps : Stream'.Seq (Rat × Rat) :=
  Stream'.Seq.map
    (fun (step : (binaryProductFunctor.obj Rat).obj (Option Rat × Option Rat × Option Rat)) ↦
      (step.1, step.2.1.getD 0))
    (Falkara.Simulation.ResumptionCoalgebra.steps
      ({ V := Option Rat × Option Rat × Option Rat
         str := TypeCat.ofHom
           fun (state : Option Rat × Option Rat × Option Rat) ↦
             (state.1.map fun number ↦
               (Sum.inr (number, state.2.1, state.2.2, state.2.2) :
                 Rat ⊕ (binaryProductFunctor.obj Rat).obj
                   (Option Rat × Option Rat × Option Rat))).getD (Sum.inl 7) } :
        ResumptionCoalgebra Rat Rat)
      (some 1, some 2, none))

/-- The channel of the coalgebra of the numbers of three options, which ends with 7 once the first
holds none. -/
def channel : Resumption Rat Rat :=
  Falkara.Simulation.ResumptionCoalgebra.channel
    ({ V := Option Rat × Option Rat × Option Rat
       str := TypeCat.ofHom
         fun (state : Option Rat × Option Rat × Option Rat) ↦
           (state.1.map fun number ↦
             (Sum.inr (number, state.2.1, state.2.2, state.2.2) :
               Rat ⊕ (binaryProductFunctor.obj Rat).obj
                 (Option Rat × Option Rat × Option Rat))).getD (Sum.inl 7) } :
      ResumptionCoalgebra Rat Rat)
    (some 1, some 2, none)

/-- The outputs of the coalgebra whose every step is a computation of the number of the first of
three options, which fails in its second step, as the second option leaves the first option of the
next state none. -/
def behaviorM : MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.ResumptionCoalgebra.behaviorM
    ({ V := Option Rat × Option (Option Rat) × Option (Option Rat)
       str := TypeCat.ofHom fun (state :
           Option Rat × Option (Option Rat) × Option (Option Rat)) ↦
         ((fun (number : Rat) ↦
             (state.2.1.map fun (next : Option Rat) ↦
               (Sum.inr (number, next, state.2.2, state.2.2) :
                 Rat ⊕ (binaryProductFunctor.obj Rat).obj
                   (Option Rat × Option (Option Rat) × Option (Option Rat)))).getD
               (Sum.inl number)) <$>
           (state.1.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
             (throw 7) :
           ReaderT PUnit (Except Rat)
             (Rat ⊕ (binaryProductFunctor.obj Rat).obj
               (Option Rat × Option (Option Rat) × Option (Option Rat)))) } :
      ResumptionCoalgebra Rat Rat (ReaderT PUnit (Except Rat)))
    (some 1, some none, none)

/-- The steps of the coalgebra whose every step is a computation of the number of the first of three
options, each as the pair of its output and the number that the first option of its next state
holds, or 0, which fail in its second step. -/
def stepsM : MonadicStream (ReaderT PUnit (Except Rat)) (Rat × Rat) :=
  MonadicStream.map
    (fun (step : (binaryProductFunctor.obj Rat).obj
        (Option Rat × Option (Option Rat) × Option (Option Rat))) ↦
      (step.1, step.2.1.getD 0))
    (Falkara.Simulation.ResumptionCoalgebra.stepsM
      ({ V := Option Rat × Option (Option Rat) × Option (Option Rat)
         str := TypeCat.ofHom fun (state :
             Option Rat × Option (Option Rat) × Option (Option Rat)) ↦
           ((fun (number : Rat) ↦
               (state.2.1.map fun (next : Option Rat) ↦
                 (Sum.inr (number, next, state.2.2, state.2.2) :
                   Rat ⊕ (binaryProductFunctor.obj Rat).obj
                     (Option Rat × Option (Option Rat) × Option (Option Rat)))).getD
                 (Sum.inl number)) <$>
             (state.1.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
               (throw 7) :
             ReaderT PUnit (Except Rat)
               (Rat ⊕ (binaryProductFunctor.obj Rat).obj
                 (Option Rat × Option (Option Rat) × Option (Option Rat)))) } :
        ResumptionCoalgebra Rat Rat (ReaderT PUnit (Except Rat)))
      (some 1, some none, none))

/-- The outputs of the sequence coalgebra of the coalgebra whose every step is a computation of the
number of the first of three options, which fail in its second step. -/
def toSequenceCoalgebraEffect : MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.SequenceCoalgebra.behaviorM
    (Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra
      ({ V := Option Rat × Option (Option Rat) × Option (Option Rat)
         str := TypeCat.ofHom fun (state :
             Option Rat × Option (Option Rat) × Option (Option Rat)) ↦
           ((fun (number : Rat) ↦
               (state.2.1.map fun (next : Option Rat) ↦
                 (Sum.inr (number, next, state.2.2, state.2.2) :
                   Rat ⊕ (binaryProductFunctor.obj Rat).obj
                     (Option Rat × Option (Option Rat) × Option (Option Rat)))).getD
                 (Sum.inl number)) <$>
             (state.1.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
               (throw 7) :
             ReaderT PUnit (Except Rat)
               (Rat ⊕ (binaryProductFunctor.obj Rat).obj
                 (Option Rat × Option (Option Rat) × Option (Option Rat)))) } :
        ResumptionCoalgebra Rat Rat (ReaderT PUnit (Except Rat))))
    (some 1, some none, none)

/-- The channel of the coalgebra whose every step is a computation of the number of the first of
three options, which ends with the number of its second step, as the second option holds no option
of its own there. -/
def channelM : MonadicResumption (ReaderT PUnit (Except Rat)) Rat Rat :=
  Falkara.Simulation.ResumptionCoalgebra.channelM
    ({ V := Option Rat × Option (Option Rat) × Option (Option Rat)
       str := TypeCat.ofHom fun (state :
           Option Rat × Option (Option Rat) × Option (Option Rat)) ↦
         ((fun (number : Rat) ↦
             (state.2.1.map fun (next : Option Rat) ↦
               (Sum.inr (number, next, state.2.2, state.2.2) :
                 Rat ⊕ (binaryProductFunctor.obj Rat).obj
                   (Option Rat × Option (Option Rat) × Option (Option Rat)))).getD
               (Sum.inl number)) <$>
           (state.1.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
             (throw 7) :
           ReaderT PUnit (Except Rat)
             (Rat ⊕ (binaryProductFunctor.obj Rat).obj
               (Option Rat × Option (Option Rat) × Option (Option Rat)))) } :
      ResumptionCoalgebra Rat Rat (ReaderT PUnit (Except Rat)))
    (some 1, some (some 2), none)

end Falkara.Translation.Vectors.Simulation.ResumptionCoalgebra

translation_vector Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra
  Falkara.Translation.Vectors.Simulation.ResumptionCoalgebra.toSequenceCoalgebra
translation_vector Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra
  Falkara.Translation.Vectors.Simulation.ResumptionCoalgebra.toSequenceCoalgebraEffect
translation_vector Falkara.Simulation.ResumptionCoalgebra.behavior
  Falkara.Translation.Vectors.Simulation.ResumptionCoalgebra.behavior
translation_vector Falkara.Simulation.ResumptionCoalgebra.steps
  Falkara.Translation.Vectors.Simulation.ResumptionCoalgebra.steps
translation_vector Falkara.Simulation.ResumptionCoalgebra.channel
  Falkara.Translation.Vectors.Simulation.ResumptionCoalgebra.channel
translation_vector Falkara.Simulation.ResumptionCoalgebra.behaviorM
  Falkara.Translation.Vectors.Simulation.ResumptionCoalgebra.behaviorM
translation_vector Falkara.Simulation.ResumptionCoalgebra.stepsM
  Falkara.Translation.Vectors.Simulation.ResumptionCoalgebra.stepsM
translation_vector Falkara.Simulation.ResumptionCoalgebra.channelM
  Falkara.Translation.Vectors.Simulation.ResumptionCoalgebra.channelM

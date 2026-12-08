/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Falkara.Simulation.MonadicResumption

import Translation.Command

/-!
# Computation

The module gives the primitives of the computations, the streams in a monad, the resumptions, and
the sums their vectors, which a target checks by the values or the failures of the computations, and
of the prefixes of the streams and the resumptions.

## Implementation Notes

A computation computes in {lean}`ReaderT PUnit (Except Rat)`, the model by which the theory states
the computations of Effect, at the requirements of one value, which no rule reads, and at the
failures of the rational numbers, as a computation that gives a value alone would be every
computation of a value, so its vectors would tell no order of two computations apart: the map of a
computation that fails fails as well, and a computation after another fails with the first
failure, and with the value that the one before gives where only it fails. The binary map of two
computations fails with the failure of the first where both fail, so a target that runs the second
first fails its vector.

A stream in the model of Effect takes the results of its prefixes of every count up to four, and
its step reads from the data whether it gives a value or fails, by the default of an option, as
the core has no condition, so that the stream gives its first elements and then fails with a value
that its state gives, and a target that runs a step out of order or beyond the elements that a
prefix takes fails its vector. The default of an option serves these vectors alone, and takes
vectors of its own.

A resumption takes its prefixes of every count of steps up to four, and so does a resumption in the
model of Effect, whose result is the number of the step that gives it rather than a constant, so
that a target that ends a step early or late fails its vector, and whose second vector fails after
an output, so that a target that reads the failure as a result fails its vector. The outputs of a
resumption and of a resumption in that model take the same resumptions, written out, as a vector
names no other vector: the outputs of the first end with the resumption and leave its result out,
and those of the second fail where the resumption fails. -/

@[expose] public section

namespace Falkara.Translation.Vectors

/-- The computation that gives a rational number. -/
def monadPure : ReaderT PUnit (Except Rat) Rat := pure 7

/-- The computation that gives the difference of the value that a computation gives and 3. -/
def monadMap : ReaderT PUnit (Except Rat) Rat :=
  (fun number ↦ number - 3) <$> (pure 2 : ReaderT PUnit (Except Rat) Rat)

/-- The computation that maps a computation that fails, and fails as it does. -/
def monadMapFails : ReaderT PUnit (Except Rat) Rat :=
  (fun number ↦ number - 3) <$> (throw 4 : ReaderT PUnit (Except Rat) Rat)

/-- The computation that gives the difference of two values that computations give one after
another, the second of which reads the value of the first. -/
def monadBind : ReaderT PUnit (Except Rat) Rat :=
  (pure 2 : ReaderT PUnit (Except Rat) Rat) >>= fun number ↦
    (fun other ↦ number - other) <$> (pure (number + 3) : ReaderT PUnit (Except Rat) Rat)

/-- The computation that gives the difference of the values that two computations give one after
another. -/
def monadMap₂ : ReaderT PUnit (Except Rat) Rat :=
  Applicative.map₂ (fun (first second : Rat) ↦ first - second)
    (pure 2 : ReaderT PUnit (Except Rat) Rat) (pure 5)

/-- The binary map of two computations that fail, which fails with the failure of the first. -/
def monadMap₂FirstFails : ReaderT PUnit (Except Rat) Rat :=
  Applicative.map₂ (fun (first second : Rat) ↦ first - second)
    (throw 1 : ReaderT PUnit (Except Rat) Rat) (throw 2)

/-- The binary map of a computation that gives a value and a computation that fails, which fails
with the failure of the second. -/
def monadMap₂SecondFails : ReaderT PUnit (Except Rat) Rat :=
  Applicative.map₂ (fun (first second : Rat) ↦ first - second)
    (pure 2 : ReaderT PUnit (Except Rat) Rat) (throw 3)

/-- The computation that runs a computation that fails, and fails with its failure rather than
with the failure of the computation after it. -/
def monadBindFirstFails : ReaderT PUnit (Except Rat) Rat :=
  (throw 1 : ReaderT PUnit (Except Rat) Rat) >>= fun number ↦ throw (number + 1)

/-- The computation that fails with a failure that the value of the computation before it gives. -/
def monadBindSecondFails : ReaderT PUnit (Except Rat) Rat :=
  (pure 1 : ReaderT PUnit (Except Rat) Rat) >>= fun number ↦ throw (number + 1)

/-- The rational numbers from 0 on, which a step gives as the right summand of a sum that a
function maps. -/
def sumMap : Stream'.Seq Rat :=
  Stream'.Seq.corec (fun (number : Rat) ↦
    (@Functor.map (Sum Rat) _ _ _ (fun (other : Rat) ↦ (other * 2, other + 1))
      (Sum.inr number)).getRight?) 0

/-- The sequence of 0 alone, as a step gives the left summand of a sum that a function maps from the
second state on, which stays as it is. -/
def sumMapLeft : Stream'.Seq Rat :=
  Stream'.Seq.corec (fun (state : Rat ⊕ Rat) ↦
    (@Functor.map (Sum Rat) _ _ _
      (fun (number : Rat) ↦ ((number, Sum.inl number) : Rat × (Rat ⊕ Rat))) state).getRight?)
    (Sum.inr 0)

/-- The stream of effects of the numbers that the first of two options holds, each step moving the
second option first, which fails once the first option holds none. -/
def monadicStreamUnfold : Falkara.Simulation.MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.MonadicStream.unfold (fun ((current, following) : Option Rat × Option Rat) ↦
    (fun (number : Rat) ↦ (number, following, (none : Option Rat))) <$>
      (current.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD (throw 7))
    (some 1, some 2)

/-- The stream of effects of a rational number, which a step that maps an option gives once and then
ends. -/
def monadicStreamUnfoldOption : Falkara.Simulation.MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.MonadicStream.unfoldOption (fun (option : Option Rat) ↦
    (pure (option.map fun number ↦ (number, (none : Option Rat))) :
      ReaderT PUnit (Except Rat) (Option (Rat × Option Rat))))
    (some 1)

/-- The stream of effects of the numbers that the first of two options holds, each step moving the
second option first, which fails once the first option holds none, while no step gives none. -/
def monadicStreamUnfoldOptionFails :
    Falkara.Simulation.MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.MonadicStream.unfoldOption
    (fun ((current, following) : Option Rat × Option Rat) ↦
      (fun (number : Rat) ↦ some (number, following, (none : Option Rat))) <$>
        (current.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD (throw 7))
    (some 1, some 2)

/-- The stream of effects of the differences that a step gives from 0 upon the numbers that the
inputs 1, 2, and then none hold, and the sums after them, which fails with the state where an input
holds none. -/
def monadicStreamMapAccum : Falkara.Simulation.MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.MonadicStream.mapAccum (fun (total : Rat) (input : Option Rat) ↦
    (fun (number : Rat) ↦ (total - number, total + 2 * number)) <$>
      (input.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD (throw total))
    0 (Stream'.cons (some 1) (Stream'.cons (some 2) (Stream'.const none)))

/-- The stream of effects of the states that a step gives from 1 upon the numbers that the inputs
1, 2, and then none hold, which fails with the state where an input holds none. -/
def monadicStreamScan : Falkara.Simulation.MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.MonadicStream.scan (fun (total : Rat) (input : Option Rat) ↦
    (fun (number : Rat) ↦ total * 2 + number) <$>
      (input.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD (throw total))
    1 (Stream'.cons (some 1) (Stream'.cons (some 2) (Stream'.const none)))

/-- The stream of effects of the states of the scan of the inputs 1, 2, and then none, each less
1. -/
def monadicStreamMap : Falkara.Simulation.MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.MonadicStream.map (fun (number : Rat) ↦ number - 1)
    (Falkara.Simulation.MonadicStream.scan (fun (total : Rat) (input : Option Rat) ↦
      (fun (number : Rat) ↦ total * 2 + number) <$>
        (input.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD (throw total))
      1 (Stream'.cons (some 1) (Stream'.cons (some 2) (Stream'.const none))))

/-- The resumption of the numbers that the first of two options holds, each step moving the second
option first, which ends with a result once the first option holds none. -/
def resumptionUnfold : Falkara.Simulation.Resumption Rat Rat :=
  Falkara.Simulation.Resumption.corec (fun ((current, following) : Option Rat × Option Rat) ↦
    (current.map fun number ↦
      (Sum.inr (number, following, (none : Option Rat)) :
        Rat ⊕ (Rat × Option Rat × Option Rat))).getD (Sum.inl 7))
    (some 1, some 2)

/-- The resumption of effects of the number that the first of two options holds, which ends with
the number of the second step as its result, as the second option holds no option of its own. -/
def monadicResumptionUnfold :
    Falkara.Simulation.MonadicResumption (ReaderT PUnit (Except Rat)) Rat Rat :=
  Falkara.Simulation.MonadicResumption.unfold
    (fun ((current, following) : Option Rat × Option (Option Rat)) ↦
      (fun (number : Rat) ↦
        (following.map fun (next : Option Rat) ↦
          (Sum.inr (number, next, (none : Option (Option Rat))) :
            Rat ⊕ (Rat × Option Rat × Option (Option Rat)))).getD (Sum.inl number)) <$>
        (current.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD (throw 7))
    (some 1, some (some 2))

/-- The resumption of effects of the number that the first of two options holds, which fails in its
second step, as the second option leaves the first option of the next state none. -/
def monadicResumptionUnfoldFails :
    Falkara.Simulation.MonadicResumption (ReaderT PUnit (Except Rat)) Rat Rat :=
  Falkara.Simulation.MonadicResumption.unfold
    (fun ((current, following) : Option Rat × Option (Option Rat)) ↦
      (fun (number : Rat) ↦
        (following.map fun (next : Option Rat) ↦
          (Sum.inr (number, next, (none : Option (Option Rat))) :
            Rat ⊕ (Rat × Option Rat × Option (Option Rat)))).getD (Sum.inl number)) <$>
        (current.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD (throw 7))
    (some 1, some none)

/-- The outputs of the resumption of the numbers that the first of two options holds, each step
moving the second option first, which end once the first option holds none. -/
def resumptionOutputs : Stream'.Seq Rat :=
  Falkara.Simulation.Resumption.outputs
    (Falkara.Simulation.Resumption.corec (fun ((current, following) : Option Rat × Option Rat) ↦
      (current.map fun number ↦
        (Sum.inr (number, following, (none : Option Rat)) :
          Rat ⊕ (Rat × Option Rat × Option Rat))).getD (Sum.inl 7))
      (some 1, some 2))

/-- The outputs of the resumption of effects of the number that the first of two options holds,
which end with the second step, as the second option holds no option of its own. -/
def monadicResumptionOutputs : Falkara.Simulation.MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.MonadicResumption.outputs
    (Falkara.Simulation.MonadicResumption.unfold
      (fun ((current, following) : Option Rat × Option (Option Rat)) ↦
        (fun (number : Rat) ↦
          (following.map fun (next : Option Rat) ↦
            (Sum.inr (number, next, (none : Option (Option Rat))) :
              Rat ⊕ (Rat × Option Rat × Option (Option Rat)))).getD (Sum.inl number)) <$>
          (current.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
            (throw 7))
      (some 1, some (some 2)))

/-- The outputs of the resumption of effects of the number that the first of two options holds,
which fail in its second step, after an output, as the second option leaves the first option of the
next state none. -/
def monadicResumptionOutputsFails :
    Falkara.Simulation.MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.MonadicResumption.outputs
    (Falkara.Simulation.MonadicResumption.unfold
      (fun ((current, following) : Option Rat × Option (Option Rat)) ↦
        (fun (number : Rat) ↦
          (following.map fun (next : Option Rat) ↦
            (Sum.inr (number, next, (none : Option (Option Rat))) :
              Rat ⊕ (Rat × Option Rat × Option (Option Rat)))).getD (Sum.inl number)) <$>
          (current.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
            (throw 7))
      (some 1, some none))

translation_vector monadPure monadPure
translation_vector monadMap monadMap
translation_vector monadMap monadMapFails
translation_vector monadBind monadBind
translation_vector monadBind monadBindFirstFails
translation_vector monadBind computationFail monadBindSecondFails
translation_vector monadMap₂ monadMap₂
translation_vector monadMap₂ monadMap₂FirstFails
translation_vector monadMap₂ monadMap₂SecondFails
translation_vector sumMap sumMap
translation_vector sumMap sumMapLeft
translation_vector monadicStreamUnfold monadicStreamUnfold
translation_vector monadicStreamUnfoldOption monadicStreamUnfoldOption
translation_vector monadicStreamUnfoldOption monadicStreamUnfoldOptionFails
translation_vector monadicStreamMapAccum monadicStreamMapAccum
translation_vector monadicStreamScan monadicStreamScan
translation_vector monadicStreamMap monadicStreamMap
translation_vector resumptionUnfold resumptionUnfold
translation_vector monadicResumptionUnfold monadicResumptionUnfold
translation_vector monadicResumptionUnfold monadicResumptionUnfoldFails
translation_vector resumptionOutputs resumptionOutputs
translation_vector monadicResumptionOutputs monadicResumptionOutputs
translation_vector monadicResumptionOutputs monadicResumptionOutputsFails

end Falkara.Translation.Vectors

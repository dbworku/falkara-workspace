/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Simulation.Coalgebra.MealyMachine

import Translation.Command

/-!
# Mealy Machine

The module gives every function of `Falkara.Simulation.Coalgebra.MealyMachine` that the binding
exports a vector: a closed declaration that applies the function to values, whose value the kernel
of Lean computes, against which a target checks the function that it writes from the definition.

## Implementation Notes

A machine is a value of a function alone where a vector observes it, so a vector of a function that
gives a machine observes the machine by its behavior, the first three outputs upon three inputs at
the identity monad, and the results of the prefixes of every count up to four in the model of the
computations, `ReaderT PUnit (Except Rat)`, as the vectors of the primitives observe a stream.

The machine of a vector gives from a state upon an input the difference of the two as its output
and the sum of the state and twice the input as its next state, so that a target that swaps the
output and the next state, the state and the input, or the order of the inputs fails its vector. In
the model of the computations its input is an option, and it fails with its state upon an input
that holds none, the third, so that a target that runs a step out of order or beyond the inputs
that a prefix takes fails its vector. A function in a monad that applies an operation of the monad
takes a vector at the identity monad and one in the model of the computations, as a target writes
it at each.

A step of a machine is the object of the functor of binary products, which a target writes as a
record of an output and a next state, while the kernel of Lean gives a pair of its value, so a
vector of the steps maps every step to the pair of its fields, and a step in the model of the
computations states its type as that object, as Lean infers a pair as the product of its
components.
-/

@[expose] public section

namespace Falkara.Translation.Vectors.Simulation.MealyMachine

open Falkara.Simulation

/-- The outputs of the machine of differences upon 1, 2, and then 3 without end. -/
def behavior : Stream' Rat :=
  Falkara.Simulation.MealyMachine.behavior
    ({ V := Rat
       str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun input ↦
         (state - input, state + 2 * input) } : MealyMachine Rat Rat)
    (0 : Rat) (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3)))

/-- The steps of the machine of differences upon 1, 2, and then 3 without end. -/
def steps : Stream' (Rat × Rat) :=
  Stream'.map (fun (step : (binaryProductFunctor.obj Rat).obj Rat) ↦ (step.1, step.2))
    (Falkara.Simulation.MealyMachine.steps
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun input ↦
           (state - input, state + 2 * input) } : MealyMachine Rat Rat)
      (0 : Rat) (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3))))

/-- The outputs of the machine of differences, each tripled, upon 1, 2, and then 3 without end. -/
def mapOutput : Stream' Rat :=
  Falkara.Simulation.MealyMachine.behavior
    (Falkara.Simulation.MealyMachine.mapOutput
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun input ↦
           (state - input, state + 2 * input) } : MealyMachine Rat Rat)
      fun output ↦ output * 3)
    (0 : Rat) (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3)))

/-- The outputs of the machine of differences upon 1, 2, and then 3 without end, each increased by
10 before the machine takes it. -/
def mapInput : Stream' Rat :=
  Falkara.Simulation.MealyMachine.behavior
    (Falkara.Simulation.MealyMachine.mapInput
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun input ↦
           (state - input, state + 2 * input) } : MealyMachine Rat Rat)
      fun input ↦ input + 10)
    (0 : Rat) (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3)))

/-- The outputs of the machine of differences fed into an accumulator, upon 1, 2, and then 3 without
end. -/
def series : Stream' Rat :=
  Falkara.Simulation.MealyMachine.behavior
    (Falkara.Simulation.MealyMachine.series
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun input ↦
           (state - input, state + 2 * input) } : MealyMachine Rat Rat)
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun input ↦
           (state + input, state + input) } : MealyMachine Rat Rat))
    ((0, 5) : Rat × Rat) (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3)))

/-- The outputs of the machine of differences beside an accumulator, upon the pairs of 1, 2, and
then 3 without end, and of 5. -/
def parallel : Stream' (Rat × Rat) :=
  Falkara.Simulation.MealyMachine.behavior
    (Falkara.Simulation.MealyMachine.parallel
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun input ↦
           (state - input, state + 2 * input) } : MealyMachine Rat Rat)
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun input ↦
           (state + input, state + input) } : MealyMachine Rat Rat))
    ((0, 5) : Rat × Rat)
    (Stream'.zip Prod.mk (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3))) (Stream'.const 5))

/-- The outputs of the machine of the square upon 1, 2, and then 3 without end. -/
def ofFunction : Stream' Rat :=
  Falkara.Simulation.MealyMachine.behavior
    (Falkara.Simulation.MealyMachine.ofFunction fun (input : Rat) ↦ input * input)
    PUnit.unit (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3)))

/-- The outputs of the identity machine upon 1, 2, and then 3 without end. -/
def identity : Stream' Rat :=
  Falkara.Simulation.MealyMachine.behavior Falkara.Simulation.MealyMachine.identity PUnit.unit
    (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3)))

/-- The outputs of the machine of the sum upon the pairs of 1, 2, and then 3 without end, and of
5. -/
def add : Stream' Rat :=
  Falkara.Simulation.MealyMachine.behavior Falkara.Simulation.MealyMachine.add PUnit.unit
    (Stream'.zip Prod.mk (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3))) (Stream'.const 5))

/-- The outputs of the machine of the product with -3 upon 1, 2, and then 3 without end. -/
def scale : Stream' Rat :=
  Falkara.Simulation.MealyMachine.behavior (Falkara.Simulation.MealyMachine.scale (-3))
    PUnit.unit (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3)))

/-- The outputs of the machine that feeds back the sum of its state and its input, starting from 0
with 1 fed back, upon 1, 2, and then 3 without end. -/
def feedback : Stream' Rat :=
  Falkara.Simulation.MealyMachine.behavior
    (Falkara.Simulation.MealyMachine.feedback
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun (pair : Rat × Rat) ↦
           ((pair.1 - pair.2, state + pair.1), state + 1) } :
        MealyMachine (Rat × Rat) (Rat × Rat)))
    ((0, 1) : Rat × Rat) (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3)))

/-- The outputs of the machine of differences whose every step is a computation upon 1, 2, and then
none, which fails with its state upon none. -/
def behaviorM : MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.MealyMachine.behaviorM
    ({ V := Rat
       str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun (input : Option Rat) ↦
         ((fun (number : Rat) ↦ (state - number, state + 2 * number)) <$>
           (input.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
             (throw state) :
             ReaderT PUnit (Except Rat) ((binaryProductFunctor.obj Rat).obj Rat)) } :
      MealyMachine (Option Rat) Rat (ReaderT PUnit (Except Rat)))
    (0 : Rat) (Stream'.cons (some 1) (Stream'.cons (some 2) (Stream'.const none)))

/-- The steps of the machine of differences whose every step is a computation upon 1, 2, and then
none, which fails with its state upon none. -/
def stepsM : MonadicStream (ReaderT PUnit (Except Rat)) (Rat × Rat) :=
  MonadicStream.map (fun (step : (binaryProductFunctor.obj Rat).obj Rat) ↦ (step.1, step.2))
    (Falkara.Simulation.MealyMachine.stepsM
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun (input : Option Rat) ↦
           ((fun (number : Rat) ↦ (state - number, state + 2 * number)) <$>
             (input.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
               (throw state) :
               ReaderT PUnit (Except Rat) ((binaryProductFunctor.obj Rat).obj Rat)) } :
        MealyMachine (Option Rat) Rat (ReaderT PUnit (Except Rat)))
      (0 : Rat) (Stream'.cons (some 1) (Stream'.cons (some 2) (Stream'.const none))))

/-- The outputs of the machine of differences whose every step is a computation, each tripled, upon
1, 2, and then none. -/
def mapOutputEffect : MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.MealyMachine.behaviorM
    (Falkara.Simulation.MealyMachine.mapOutput
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun (input : Option Rat) ↦
           ((fun (number : Rat) ↦ (state - number, state + 2 * number)) <$>
             (input.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
               (throw state) :
             ReaderT PUnit (Except Rat) ((binaryProductFunctor.obj Rat).obj Rat)) } :
        MealyMachine (Option Rat) Rat (ReaderT PUnit (Except Rat)))
      fun output ↦ output * 3)
    (0 : Rat) (Stream'.cons (some 1) (Stream'.cons (some 2) (Stream'.const none)))

/-- The outputs of the machine of differences whose every step is a computation fed into an
accumulator, upon 1, 2, and then none. -/
def seriesEffect : MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.MealyMachine.behaviorM
    (Falkara.Simulation.MealyMachine.series
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun (input : Option Rat) ↦
           ((fun (number : Rat) ↦ (state - number, state + 2 * number)) <$>
             (input.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
               (throw state) :
             ReaderT PUnit (Except Rat) ((binaryProductFunctor.obj Rat).obj Rat)) } :
        MealyMachine (Option Rat) Rat (ReaderT PUnit (Except Rat)))
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun (input : Rat) ↦
           (pure (state + input, state + input) :
             ReaderT PUnit (Except Rat) ((binaryProductFunctor.obj Rat).obj Rat)) } :
        MealyMachine Rat Rat (ReaderT PUnit (Except Rat))))
    ((0, 5) : Rat × Rat) (Stream'.cons (some 1) (Stream'.cons (some 2) (Stream'.const none)))

/-- The outputs of two machines whose every step is a computation side by side upon the pairs of 1,
2, and then none, the first of which fails with its state and the second with its state increased
by 100 upon none, so the binary map fails with the failure of the first. -/
def parallelEffect : MonadicStream (ReaderT PUnit (Except Rat)) (Rat × Rat) :=
  Falkara.Simulation.MealyMachine.behaviorM
    (Falkara.Simulation.MealyMachine.parallel
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun (input : Option Rat) ↦
           ((fun (number : Rat) ↦ (state - number, state + 2 * number)) <$>
             (input.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
               (throw state) :
             ReaderT PUnit (Except Rat) ((binaryProductFunctor.obj Rat).obj Rat)) } :
        MealyMachine (Option Rat) Rat (ReaderT PUnit (Except Rat)))
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun (input : Option Rat) ↦
           ((fun (number : Rat) ↦ (state + number, state + number)) <$>
             (input.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
               (throw (state + 100)) :
             ReaderT PUnit (Except Rat) ((binaryProductFunctor.obj Rat).obj Rat)) } :
        MealyMachine (Option Rat) Rat (ReaderT PUnit (Except Rat))))
    ((0, 5) : Rat × Rat)
    (Stream'.zip Prod.mk (Stream'.cons (some 1) (Stream'.cons (some 2) (Stream'.const none)))
      (Stream'.cons (some 1) (Stream'.cons (some 2) (Stream'.const none))))

/-- The outputs of the machine of the square whose every step is a computation upon 1, 2, and then
3 without end. -/
def ofFunctionEffect : MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.MealyMachine.behaviorM
    (Falkara.Simulation.MealyMachine.ofFunction (m := ReaderT PUnit (Except Rat))
      fun (input : Rat) ↦ input * input)
    PUnit.unit (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3)))

/-- The outputs of the identity machine whose every step is a computation upon 1, 2, and then 3
without end. -/
def identityEffect : MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.MealyMachine.behaviorM
    (Falkara.Simulation.MealyMachine.identity (m := ReaderT PUnit (Except Rat))) PUnit.unit
    (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3)))

/-- The outputs of the machine of the sum whose every step is a computation upon the pairs of 1, 2,
and then 3 without end, and of 5. -/
def addEffect : MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.MealyMachine.behaviorM
    (Falkara.Simulation.MealyMachine.add (m := ReaderT PUnit (Except Rat))) PUnit.unit
    (Stream'.zip Prod.mk (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3))) (Stream'.const 5))

/-- The outputs of the machine of the product with -3 whose every step is a computation upon 1, 2,
and then 3 without end. -/
def scaleEffect : MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.MealyMachine.behaviorM
    (Falkara.Simulation.MealyMachine.scale (m := ReaderT PUnit (Except Rat)) (-3)) PUnit.unit
    (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3)))

/-- The outputs of the machine whose every step is a computation that feeds back the sum of its
state and its input, starting from 0 with 1 fed back, upon 1, 2, and then none, which fails
with its state upon none. -/
def feedbackEffect : MonadicStream (ReaderT PUnit (Except Rat)) Rat :=
  Falkara.Simulation.MealyMachine.behaviorM
    (Falkara.Simulation.MealyMachine.feedback
      ({ V := Rat
         str := TypeCat.ofHom fun state ↦ TypeCat.ofHom fun (pair : Option Rat × Rat) ↦
           ((fun (number : Rat) ↦ ((number - pair.2, state + number), state + 1)) <$>
             (pair.1.map fun number ↦ (pure number : ReaderT PUnit (Except Rat) Rat)).getD
               (throw state) :
             ReaderT PUnit (Except Rat) ((binaryProductFunctor.obj (Rat × Rat)).obj Rat)) } :
        MealyMachine (Option Rat × Rat) (Rat × Rat) (ReaderT PUnit (Except Rat))))
    ((0, 1) : Rat × Rat) (Stream'.cons (some 1) (Stream'.cons (some 2) (Stream'.const none)))

end Falkara.Translation.Vectors.Simulation.MealyMachine

translation_vector Falkara.Simulation.MealyMachine.behavior
  Falkara.Translation.Vectors.Simulation.MealyMachine.behavior
translation_vector Falkara.Simulation.MealyMachine.steps
  Falkara.Translation.Vectors.Simulation.MealyMachine.steps
translation_vector Falkara.Simulation.MealyMachine.mapOutput
  Falkara.Translation.Vectors.Simulation.MealyMachine.mapOutput
translation_vector Falkara.Simulation.MealyMachine.mapOutput
  Falkara.Translation.Vectors.Simulation.MealyMachine.mapOutputEffect
translation_vector Falkara.Simulation.MealyMachine.mapInput
  Falkara.Translation.Vectors.Simulation.MealyMachine.mapInput
translation_vector Falkara.Simulation.MealyMachine.series
  Falkara.Translation.Vectors.Simulation.MealyMachine.series
translation_vector Falkara.Simulation.MealyMachine.series
  Falkara.Translation.Vectors.Simulation.MealyMachine.seriesEffect
translation_vector Falkara.Simulation.MealyMachine.parallel
  Falkara.Translation.Vectors.Simulation.MealyMachine.parallel
translation_vector Falkara.Simulation.MealyMachine.parallel
  Falkara.Translation.Vectors.Simulation.MealyMachine.parallelEffect
translation_vector Falkara.Simulation.MealyMachine.ofFunction
  Falkara.Translation.Vectors.Simulation.MealyMachine.ofFunction
translation_vector Falkara.Simulation.MealyMachine.ofFunction
  Falkara.Translation.Vectors.Simulation.MealyMachine.ofFunctionEffect
translation_vector Falkara.Simulation.MealyMachine.identity
  Falkara.Translation.Vectors.Simulation.MealyMachine.identity
translation_vector Falkara.Simulation.MealyMachine.identity
  Falkara.Translation.Vectors.Simulation.MealyMachine.identityEffect
translation_vector Falkara.Simulation.MealyMachine.add
  Falkara.Translation.Vectors.Simulation.MealyMachine.add
translation_vector Falkara.Simulation.MealyMachine.add
  Falkara.Translation.Vectors.Simulation.MealyMachine.addEffect
translation_vector Falkara.Simulation.MealyMachine.scale
  Falkara.Translation.Vectors.Simulation.MealyMachine.scale
translation_vector Falkara.Simulation.MealyMachine.scale
  Falkara.Translation.Vectors.Simulation.MealyMachine.scaleEffect
translation_vector Falkara.Simulation.MealyMachine.feedback
  Falkara.Translation.Vectors.Simulation.MealyMachine.feedback
translation_vector Falkara.Simulation.MealyMachine.feedback
  Falkara.Translation.Vectors.Simulation.MealyMachine.feedbackEffect
translation_vector Falkara.Simulation.MealyMachine.behaviorM
  Falkara.Translation.Vectors.Simulation.MealyMachine.behaviorM
translation_vector Falkara.Simulation.MealyMachine.stepsM
  Falkara.Translation.Vectors.Simulation.MealyMachine.stepsM

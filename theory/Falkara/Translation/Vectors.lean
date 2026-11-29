/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Presentation.Rational
public import Falkara.Simulation.MonadicResumption

import Falkara.TranslationRule

/-!
# Vectors

The module gives every primitive whose rule assumes a statement of its target a vector: a closed
declaration that applies the primitive to values, whose value the kernel of Lean computes, against
which a target checks the expression that its rule gives the same application. A rational number
takes its value, and a stream and a sequence the values of their first elements.

## Implementation Notes

A vector applies its primitive to literals and to the primitives that build streams and sequences
alone, so a target writes it by its rules and the kernel of Lean computes it, and a vector checks
the rule of its primitive together with the rules of its arguments, each of which its own vector
checks.

A stream repeats a value from its third element on, so a prefix of three elements tells apart the
primitives of the streams, and a sequence ends after two elements, so its prefix holds every one.

A stream or a sequence that a step unfolds takes a step that is a function, so its vector checks as
well the readings of a function that are no primitive: a pattern that takes the seed apart, a value
bound to a name, and a pair nested in a pair. The map of an option takes the vector of the sequence
whose step maps an option, as a vector holds a stream, a sequence, or a rational number, and no
option. The right summand of a sum is structural and checks within the vector of the right summand
as an option, whose sequence goes on without end, so its prefix holds three elements.

The accumulating map and the scan take a step whose two parameters and, for the accumulating map,
whose two components differ, and inputs that differ over the three elements of the prefix, so a
target that swaps the parameters, the components, or the order of the inputs fails its vector.

A computation computes in `ReaderT PUnit (Except Rat)`, the model by which the theory states the
computations of Effect, at the requirements of one value, which no rule reads, and at the failures
of the rational numbers, as a computation that gives a value alone would be every computation of a
value, so its vectors would tell no order of two computations apart: the map of a computation that
fails fails as well, and a computation after another fails with the first failure, and with the
value that the one before gives where only it fails.

A stream in the model of Effect takes the results of its prefixes of every count up to four, and
its step reads from the data whether it gives a value or fails, by the default of an option, as
the core has no condition, so that the stream gives its first elements and then fails with a value
that its state gives, and a target that runs a step out of order or beyond the elements that a
prefix takes fails its vector. The default of an option serves these vectors alone, and takes
vectors of its own.

The checked quotient and the binary map of two options give an option, so their vectors read it by
its default, as the vectors of the streams in a monad do: a quotient whose sign lies in the divisor
and whose terms have a common factor, so that a target that divides the wrong way round, leaves the
sign in the denominator, or does not reduce fails its vector, and the quotient by 0, so that a
target that gives it a value fails its vector, and the binary map by a function that tells its two
values apart, with a value in both options and with none in either.

A resumption takes its prefixes of every count of steps up to four, and so does a resumption in the
model of Effect, whose result is the number of the step that gives it rather than a constant, so
that a target that ends a step early or late fails its vector, and whose second vector fails after
an output, so that a target that reads the failure as a result fails its vector.
-/

@[expose] public section

namespace Falkara.Translation.Vectors

/-- The rational number of a literal. -/
def rationalLiteral : Rat := 7

/-- The negation of a rational number. -/
def rationalNegate : Rat := -3

/-- The sum of two rational numbers. -/
def rationalAdd : Rat := 2 + 3

/-- The difference of two rational numbers. -/
def rationalSubtract : Rat := 2 - 5

/-- The product of two rational numbers. -/
def rationalMultiply : Rat := 2 * -3

/-- The stream that repeats a rational number. -/
def streamConst : Stream' Rat := Stream'.const 2

/-- The stream of a rational number before a stream that repeats another. -/
def streamCons : Stream' Rat := Stream'.cons 1 (Stream'.const 2)

/-- The stream after the first element of a stream. -/
def streamTail : Stream' Rat := Stream'.tail (Stream'.cons 1 (Stream'.cons 4 (Stream'.const 2)))

/-- The pairs of the elements of two streams. -/
def streamZip : Stream' (Rat × Rat) :=
  Stream'.zip Prod.mk (Stream'.cons 1 (Stream'.const 2)) (Stream'.const 3)

/-- The second components of the pairs of the elements of two streams. -/
def streamMap : Stream' Rat :=
  Stream'.map Prod.snd (Stream'.zip Prod.mk (Stream'.cons (1 : Rat) (Stream'.const 2))
    (Stream'.cons 5 (Stream'.const 3)))

/-- The sequence of two rational numbers. -/
def sequenceCons : Stream'.Seq Rat := Stream'.Seq.cons 1 (Stream'.Seq.cons 2 Stream'.Seq.nil)

/-- The second components of a sequence of two pairs. -/
def sequenceMap : Stream'.Seq Rat :=
  Stream'.Seq.map Prod.snd
    (Stream'.Seq.cons ((1 : Rat), 2) (Stream'.Seq.cons (3, 4) Stream'.Seq.nil))

/-- The squares of the rational numbers from 0 on, which a step gives from a seed on. -/
def streamUnfold : Stream' Rat :=
  Stream'.corec' (fun (number : Rat) ↦ (number * number, number + 1)) 0

/-- The numbers of Fibonacci, which a step that takes its seed apart and binds a value gives. -/
def streamUnfoldPattern : Stream' Rat :=
  Stream'.corec' (fun ((first, second) : Rat × Rat) ↦
    let sum := first + second
    (first, second, sum)) (0, 1)

/-- The sequence of a rational number, which a step that maps an option gives once and then ends. -/
def sequenceUnfold : Stream'.Seq Rat :=
  Stream'.Seq.corec
    (fun (option : Option Rat) ↦ Option.map (fun number ↦ (number, (none : Option Rat))) option)
    (some 1)

/-- The differences and the sums that a step gives from 0 upon 1, 2, and then 3 without end. -/
def streamMapAccum : Stream' Rat :=
  Stream'.mapAccum (fun (total number : Rat) ↦ (total - number, total + 2 * number)) 0
    (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3)))

/-- The states that a step gives from 1 upon 1, 2, and then 3 without end. -/
def streamScan : Stream' Rat :=
  Stream'.scan (fun (total number : Rat) ↦ total * 2 + number) 1
    (Stream'.cons 1 (Stream'.cons 2 (Stream'.const 3)))

/-- The rational numbers from 0 on, which a step gives as the right summand of a sum. -/
def sumGetRight : Stream'.Seq Rat :=
  Stream'.Seq.corec
    (fun (number : Rat) ↦ (Sum.inr (number, number + 1) : Rat ⊕ (Rat × Rat)).getRight?) 0

/-- The computation that gives a rational number. -/
def monadPure : ReaderT PUnit (Except Rat) Rat := pure 7

/-- The computation that gives the difference of the value that a computation gives and 3. -/
def monadMap : ReaderT PUnit (Except Rat) Rat :=
  (fun number ↦ number - 3) <$> (pure 2 : ReaderT PUnit (Except Rat) Rat)

/-- The computation that maps a computation that fails, and fails as it does. -/
def monadMapFails : ReaderT PUnit (Except Rat) Rat :=
  (fun number ↦ number - 3) <$> (throw 4 : ReaderT PUnit (Except Rat) Rat)

/-- The computation that gives the difference of two values that computations give one after
another. -/
def monadBind : ReaderT PUnit (Except Rat) Rat :=
  (pure 2 : ReaderT PUnit (Except Rat) Rat) >>= fun number ↦
    (fun other ↦ number - other) <$> (pure 5 : ReaderT PUnit (Except Rat) Rat)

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

/-- The rational number that an option holds. -/
def optionGetD : Rat := (some (1 : Rat)).getD 2

/-- The default of an option that holds none. -/
def optionGetDNone : Rat := (none : Option Rat).getD 2

/-- The quotient of two rational numbers, in lowest terms with its sign in the numerator. -/
def rationalDivide : Rat := (Rat.div? 4 (-6)).getD 7

/-- The default of the quotient by 0, which is none. -/
def rationalDivideZero : Rat := (Rat.div? 4 0).getD 7

/-- The difference of the values of two options, which tells the first value from the second. -/
def optionMap₂ : Rat :=
  (Option.map₂ (fun (first second : Rat) ↦ first - second) (some 5) (some 2)).getD 7

/-- The default of the binary map of two options whose first holds none. -/
def optionMap₂First : Rat :=
  (Option.map₂ (fun (first second : Rat) ↦ first - second) none (some 2)).getD 7

/-- The default of the binary map of two options whose second holds none. -/
def optionMap₂Second : Rat :=
  (Option.map₂ (fun (first second : Rat) ↦ first - second) (some 5) none).getD 7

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

end Falkara.Translation.Vectors

translation_vector rationalLiteral Falkara.Translation.Vectors.rationalLiteral
translation_vector rationalNegate Falkara.Translation.Vectors.rationalNegate
translation_vector rationalAdd Falkara.Translation.Vectors.rationalAdd
translation_vector rationalSubtract Falkara.Translation.Vectors.rationalSubtract
translation_vector rationalMultiply Falkara.Translation.Vectors.rationalMultiply
translation_vector streamConst Falkara.Translation.Vectors.streamConst
translation_vector streamCons Falkara.Translation.Vectors.streamCons
translation_vector streamTail Falkara.Translation.Vectors.streamTail
translation_vector streamZip Falkara.Translation.Vectors.streamZip
translation_vector streamMap Falkara.Translation.Vectors.streamMap
translation_vector sequenceCons Falkara.Translation.Vectors.sequenceCons
translation_vector sequenceMap Falkara.Translation.Vectors.sequenceMap
translation_vector streamUnfold Falkara.Translation.Vectors.streamUnfold
translation_vector streamUnfold Falkara.Translation.Vectors.streamUnfoldPattern
translation_vector optionMap Falkara.Translation.Vectors.sequenceUnfold
translation_vector sequenceUnfold Falkara.Translation.Vectors.sequenceUnfold
translation_vector sumGetRight Falkara.Translation.Vectors.sumGetRight
translation_vector streamMapAccum Falkara.Translation.Vectors.streamMapAccum
translation_vector streamScan Falkara.Translation.Vectors.streamScan
translation_vector monadPure Falkara.Translation.Vectors.monadPure
translation_vector monadMap Falkara.Translation.Vectors.monadMap
translation_vector monadMap Falkara.Translation.Vectors.monadMapFails
translation_vector monadBind Falkara.Translation.Vectors.monadBind
translation_vector monadBind Falkara.Translation.Vectors.monadBindFirstFails
translation_vector monadBind Falkara.Translation.Vectors.monadBindSecondFails
translation_vector computationFail Falkara.Translation.Vectors.monadBindSecondFails
translation_vector sumMap Falkara.Translation.Vectors.sumMap
translation_vector sumMap Falkara.Translation.Vectors.sumMapLeft
translation_vector optionGetD Falkara.Translation.Vectors.optionGetD
translation_vector optionGetD Falkara.Translation.Vectors.optionGetDNone
translation_vector monadicStreamUnfold Falkara.Translation.Vectors.monadicStreamUnfold
translation_vector monadicStreamUnfoldOption Falkara.Translation.Vectors.monadicStreamUnfoldOption
translation_vector monadicStreamUnfoldOption
  Falkara.Translation.Vectors.monadicStreamUnfoldOptionFails
translation_vector monadicStreamMapAccum Falkara.Translation.Vectors.monadicStreamMapAccum
translation_vector monadicStreamScan Falkara.Translation.Vectors.monadicStreamScan
translation_vector monadicStreamMap Falkara.Translation.Vectors.monadicStreamMap
translation_vector resumptionUnfold Falkara.Translation.Vectors.resumptionUnfold
translation_vector monadicResumptionUnfold Falkara.Translation.Vectors.monadicResumptionUnfold
translation_vector monadicResumptionUnfold
  Falkara.Translation.Vectors.monadicResumptionUnfoldFails
translation_vector rationalDivide Falkara.Translation.Vectors.rationalDivide
translation_vector rationalDivide Falkara.Translation.Vectors.rationalDivideZero
translation_vector optionMap₂ Falkara.Translation.Vectors.optionMap₂
translation_vector optionMap₂ Falkara.Translation.Vectors.optionMap₂First
translation_vector optionMap₂ Falkara.Translation.Vectors.optionMap₂Second

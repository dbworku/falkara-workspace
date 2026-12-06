/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Falkara.Presentation.Rational
public import Falkara.Simulation.MonadicResumption

import Translation.Command

/-!
# Vectors

The module gives every primitive whose rule assumes a statement of its target a vector: a closed
declaration that applies the primitive to values, whose value Lean computes, against which a target
checks the expression that its rule gives the same application. A rational number takes its value,
and a stream and a sequence the values of their first elements.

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

The checked quotient and the binary map of two options give an option, so their vectors read it by
its default, as the vectors of the streams in a monad do: a quotient whose sign lies in the divisor
and whose terms have a common factor, so that a target that divides the wrong way round, leaves the
sign in the denominator, or does not reduce fails its vector, and the quotient by 0, so that a
target that gives it a value fails its vector, and the binary map by a function that tells its two
values apart, with a value in both options and with none in either.

A resumption takes its prefixes of every count of steps up to four, and so does a resumption in the
model of Effect, whose result is the number of the step that gives it rather than a constant, so
that a target that ends a step early or late fails its vector, and whose second vector fails after
an output, so that a target that reads the failure as a result fails its vector. The outputs of a
resumption and of a resumption in that model take the same resumptions, written out, as a vector
names no other vector: the outputs of the first end with the resumption and leave its result out,
and those of the second fail where the resumption fails.

The functions of the strings, the characters, the lists, the natural numbers, and the booleans take
vectors that the usual wrong rule fails: a string of a character beyond the units of UTF-16, which a
target that splits a string into its units fails, the capitals of letters beyond {lit}`a` to
{lit}`z`, which a target that capitalizes every letter fails, a predicate that fails at the last
element and a list that is empty, a prefix that ends at the first element of which the predicate
fails, which a target that filters fails, a left fold whose function tells its two parameters and
the order of the elements apart, which a target that folds from the right or swaps the parameters
fails, and a string followed by a character, which a target that puts the character first fails. A
boolean, a character, and a natural number that a vector compares come from the elements of a list
that a function maps, so that a target compares no two literals, which TypeScript refuses where they
are different strings. The sum and the product of two natural numbers take a number near $`2^{53}`,
which a target that computes in fewer bits fails, the truncated difference a subtrahend greater than
the minuend, which a target that gives a negative number fails, and the choice by a boolean takes
vectors of its readings, a choice by a decided proposition, one whose branches take its proof, and a
match by literals.

The functions of the other numbers take vectors at the edges where the usual wrong rule fails: a
quotient and a remainder by 0, integers of every pair of signs, whose quotient and remainder are
those of Euclid, and results that JavaScript writes as {lit}`-0`, integers of 8 and of 32 bits whose
sums, differences, and products wrap and whose shifts reach the width and beyond it, a numeral
beyond 8 bits, floats of {lit}`-0`, of NaN, and beyond the greatest float, halves, which a target
that rounds a half up fails, and floats beyond the integers of a width. Every list of floats is
computed by the compiled code of Lean rather than by the kernel, which unfolds no rounding of a
float. An array of bytes or of floats takes its first element after a push, which a target that
pushes onto an empty copy fails, and an element beyond its end, which takes the default of its
elements. -/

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
  Stream'.scanl (fun (total number : Rat) ↦ total * 2 + number) 1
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

/-- The rational number that an option holds. -/
def optionGetD : Rat := (some (1 : Rat)).getD 2

/-- The default of an option that holds none. -/
def optionGetDNone : Rat := (none : Option Rat).getD 2

/-- The quotient of two rational numbers by the division of Mathlib, in lowest terms with its sign
in the numerator. -/
def rationalQuotient : Rat := 4 / -6

/-- The quotient by 0 by the division of Mathlib, which is 0. -/
def rationalQuotientZero : Rat := 4 / 0

/-- The lesser of two rational numbers, the second. -/
def rationalMinimum : Rat := min 2 (-3)

/-- The lesser of two rational numbers, the first. -/
def rationalMinimumFirst : Rat := min (1 / 2) (2 / 3)

/-- The greater of two rational numbers, the first. -/
def rationalMaximum : Rat := max 2 (-3)

/-- The greater of two rational numbers, the second. -/
def rationalMaximumSecond : Rat := max (1 / 2) (2 / 3)

/-- Whether 1, 2, and 3 are each less than 2. -/
def rationalLessThan : List Bool := [(1 : Rat), 2, 3].map fun x ↦ decide (x < 2)

/-- Whether 1, 2, and 3 are each at most 2. -/
def rationalLessEqual : List Bool := [(1 : Rat), 2, 3].map fun x ↦ decide (x ≤ 2)

/-- Whether 1, 2, and 3 are each equal to 2. -/
def rationalEquals : List Bool := [(1 : Rat), 2, 3].map fun x ↦ decide (x = 2)

/-- The disjunction of every pair of booleans. -/
def booleanOr : List Bool :=
  [(false, false), (false, true), (true, false), (true, true)].map fun (a, b) ↦ a || b

/-- The first of 1 and 2 where a boolean holds, and the second where it does not. -/
def booleanCond : List Rat := [true, false].map fun c ↦ cond c 1 2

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

/-- The characters of a string of a letter, a character beyond the units of UTF-16, and a
period. -/
def stringCharacters : List Char := "a😀.".toList

/-- The string of a letter and a character beyond the units of UTF-16. -/
def stringOfCharacters : String := String.ofList ['C', '😀']

/-- The number of the characters of a string of a letter and a character beyond the units of
UTF-16. -/
def arrayLength : ℕ := "a😀".toList.length

/-- Whether 2 and 3 are at most 2. -/
def naturalLessEqual : List Bool := [2, 3].map fun (number : ℕ) ↦ decide (number ≤ 2)

/-- Whether both of two booleans hold, for three pairs of them. -/
def booleanAnd : List Bool :=
  [(true, false), (true, true), (false, true)].map fun ((first, second) : Bool × Bool) ↦
    first && second

/-- Whether two booleans do not hold. -/
def booleanNot : List Bool := [true, false].map fun (value : Bool) ↦ !value

/-- The infimum of every pair of booleans in their Boolean algebra, their conjunction. -/
def booleanInf : List Bool :=
  [(false, false), (false, true), (true, false), (true, true)].map
    fun ((first, second) : Bool × Bool) ↦ first ⊓ second

/-- The supremum of every pair of booleans in their Boolean algebra, their disjunction. -/
def booleanSup : List Bool :=
  [(false, false), (false, true), (true, false), (true, true)].map
    fun ((first, second) : Bool × Bool) ↦ first ⊔ second

/-- The complement of two booleans in their Boolean algebra, their negation. -/
def booleanCompl : List Bool := [true, false].map fun (value : Bool) ↦ valueᶜ

/-- Whether the first of two booleans implies the second, for every pair of them. -/
def booleanImplies : List Bool :=
  [(false, false), (false, true), (true, false), (true, true)].map
    fun ((first, second) : Bool × Bool) ↦ first ⇨ second

/-- Whether exactly one of two booleans holds, for every pair of them. -/
def booleanExclusiveOr : List Bool :=
  [(false, false), (false, true), (true, false), (true, true)].map
    fun ((first, second) : Bool × Bool) ↦ symmDiff first second

/-- Whether two booleans are equivalent, for every pair of them. -/
def booleanEquivalent : List Bool :=
  [(false, false), (false, true), (true, false), (true, true)].map
    fun ((first, second) : Bool × Bool) ↦ bihimp first second

/-- Whether the first of two booleans holds and the second does not, for every pair of them. -/
def booleanDifference : List Bool :=
  [(false, false), (false, true), (true, false), (true, true)].map
    fun ((first, second) : Bool × Bool) ↦ first \ second

/-- Whether every character of three lists is no period: of a list without one, of a list that
ends with one, and of the empty list. -/
def arrayEvery : List Bool :=
  [['a', 'b'], ['a', '.'], []].map fun (characters : List Char) ↦
    characters.all fun character ↦ character != '.'

/-- Whether two names, one in capitals, are names of devices. -/
def arrayContainsString : List Bool :=
  ["NUL", "nul"].map fun (name : String) ↦ ["CON", "NUL"].contains name

/-- Whether two characters are elements of a list of characters. -/
def arrayContainsCharacter : List Bool :=
  "bc".toList.map fun character ↦ ['a', 'b'].contains character

/-- Whether two natural numbers are elements of a list of natural numbers. -/
def arrayContainsNatural : List Bool :=
  [2, 3].map fun (number : ℕ) ↦ [1, 2].contains number

/-- Whether two booleans are elements of a list of booleans. -/
def arrayContainsBoolean : List Bool :=
  [true, false].map fun (value : Bool) ↦ [true].contains value

/-- Whether three lists start with a hyphen-minus: one that does, one that ends with it, and the
empty list. -/
def arrayHead : List Bool :=
  [['-', 'a'], ['a', '-'], []].map fun (characters : List Char) ↦
    characters.head?.any fun character ↦ character == '-'

/-- Whether three lists end with a hyphen-minus: one that starts with it, one that does, and the
empty list. -/
def arrayLast : List Bool :=
  [['-', 'a'], ['a', '-'], []].map fun (characters : List Char) ↦
    characters.getLast?.any fun character ↦ character == '-'

/-- The characters of a string before its first period. -/
def arrayTakeWhile : List Char := "a.b.c".toList.takeWhile fun character ↦ character != '.'

/-- The capitals of the letters {lit}`a` and {lit}`z`, of a capital, of letters beyond {lit}`a` to
{lit}`z`, and of the characters after {lit}`z` and before {lit}`a`. -/
def arrayMap : List Char :=
  ['a', 'z', 'A', 'ı', 'ß', '{', '`'].map fun character ↦ character.toUpper

/-- Whether the characters of a string are the letter {lit}`a`. -/
def characterEquals : List Bool := "aA".toList.map fun character ↦ character == 'a'

/-- Whether the characters of a string differ from the letter {lit}`a`. -/
def characterNotEquals : List Bool := "aA".toList.map fun character ↦ character != 'a'

/-- Whether 2 and 3 are 2. -/
def naturalEquals : List Bool := [2, 3].map fun (number : ℕ) ↦ decide (number = 2)

/-- Whether 2 and 3 differ from 2. -/
def naturalNotEquals : List Bool := [2, 3].map fun (number : ℕ) ↦ decide (number ≠ 2)

/-- Whether 1 and 2 are less than 2. -/
def naturalLessThan : List Bool := [1, 2].map fun (number : ℕ) ↦ decide (number < 2)

/-- The sums of 2 and each of 0, 3, and $`2^{52}`. -/
def naturalAdd : List ℕ := [0, 3, 4503599627370496].map fun (number : ℕ) ↦ number + 2

/-- The truncated differences of 2 and of 5 less 3. -/
def naturalSub : List ℕ := [2, 5].map fun (number : ℕ) ↦ number - 3

/-- The products of 3 and each of 0, 3, and $`2^{51}`. -/
def naturalMul : List ℕ := [0, 3, 2251799813685248].map fun (number : ℕ) ↦ number * 3

/-- The lesser of 2 and 3 and of 5 and 3. -/
def naturalMin : List ℕ := [2, 5].map fun (number : ℕ) ↦ min number 3

/-- The greater of 2 and 3 and of 5 and 3. -/
def naturalMax : List ℕ := [2, 5].map fun (number : ℕ) ↦ max number 3

/-- The left folds from 5 of the list of 1, 2, and 3 and of the empty list by doubling the value
before and adding the element. -/
def arrayFoldl : List ℕ :=
  [[1, 2, 3], []].map fun (numbers : List ℕ) ↦
    numbers.foldl (fun accumulator number ↦ accumulator * 2 + number) 5

/-- The empty string and the string of the letter {lit}`a`, each followed by the letter
{lit}`b`. -/
def stringPush : List String := ["", "a"].map fun (string : String) ↦ string.push 'b'

/-- The distances of 1 and of 4 from 3, by a choice by a decided proposition of their order. -/
def choiceByProposition : List ℕ :=
  [1, 4].map fun (number : ℕ) ↦ if number < 3 then 3 - number else number - 3

/-- The distances of 1 and of 4 from 3, by a choice by a decided proposition of their order whose
branches take its proof and never use it. -/
def choiceByProof : List ℕ :=
  [1, 4].map fun (number : ℕ) ↦ if _less : number < 3 then 3 - number else number - 3

/-- The values of a match of 0, 1, 2, and 5 by the literals 0 and 1 and a pattern that takes
every other number. -/
def choiceByLiterals : List ℕ :=
  [0, 1, 2, 5].map fun (number : ℕ) ↦
    match number with
    | 0 => 7
    | 1 => 8
    | other => other + 1

/-- Whether 1, 2, and 3 are at least 2 and greater than 2, by the orders that unfold to the order
of the natural numbers with their operands swapped. -/
def naturalOrder : List (Bool × Bool) :=
  [1, 2, 3].map fun (number : ℕ) ↦ (decide (number ≥ 2), decide (number > 2))

/-- The quotients and the remainders of 7 by 2 and by 0, of 0 by 3, and of $`2^{53} - 1` by 2. -/
def naturalDivMod : List (ℕ × ℕ) :=
  [(7, 2), (7, 0), (0, 3), (9007199254740991, 2)].map fun ((a, b) : ℕ × ℕ) ↦ (a / b, a % b)

/-- The sum, the difference, the product, the quotient, the remainder, the lesser, the greater, and
the negation of the first of integers of every pair of signs, by 0, and of 0, whose results hold
no {lit}`-0`. -/
def integerArithmetic : List (List ℤ) :=
  [(7, 2), (-7, 2), (7, -2), (-7, -2), (7, 0), (0, -2), (-4, 2), (-4, -2)].map
    fun ((a, b) : ℤ × ℤ) ↦ [a + b, a - b, a * b, a / b, a % b, min a b, max a b, -a]

/-- Whether two integers are equal, differ, and are in order, for three pairs of them. -/
def integerOrder : List (List Bool) :=
  [(2, 3), (3, 3), (-3, 2)].map fun ((a, b) : ℤ × ℤ) ↦
    [decide (a = b), decide (a ≠ b), decide (a < b), decide (a ≤ b)]

/-- The natural numbers that integers of both signs, an integer of a natural number, and its
constructor give, by truncation and by their absolute values. -/
def integerToNatural : List (ℕ × ℕ) :=
  [-3, 0, 4, ((5 : ℕ) : ℤ), Int.ofNat 6].map fun (a : ℤ) ↦ (a.toNat, a.natAbs)

/-- The sum, the difference, the product, the quotient, the remainder, the conjunction, the
disjunction, the exclusive or, and the shifts of integers of 8 bits, by 0, by shifts of 8 bits and
beyond, and of a numeral beyond 8 bits, and the complement of the first. -/
def uint8Arithmetic : List (List UInt8) :=
  [(200, 100), (3, 5), (7, 0), (255, 2), (300, 9)].map fun ((a, b) : UInt8 × UInt8) ↦
    [a + b, a - b, a * b, a / b, a % b, a &&& b, a ||| b, a ^^^ b, a <<< b, a >>> b, ~~~a]

/-- Whether two integers of 8 bits are equal, differ, and are in order, for three pairs of them. -/
def uint8Order : List (List Bool) :=
  [(2, 3), (3, 3), (200, 2)].map fun ((a, b) : UInt8 × UInt8) ↦
    [decide (a = b), decide (a ≠ b), decide (a < b), decide (a ≤ b)]

/-- The integers of 8 and of 32 bits of natural numbers within and beyond both sizes, and their
conversions to each other, as natural numbers. -/
def uintConversions : List (List ℕ) :=
  [0, 255, 256, 4294967301].map fun (number : ℕ) ↦
    [(UInt8.ofNat number).toNat, (UInt8.ofNat number).toUInt32.toNat,
      (UInt32.ofNat number).toNat, (UInt32.ofNat number).toUInt8.toNat]

/-- The sum, the difference, the product, the quotient, the remainder, the conjunction, the
disjunction, the exclusive or, and the shifts of integers of 32 bits, by 0, by a shift beyond 32
bits, and a product beyond 32 bits, and the complement of the first. -/
def uint32Arithmetic : List (List UInt32) :=
  [(4000000000, 500000000), (3, 5), (7, 0), (65537, 65537), (1, 33)].map
    fun ((a, b) : UInt32 × UInt32) ↦
      [a + b, a - b, a * b, a / b, a % b, a &&& b, a ||| b, a ^^^ b, a <<< b, a >>> b, ~~~a]

/-- Whether two integers of 32 bits are equal, differ, and are in order, for three pairs of them. -/
def uint32Order : List (List Bool) :=
  [(2, 3), (3, 3), (4000000000, 2)].map fun ((a, b) : UInt32 × UInt32) ↦
    [decide (a = b), decide (a ≠ b), decide (a < b), decide (a ≤ b)]

/-- The sum, the difference, the product, the quotient, the minimum, and the maximum of floats,
by 0, of 0 and of {lit}`-0`, and beyond the greatest float, and the negation, the square root, and
the absolute value of the first. -/
def floatArithmetic : List (List Float) :=
  [(2.5, -0.5), (0.1, 0.2), (1, 0), (-1, 0), (0, 0), (-0.0, 0), (1e300, 1e300)].map
    fun ((a, b) : Float × Float) ↦
      [a + b, a - b, a * b, a / b, min a b, max a b, -a, a.sqrt, a.abs]

/-- Whether two floats are in order, equal, and differ, for two pairs of them and for NaN. -/
def floatOrder : List (List Bool) :=
  [(1, 2), (2, 2), (0 / 0, 0 / 0)].map fun ((a, b) : Float × Float) ↦
    [decide (a < b), decide (a ≤ b), a == b, a != b]

/-- The floats rounded down of floats of both signs, of halves, of {lit}`-0`, of an infinity, and of
NaN. -/
def floatFloor : List Float :=
  [2.5, -2.5, -0.4, 0.5, -0.0, 1 / 0, 0 / 0].map fun float ↦ float.floor

/-- The floats rounded up of floats of both signs, of halves, of {lit}`-0`, of an infinity, and of
NaN. -/
def floatCeil : List Float :=
  [2.5, -2.5, -0.4, 0.5, -0.0, 1 / 0, 0 / 0].map fun float ↦ float.ceil

/-- The floats rounded to the nearest integer of floats of both signs, of halves, which round away
from 0, of {lit}`-0`, of an infinity, and of NaN. -/
def floatRound : List Float :=
  [2.5, -2.5, -0.4, 0.5, -0.0, 1 / 0, 0 / 0].map fun float ↦ float.round

/-- The floats of natural numbers below $`2^{53}`. -/
def floatOfNatural : List Float := [0, 3, 4503599627370497].map Float.ofNat

/-- The integers of 8 and of 32 bits of floats within both sizes, beyond them, negative, and NaN, as
natural numbers. -/
def floatToUInt : List (ℕ × ℕ) :=
  [255.9, 300.7, -3, 1e20, 0 / 0].map fun (x : Float) ↦ (x.toUInt8.toNat, x.toUInt32.toNat)

/-- The size of an array of bytes, its first byte and its byte past its end after a byte pushed, its
first byte after it is set, its first byte before, and its byte beyond its end, for two arrays. -/
def byteArray : List (ℕ × UInt8 × UInt8 × UInt8 × UInt8 × UInt8) :=
  [ByteArray.empty.push 4, ByteArray.mk #[1, 2, 255]].map fun (bytes : ByteArray) ↦
    (bytes.size, (bytes.push 7).get! 0, (bytes.push 7).get! bytes.size, (bytes.set! 0 9).get! 0,
      bytes.get! 0, bytes[5]!)

/-- The size of an array of floats, its first float and its float past its end after a float pushed,
its first float after it is set, its first float before, and its float beyond its end, for two
arrays. -/
def floatArray : List (ℕ × Float × Float × Float × Float × Float) :=
  [FloatArray.empty.push 4, FloatArray.mk #[-0.0, 2.5]].map fun (floats : FloatArray) ↦
    (floats.size, (floats.push 7).get! 0, (floats.push 7).get! floats.size,
      (floats.set! 0 9).get! 0, floats.get! 0, floats[5]!)

/-- The first element of the arrays of two lists, their size, and their second element, or 9 where
there is none. -/
def arrayGet : List (ℕ × ℕ × ℕ) :=
  [[1, 2, 3], [4]].map fun (numbers : List ℕ) ↦
    (numbers.toArray[0]!, numbers.toArray.size, numbers.toArray[1]?.getD 9)

translation_vector rationalLiteral rationalLiteral
translation_vector rationalNegate rationalNegate
translation_vector rationalAdd rationalAdd
translation_vector rationalSubtract rationalSubtract
translation_vector rationalMultiply rationalMultiply
translation_vector streamConst streamConst
translation_vector streamCons streamCons
translation_vector streamTail streamTail
translation_vector streamZip streamZip
translation_vector streamMap streamMap
translation_vector sequenceCons sequenceCons
translation_vector sequenceMap sequenceMap
translation_vector streamUnfold streamUnfold
translation_vector streamUnfold streamUnfoldPattern
translation_vector optionMap sequenceUnfold sequenceUnfold
translation_vector sumGetRight sumGetRight
translation_vector streamMapAccum streamMapAccum
translation_vector streamScan streamScan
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
translation_vector optionGetD optionGetD
translation_vector optionGetD optionGetDNone
translation_vector monadicStreamUnfold monadicStreamUnfold
translation_vector monadicStreamUnfoldOption monadicStreamUnfoldOption
translation_vector monadicStreamUnfoldOption monadicStreamUnfoldOptionFails
translation_vector monadicStreamMapAccum monadicStreamMapAccum
translation_vector monadicStreamScan monadicStreamScan
translation_vector monadicStreamMap monadicStreamMap
translation_vector resumptionUnfold resumptionUnfold
translation_vector monadicResumptionUnfold monadicResumptionUnfold
translation_vector monadicResumptionUnfold monadicResumptionUnfoldFails
translation_vector rationalDivide rationalDivide
translation_vector rationalDivide rationalDivideZero
translation_vector rationalQuotient rationalQuotient
translation_vector rationalQuotient rationalQuotientZero
translation_vector rationalMinimum rationalMinimum
translation_vector rationalMinimum rationalMinimumFirst
translation_vector rationalMaximum rationalMaximum
translation_vector rationalMaximum rationalMaximumSecond
translation_vector rationalLessThan rationalLessThan
translation_vector rationalLessEqual rationalLessEqual
translation_vector rationalEquals rationalEquals
translation_vector booleanOr booleanOr
translation_vector booleanCond booleanCond
translation_vector optionMap₂ optionMap₂
translation_vector optionMap₂ optionMap₂First
translation_vector optionMap₂ optionMap₂Second
translation_vector resumptionOutputs resumptionOutputs
translation_vector monadicResumptionOutputs monadicResumptionOutputs
translation_vector monadicResumptionOutputs monadicResumptionOutputsFails
translation_vector stringCharacters stringCharacters
translation_vector stringOfCharacters stringOfCharacters
translation_vector arrayLength arrayLength
translation_vector naturalLessEqual naturalLessEqual
translation_vector booleanAnd booleanAnd
translation_vector booleanNot booleanNot
translation_vector booleanAnd booleanInf
translation_vector booleanOr booleanSup
translation_vector booleanNot booleanCompl
translation_vector booleanImplies booleanImplies
translation_vector booleanExclusiveOr booleanExclusiveOr
translation_vector booleanEquivalent booleanEquivalent
translation_vector booleanDifference booleanDifference
translation_vector arrayEvery arrayEvery
translation_vector arrayContains arrayContainsString
translation_vector arrayContains arrayContainsCharacter
translation_vector arrayContains arrayContainsNatural
translation_vector arrayContains arrayContainsBoolean
translation_vector arrayHead optionAny arrayHead
translation_vector arrayLast optionAny arrayLast
translation_vector arrayTakeWhile arrayTakeWhile
translation_vector arrayMap characterToUpper arrayMap
translation_vector characterEquals characterEquals
translation_vector characterNotEquals characterNotEquals
translation_vector naturalEquals naturalEquals
translation_vector naturalNotEquals naturalNotEquals
translation_vector naturalLessThan naturalLessThan
translation_vector naturalAdd naturalAdd
translation_vector naturalSub naturalSub
translation_vector naturalMul naturalMul
translation_vector naturalMin naturalMin
translation_vector naturalMax naturalMax
translation_vector arrayFoldl arrayFoldl
translation_vector stringPush stringPush
translation_vector booleanCond choiceByProposition
translation_vector booleanCond choiceByProof
translation_vector booleanCond choiceByLiterals
translation_vector naturalLessEqual naturalLessThan naturalOrder
translation_vector naturalDiv naturalMod naturalDivMod
translation_vector integerNegate integerAdd integerSub integerMul integerDiv integerMod integerMin
  integerMax integerArithmetic
translation_vector integerEquals integerNotEquals integerLessThan integerLessEqual integerOrder
translation_vector integerToNatural integerAbsolute integerToNatural
translation_vector uint8Add uint8Sub uint8Mul uint8Div uint8Mod uint8And uint8Or uint8Xor
  uint8ShiftLeft uint8ShiftRight uint8Complement uint8Arithmetic
translation_vector uint8Equals uint8NotEquals uint8LessThan uint8LessEqual uint8Order
translation_vector uint32Add uint32Sub uint32Mul uint32Div uint32Mod uint32And uint32Or uint32Xor
  uint32ShiftLeft uint32ShiftRight uint32Complement uint32Arithmetic
translation_vector uint32Equals uint32NotEquals uint32LessThan uint32LessEqual uint32Order
translation_vector uint8OfNatural uint32OfNatural uint32ToUInt8 uintConversions
translation_vector floatNegate floatAdd floatSub floatMul floatDiv floatMin floatMax floatSqrt
  floatAbsolute floatArithmetic
translation_vector floatLessThan floatLessEqual floatEquals floatNotEquals floatOrder
translation_vector floatFloor floatFloor
translation_vector floatCeil floatCeil
translation_vector floatRound floatRound
translation_vector floatOfNatural floatOfNatural
translation_vector floatToUInt8 floatToUInt32 floatToUInt
translation_vector byteArrayOfArray byteArraySize byteArrayGet byteArrayPush byteArraySet byteArray
translation_vector floatArrayOfArray floatArraySize floatArrayGet floatArrayPush floatArraySet
  floatArray
translation_vector arrayGet arrayGetOption arraySize arrayGet

end Falkara.Translation.Vectors

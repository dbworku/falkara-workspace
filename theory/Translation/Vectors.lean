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
match by literals. -/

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
translation_vector monadMap₂ Falkara.Translation.Vectors.monadMap₂
translation_vector monadMap₂ Falkara.Translation.Vectors.monadMap₂FirstFails
translation_vector monadMap₂ Falkara.Translation.Vectors.monadMap₂SecondFails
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
translation_vector rationalQuotient Falkara.Translation.Vectors.rationalQuotient
translation_vector rationalQuotient Falkara.Translation.Vectors.rationalQuotientZero
translation_vector rationalMinimum Falkara.Translation.Vectors.rationalMinimum
translation_vector rationalMinimum Falkara.Translation.Vectors.rationalMinimumFirst
translation_vector rationalMaximum Falkara.Translation.Vectors.rationalMaximum
translation_vector rationalMaximum Falkara.Translation.Vectors.rationalMaximumSecond
translation_vector rationalLessThan Falkara.Translation.Vectors.rationalLessThan
translation_vector rationalLessEqual Falkara.Translation.Vectors.rationalLessEqual
translation_vector rationalEquals Falkara.Translation.Vectors.rationalEquals
translation_vector booleanOr Falkara.Translation.Vectors.booleanOr
translation_vector booleanCond Falkara.Translation.Vectors.booleanCond
translation_vector optionMap₂ Falkara.Translation.Vectors.optionMap₂
translation_vector optionMap₂ Falkara.Translation.Vectors.optionMap₂First
translation_vector optionMap₂ Falkara.Translation.Vectors.optionMap₂Second
translation_vector resumptionOutputs Falkara.Translation.Vectors.resumptionOutputs
translation_vector monadicResumptionOutputs Falkara.Translation.Vectors.monadicResumptionOutputs
translation_vector monadicResumptionOutputs
  Falkara.Translation.Vectors.monadicResumptionOutputsFails
translation_vector stringCharacters Falkara.Translation.Vectors.stringCharacters
translation_vector stringOfCharacters Falkara.Translation.Vectors.stringOfCharacters
translation_vector arrayLength Falkara.Translation.Vectors.arrayLength
translation_vector naturalLessEqual Falkara.Translation.Vectors.naturalLessEqual
translation_vector booleanAnd Falkara.Translation.Vectors.booleanAnd
translation_vector booleanNot Falkara.Translation.Vectors.booleanNot
translation_vector booleanAnd Falkara.Translation.Vectors.booleanInf
translation_vector booleanOr Falkara.Translation.Vectors.booleanSup
translation_vector booleanNot Falkara.Translation.Vectors.booleanCompl
translation_vector booleanImplies Falkara.Translation.Vectors.booleanImplies
translation_vector booleanExclusiveOr Falkara.Translation.Vectors.booleanExclusiveOr
translation_vector booleanEquivalent Falkara.Translation.Vectors.booleanEquivalent
translation_vector booleanDifference Falkara.Translation.Vectors.booleanDifference
translation_vector arrayEvery Falkara.Translation.Vectors.arrayEvery
translation_vector arrayContains Falkara.Translation.Vectors.arrayContainsString
translation_vector arrayContains Falkara.Translation.Vectors.arrayContainsCharacter
translation_vector arrayContains Falkara.Translation.Vectors.arrayContainsNatural
translation_vector arrayContains Falkara.Translation.Vectors.arrayContainsBoolean
translation_vector arrayHead Falkara.Translation.Vectors.arrayHead
translation_vector arrayLast Falkara.Translation.Vectors.arrayLast
translation_vector optionAny Falkara.Translation.Vectors.arrayHead
translation_vector optionAny Falkara.Translation.Vectors.arrayLast
translation_vector arrayTakeWhile Falkara.Translation.Vectors.arrayTakeWhile
translation_vector arrayMap Falkara.Translation.Vectors.arrayMap
translation_vector characterToUpper Falkara.Translation.Vectors.arrayMap
translation_vector characterEquals Falkara.Translation.Vectors.characterEquals
translation_vector characterNotEquals Falkara.Translation.Vectors.characterNotEquals
translation_vector naturalEquals Falkara.Translation.Vectors.naturalEquals
translation_vector naturalNotEquals Falkara.Translation.Vectors.naturalNotEquals
translation_vector naturalLessThan Falkara.Translation.Vectors.naturalLessThan
translation_vector naturalAdd Falkara.Translation.Vectors.naturalAdd
translation_vector naturalSub Falkara.Translation.Vectors.naturalSub
translation_vector naturalMul Falkara.Translation.Vectors.naturalMul
translation_vector naturalMin Falkara.Translation.Vectors.naturalMin
translation_vector naturalMax Falkara.Translation.Vectors.naturalMax
translation_vector arrayFoldl Falkara.Translation.Vectors.arrayFoldl
translation_vector stringPush Falkara.Translation.Vectors.stringPush
translation_vector booleanCond Falkara.Translation.Vectors.choiceByProposition
translation_vector booleanCond Falkara.Translation.Vectors.choiceByProof
translation_vector booleanCond Falkara.Translation.Vectors.choiceByLiterals

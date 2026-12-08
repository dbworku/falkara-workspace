/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Falkara.Presentation.Rational
public import Translation.Vectors.Computation -- shake: keep
public import Translation.Vectors.Number -- shake: keep
public import Translation.Vectors.Stream -- shake: keep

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

The checked quotient and the binary map of two options give an option, so their vectors read it by
its default, as the vectors of the streams in a monad do: a quotient whose sign lies in the divisor
and whose terms have a common factor, so that a target that divides the wrong way round, leaves the
sign in the denominator, or does not reduce fails its vector, and the quotient by 0, so that a
target that gives it a value fails its vector, and the binary map by a function that tells its two
values apart, with a value in both options and with none in either.

The functions of the strings, the characters, the lists, and the booleans take vectors that the
usual wrong rule fails: a string of a character beyond the units of UTF-16, which a target that
splits a string into its units fails, the capitals of letters beyond {lit}`a` to {lit}`z`, which a
target that capitalizes every letter fails, a predicate that fails at the last element and a list
that is empty, a prefix that ends at the first element of which the predicate fails, which a target
that filters fails, a left fold whose function tells its two parameters and the order of the
elements apart, which a target that folds from the right or swaps the parameters fails, and a
string followed by a character, which a target that puts the character first fails. A boolean and a
character that a vector compares come from the elements of a list that a function maps, so that a
target compares no two literals, which TypeScript refuses where they are different strings. The
choice by a boolean takes vectors of its readings, a choice by a decided proposition, one whose
branches take its proof, and a match by literals. -/

@[expose] public section

namespace Falkara.Translation.Vectors

/-- A negative fraction whose numerator exceeds the safe integer range of a number. -/
def rationalFraction : Rat := mkRat (-18014398509481986) 10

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

/-- The characters of a string of a letter, a character beyond the units of UTF-16, and a period. -/
def stringCharacters : List Char := "a😀.".toList

/-- The string of a letter and a character beyond the units of UTF-16. -/
def stringOfCharacters : String := String.ofList ['C', '😀']

/-- The number of the characters of a string of a letter and a character beyond the units of
UTF-16. -/
def arrayLength : ℕ := "a😀".toList.length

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

/-- The left folds from 5 of the list of 1, 2, and 3 and of the empty list by doubling the value
before and adding the element. -/
def arrayFoldl : List ℕ :=
  [[1, 2, 3], []].map fun (numbers : List ℕ) ↦
    numbers.foldl (fun accumulator number ↦ accumulator * 2 + number) 5

/-- The empty string and the string of the letter {lit}`a`, each followed by the letter {lit}`b`. -/
def stringPush : List String := ["", "a"].map fun (string : String) ↦ string.push 'b'

/-- The values of 0, 1, 2, and 5 under a choice by a decided proposition, a dependent choice whose
branches ignore the proof, and a match by the literals 0 and 1. -/
def choiceByDecided : List ℕ :=
  [0, 1, 2, 5].map fun (number : ℕ) ↦
    if number < 2 then
      match number with
      | 0 => 7
      | 1 => 8
      | other => other
    else if _big : 4 < number then number - 4 else number + 1

/-- The first element incremented, the size, the second element or 9 where there is none, and the
second element or the default 0 where there is none, for arrays including a leading 0. -/
def arrayGet : List (ℕ × ℕ × ℕ × ℕ) :=
  [[0, 2, 3], [4]].map fun (numbers : List ℕ) ↦
    (numbers.toArray[0]! + 1, numbers.toArray.size, numbers.toArray[1]?.getD 9,
      numbers.toArray[1]!)

translation_vector rationalLiteral rationalLiteral
translation_vector rationalNegate rationalNegate
translation_vector rationalAdd rationalAdd
translation_vector rationalSubtract rationalSubtract
translation_vector rationalMultiply rationalMultiply
translation_vector optionGetD optionGetD
translation_vector optionGetD optionGetDNone
translation_vector rationalDivide rationalDivide
translation_vector rationalDivide rationalDivideZero
translation_vector rationalQuotient rationalQuotient
translation_vector rationalQuotient rationalQuotientZero
translation_vector rationalQuotient rationalFraction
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
translation_vector stringCharacters stringCharacters
translation_vector stringOfCharacters stringOfCharacters
translation_vector arrayLength arrayLength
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
translation_vector arrayHead optionAny arrayHead
translation_vector arrayLast optionAny arrayLast
translation_vector arrayTakeWhile arrayTakeWhile
translation_vector arrayMap characterToUpper arrayMap
translation_vector characterEquals characterEquals
translation_vector characterNotEquals characterNotEquals
translation_vector arrayFoldl arrayFoldl
translation_vector stringPush stringPush
translation_vector booleanCond choiceByDecided
translation_vector arrayGet arrayGetOption arraySize arrayGet

end Falkara.Translation.Vectors

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Falkara.Mathlib.Stream
public import Mathlib.Data.Seq.Defs
public import Mathlib.Tactic.ToAdditive

import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Finiteness.Attr
import Mathlib.Tactic.SetLike
import Translation.Command

/-!
# Stream

The module gives the primitives of the streams, the sequences, and the right summand of a sum their
vectors, whose rational numbers a target checks by the prefixes of the streams and the sequences.

## Implementation Notes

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
target that swaps the parameters, the components, or the order of the inputs fails its vector. -/

@[expose] public section

namespace Falkara.Translation.Vectors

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

end Falkara.Translation.Vectors

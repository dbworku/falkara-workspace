/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Kernel

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation

import Translation.Command

/-!
# Number

The module gives the primitives of the natural numbers, the integers, the integers of 8 and of 32
bits without sign, the floats, and the arrays of bytes and of floats their vectors.

## Implementation Notes

The functions of the natural numbers take vectors that the usual wrong rule fails. A natural number
that a vector compares comes from the elements of a list that a function maps, so that a target
compares no two literals. The sum and the product of two natural numbers take a number near
$`2^{53}`, which a target that computes in fewer bits fails, and the truncated difference a
subtrahend greater than the minuend, which a target that gives a negative number fails.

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

/-- Whether 2 and 3 are at most 2. -/
def naturalLessEqual : List Bool := [2, 3].map fun (number : ℕ) ↦ decide (number ≤ 2)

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

/-- Whether 1, 2, and 3 are at least 2 and greater than 2, by the orders that unfold to the order
of the natural numbers with their operands swapped. -/
def naturalOrder : List (Bool × Bool) :=
  [1, 2, 3].map fun (number : ℕ) ↦ (decide (number ≥ 2), decide (number > 2))

/-- The quotients and the remainders of 7 by 2 and by 0, of 0 by 3 and by 0, and of $`2^{53} - 1` by
2. -/
def naturalDivMod : List (ℕ × ℕ) :=
  [(7, 2), (7, 0), (0, 3), (0, 0), (9007199254740991, 2)].map fun ((a, b) : ℕ × ℕ) ↦ (a / b, a % b)

/-- The sum, the difference, the product, the quotient, the remainder, the lesser, the greater, and
the negation of the first of integers of every pair of signs, by 0, of 0, and at $`\pm(2^{53} - 1)`,
the bounds of the integers that a number holds exactly, whose results hold no {lit}`-0`. -/
def integerArithmetic : List (List ℤ) :=
  [(7, 2), (-7, 2), (7, -2), (-7, -2), (7, 0), (0, -2), (-4, 2), (-4, -2), (9007199254740990, 1),
      (-9007199254740990, -1), (-9007199254740991, 0)].map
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
  [(200, 100), (3, 5), (7, 0), (0, 1), (255, 8), (255, 255), (300, 9)].map
    fun ((a, b) : UInt8 × UInt8) ↦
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
  [(4000000000, 500000000), (3, 5), (7, 0), (65537, 65537), (4294967295, 4294967295), (1, 33)].map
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
  [(2.5, -0.5), (0.1, 0.2), (1, 0), (-1, 0), (0, 0), (-0.0, 0), (0, -0.0), (0 / 0, 1), (1, 0 / 0),
      (1e300, 1e300)].map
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
  [255.9, 256, 300.7, 4294967295.9, 4294967296, -0.0, -3, 1 / 0, -1 / 0, 1e20, 0 / 0].map
    fun (x : Float) ↦ (x.toUInt8.toNat, x.toUInt32.toNat)

/-- The size of an array of bytes, its first byte and its byte past its end after a byte pushed, its
first byte after it is set, its first byte before, its byte at its end, and its size and first byte
after a byte at its end is set, for empty and non-empty arrays. -/
def byteArray : List (ℕ × UInt8 × UInt8 × UInt8 × UInt8 × UInt8 × ℕ × UInt8) :=
  [ByteArray.empty, ByteArray.empty.push 4, ByteArray.mk #[0, 2, 255]].map fun (bytes : ByteArray) ↦
    (bytes.size, (bytes.push 7).get! 0, (bytes.push 7).get! bytes.size, (bytes.set! 0 9).get! 0,
      bytes.get! 0, bytes[bytes.size]!, (bytes.set! bytes.size 9).size,
      (bytes.set! bytes.size 9).get! 0)

/-- The size of an array of floats, its first float and its float past its end after a float pushed,
its first float after it is set, its first float before, its float at its end, and its size and
first float after a float at its end is set, for empty and non-empty arrays. -/
def floatArray : List (ℕ × Float × Float × Float × Float × Float × ℕ × Float) :=
  [FloatArray.empty, FloatArray.empty.push 4, FloatArray.mk #[-0.0, 2.5]].map
    fun (floats : FloatArray) ↦
      (floats.size, (floats.push 7).get! 0, (floats.push 7).get! floats.size,
        (floats.set! 0 9).get! 0, floats.get! 0, floats[floats.size]!,
        (floats.set! floats.size 9).size, (floats.set! floats.size 9).get! 0)

/-- Arrays of bytes as values: empty, after a byte pushed, and after a byte set. -/
def byteArrays : List ByteArray :=
  [ByteArray.empty, ByteArray.empty.push 4, (ByteArray.mk #[0, 2, 255]).set! 0 9]

/-- Arrays of floats as values: empty, after a float pushed, and after a float set. -/
def floatArrays : List FloatArray :=
  [FloatArray.empty, FloatArray.empty.push 4, (FloatArray.mk #[0.5, 2.5]).set! 0 9]

translation_vector naturalLessEqual naturalLessEqual
translation_vector naturalEquals naturalEquals
translation_vector naturalNotEquals naturalNotEquals
translation_vector naturalLessThan naturalLessThan
translation_vector naturalAdd naturalAdd
translation_vector naturalSub naturalSub
translation_vector naturalMul naturalMul
translation_vector naturalMin naturalMin
translation_vector naturalMax naturalMax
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
translation_vector byteArrayEmpty byteArrayOfArray byteArrayPush byteArraySet byteArrays
translation_vector floatArrayEmpty floatArrayOfArray floatArrayPush floatArraySet floatArrays

/-- Midpoints, signed zero and values outside binary32's exponent range. -/
def roundedFloats : List Float :=
  [0.0, -0.0, 1.0000000596046448, 16777217, 1e-46, 1e39, 0 / 0].map fun x ↦ Kernel.fround x

/-- Truncation and numeric predicates at infinities and the safe-integer boundary. -/
def integralFloats : List Float :=
  [-0.0, -0.25, 1.5, 9007199254740991, 9007199254740992, 1 / 0, 0 / 0].map fun x ↦
    Kernel.trunc x + cond x.isFinite (cond (Kernel.isInteger x)
      (cond (Kernel.isSafeInteger x) 10 20) 30) 40

/-- Operations on words with the sign bit set and shifts across bit 31. -/
def signedWords : List (List Int) :=
  [(0, 31), (4294967295, 0), (2147483648, 1), (65537, 65537)].map fun ((x, y) : UInt32 × UInt32) ↦
    let a := x.toInt32
    let b := y.toInt32
    [(a &&& b).toInt, (a ||| b).toInt, (a ^^^ b).toInt, (a <<< b).toInt, (~~~a).toInt,
      (a * b).toInt, Int.ofNat a.toUInt32.toNat, Int.ofNat (Kernel.clz32 x)]

/-- The subview end is exclusive. The offsets of matches are relative to that view. -/
def byteSearches : List Int :=
  let bytes := (ByteArray.mk #[11, 22, 11, 33]).extract 1 9
  [0, 1, 2, 3, 9].map fun i ↦ Kernel.indexOf bytes 11 i

/-- Strides exceeding the remaining length, an empty range, and a simultaneous product update. -/
def rangeFolds : List (Nat × Nat) :=
  [(0, 0, 1), (1, 10, 8), (2, 11, 3), (1, 5, 0)].map fun ((a, b, d) : Nat × Nat × Nat) ↦
    Kernel.forRangeFold a b d (1, 2) fun s i ↦ (s.2, s.1 + i)

/-- A false initial condition, fuel exhaustion, and termination at the condition. -/
def whileStates : List Nat :=
  [0, 2, 8].map fun fuel ↦ Kernel.whileState fuel 1 (fun x ↦ decide (x < 5)) (fun x ↦ x + 2)

/-- Fresh float buffers, including a binary32 midpoint. -/
def builtFloats : List Float :=
  [0, 1, 2].map fun i ↦
    let xs := Kernel.buildFloat64Array 2 fun j ↦ Float.ofNat j + 16777216
    let ys := Kernel.buildFloat32Array 2 fun j ↦ (xs.get! j).toFloat32
    (ys.get i).toFloat + Float.ofNat ys.size

/-- Empty and out-of-range reads of signed, unsigned and byte buffers. -/
def builtWords : List Int :=
  [0, 1, 3].map fun i ↦
    let us := Kernel.buildUint32Array 2 fun j ↦ (UInt32.ofNat j) + 4294967295
    let ss := Kernel.buildInt32Array us.size fun j ↦ (us.get j).toInt32
    let bs := Kernel.buildUint8Array ss.size fun j ↦ (us.get j).toUInt8
    (ss.get i).toInt + Int.ofNat (bs.get! i).toNat

/-- Constructors at the bounds of signed and unsigned arrays. -/
def copiedWords : List Int :=
  let ss := Kernel.Int32Array.mk #[2147483648, 2147483647]
  let us := Kernel.Uint32Array.mk #[4294967295, 1]
  [0, 1, 2].map fun i ↦ (ss.get i).toInt + Int.ofNat (us.get i).toNat

/-- Conversion through a binary32 array and back to a number. -/
def copiedFloats : List Float :=
  let xs := Kernel.Float32Array.mk #[Float.toFloat32 16777217, Float.toFloat32 (-0.0)]
  [0, 1, 2].map fun i ↦ (xs.get i).toFloat

translation_vector floatFround roundedFloats
translation_vector floatTrunc floatIsFinite floatIsInteger floatIsSafeInteger integralFloats
translation_vector int32And int32Or int32Xor int32ShiftLeft int32Mul int32Complement uint32Clz
  uint32ToInt32 int32ToUInt32 int32ToInt signedWords
translation_vector byteArrayIndexOf byteArraySubview byteSearches
/-- Project the last component after a simultaneous state change. -/
def whileResults : List Nat :=
  [0, 1, 3].map fun fuel ↦ Kernel.whileResult fuel (1, 2)
    (fun s ↦ decide (s.1 < 5)) (fun s ↦ (s.2, s.1 + s.2)) (fun s ↦ s.2)

/-- Repeated writes to one address observe one another. Writes past the end read zero. -/
def scatteredWords : List Int :=
  [0, 1, 3].map fun n ↦
    Kernel.scatterInt32 n 4 2 (0, 0)
      (fun s i ↦ (i % 2, s.2)) (fun s ↦ decide (s.1 < 3)) (fun s ↦ s.1)
      (fun s old ↦ (old ^^^ 3, (s.1 + 1, s.2 + 1)))
      (fun s table ↦ (table.get 0).toInt + (table.get 1).toInt + Int.ofNat s.2)

/-- Alternate the exit byte after each transition, retaining the byte offset of the latest one. -/
def byteTransitions : List Nat :=
  [0, 1, 5, 7].map fun n ↦
    let bytes := (ByteArray.mk #[0, 2, 1, 0, 1, 1, 0]).extract 0 n
    Kernel.foldByteExits bytes (0, 0) (fun s ↦ UInt8.ofNat (s.1 % 2))
      (fun s i ↦ (s.1 + 1, i)) (fun s ↦ s.1 + s.2)

/-- Empty buffers, empty row lists and successive in-place updates. -/
def accumulatedRows : List Float :=
  [(0, 3), (1, 0), (4, 3)].map fun (n, m) ↦
    let out := Kernel.foldFloat64Rows n m 2 (fun row ↦ (row, (#[3, 1] : Array Nat).getD row 2))
      (fun info prior i ↦ bif info.1 < 2 then prior * 2 else prior + Float.ofNat (info.2 + i))
    bif 2 < out.size then out.get! 2 else 0

translation_vector foldFloat64Rows accumulatedRows
translation_vector foldByteExits byteTransitions

translation_vector scatterInt32 scatteredWords

translation_vector whileResult whileResults
translation_vector forRangeFold rangeFolds
translation_vector whileState whileStates
translation_vector buildFloat64Array buildFloat32Array float32ArraySize float32ArrayGet
  floatToFloat32 float32ToFloat builtFloats
translation_vector buildInt32Array buildUint32Array buildUint8Array int32ArraySize int32ArrayGet
  uint32ArraySize uint32ArrayGet builtWords
translation_vector int32ArrayOfArray uint32ArrayOfArray copiedWords
translation_vector float32ArrayOfArray copiedFloats

/-- Changing exit sets, including the final transition on a non-exit, on a sliced view. -/
def byteSetObservations : List Nat :=
  [0, 1, 2, 9].map fun n ↦
    let bytes := (ByteArray.mk #[9, 4, 2, 3, 4, 1, 2, 0]).extract 1 n
    Kernel.foldByteSet bytes 2 0 (fun s ↦ bif s < 1 then #[2, 4] else #[1, 3])
      (fun s i b ↦ s + i + b.toNat) (fun s ↦ s)

/-- Only the selected transitions publish records, in position order. -/
def recordObservations : List Nat :=
  [0, 1, 3, 7].map fun n ↦
    let bytes := (ByteArray.mk #[9, 1, 0, 1, 2, 3, 7]).extract 0 n
    let out := Kernel.byteRecords bytes 0 0 (fun _ignored ↦ #[1, 2])
      (fun s _i _byte ↦ s + 1) (fun _state _i b ↦ decide (0 < b.toNat))
      (fun s i b ↦ (UInt32.ofNat s, UInt32.ofNat i, b.toUInt32))
    out.size + (out.get 1).toNat + (out.get 5).toNat

/-- A fault after one successful store preserves a binary64 value outside the signed-word range. -/
def denseObservations : List Float :=
  [0, 1].map fun i ↦
    let src := Kernel.Samples.mk ⟨#[4294967296.5, -1]⟩
    let op := Kernel.denseRows 1 2 (fun _source _row ↦ 2)
      (fun samples _row lane ↦ samples.get lane) (fun _prior x ↦ (x, x, decide (0 ≤ x)))
    (Kernel.writtenCells op src 2 0).get! i

/-- Repeated scatter slots accumulate in binary64, and scratch resets on each row. -/
def scatterObservations : List Float :=
  [0, 1, 2, 3].map fun i ↦
    let src := Kernel.Samples.mk ⟨#[0.25, 1.5]⟩
    let op := Kernel.scatterRows 2 2 3 2 (fun _source row _i ↦ Float.ofNat row)
      (fun samples _row lane ↦ samples.get lane)
      (fun acc delta ↦ (acc + delta, acc + delta, true))
    (Kernel.writtenCells op src 4 3).get! i

/-- A capacity fault leaves both trailing words intact. -/
def partialRecords : List Nat :=
  [0, 1, 2, 3, 4].map fun i ↦
    let op := Kernel.recordWriter 2 0 (fun _state ↦ #[3, 1]) (fun _state _pos b ↦ b.toUInt32)
      (fun s _i _b ↦ s + 1) (fun _s _i _b ↦ true)
      (fun state pos b ↦ (UInt32.ofNat (state + 2), UInt32.ofNat pos, b))
      (fun state ↦ UInt32.ofNat (state + 1))
    let words := Kernel.writtenWords op (ByteArray.mk #[0, 3, 1, 2]) 5
    (words.get i).toNat

translation_vector recordWriter writtenWords partialRecords
translation_vector foldByteSet byteSetObservations
translation_vector byteRecords recordObservations
translation_vector samplesOfArray sampleGet denseRows writtenCells denseObservations
translation_vector scatterRows scatterObservations

/-- Word conversion wraps beyond either end and truncates toward zero. -/
def floatWords : List Nat :=
  [0.0, -1.5, 4294967297.75, 2147483648, -2147483648, 1 / 0, 0 / 0].map fun x ↦
    (Kernel.wordOfFloat x).toNat + (bif Kernel.isInt32 x then 1 else 0)

translation_vector wordOfFloat floatIsInt32 floatWords

end Falkara.Translation.Vectors

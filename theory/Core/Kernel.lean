/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Init.Data.Float
public import Init.Data.List.Nat.Range

/-! # Pure operations for bounded numeric kernels -/

@[expose] public section

namespace Falkara.Kernel
universe u

/-- Count the leading zero bits of a 32-bit word (32 for zero). -/
def clz32 (word : UInt32) : Nat := word.toBitVec.clz.toNat

/-- Round once to binary32, then widen exactly to binary64. -/
def fround (x : Float) : Float := x.toFloat32.toFloat

/-- Round toward zero, retaining the sign of a zero. -/
def trunc (x : Float) : Float := if x < 0 then x.ceil else x.floor

/-- Whether the binary64 value is finite and integral. -/
def isInteger (x : Float) : Bool := x.isFinite && x == trunc x

/-- Whether every integer up to the magnitude of the value is exactly representable. -/
def isSafeInteger (x : Float) : Bool := isInteger x && x.abs ≤ 9007199254740991

/-- Index of the first equal byte at or after a natural offset, or -1. -/
def indexOf (input : ByteArray) (value : UInt8) (start : Nat) : Int :=
  ((input.findIdx? (· == value) start).map Int.ofNat).getD (-1)

/-- Fold indices below stop. A zero stride visits no indices. -/
def forRangeFold {σ : Type u} (start stop stride : Nat) (initial : σ)
    (step : σ → Nat → σ) : σ :=
  if stride = 0 then initial else
    (List.range' start ((stop - start + stride - 1) / stride) stride).foldl step initial

/-- Stop at the first false condition or after the supplied number of steps. -/
def whileState {σ : Type u} (fuel : Nat) (initial : σ) (test : σ → Bool) (step : σ → σ) : σ :=
  match fuel with
  | 0 => initial
  | n + 1 => if test initial then whileState n (step initial) test step else initial

/-- Observe a bounded loop's final scalar state. A projection can be returned directly. -/
def whileResult {σ α : Type u} (fuel : Nat) (initial : σ) (test : σ → Bool)
    (step : σ → σ) (finish : σ → α) : α := finish (whileState fuel initial test step)

/-- Visit input bytes in order, advancing the state only at its current exit byte. -/
def byteTransitions {σ : Type u} (exitByte : σ → UInt8) (advance : σ → Nat → σ) :
    List UInt8 → Nat → σ → σ
  | [], _, s => s
  | byte :: tail, position, s =>
    byteTransitions exitByte advance tail (position + 1)
      (if byte = exitByte s then advance s position else s)

/-- Fold a byte automaton whose non-exit bytes self-loop. The exit byte may change on each
transition. A transition observes the relative position in this view. -/
def foldByteExits {σ α : Type u} (bytes : ByteArray) (initial : σ) (exitByte : σ → UInt8)
    (advance : σ → Nat → σ) (finish : σ → α) : α :=
  finish (byteTransitions exitByte advance bytes.data.toList 0 initial)

/-- An immutable sequence represented by a JavaScript Int32Array. -/
structure Int32Array where
  /-- The elements in index order. -/
  data : Array Int32

/-- The number of elements. -/
def Int32Array.size (a : Int32Array) : Nat := a.data.size

/-- Read an element, defaulting to zero outside the buffer. -/
def Int32Array.get (a : Int32Array) (i : Nat) : Int32 := a.data[i]?.getD 0

/-- An immutable sequence represented by a JavaScript Uint32Array. -/
structure Uint32Array where
  /-- The elements in index order. -/
  data : Array UInt32

/-- The number of elements. -/
def Uint32Array.size (a : Uint32Array) : Nat := a.data.size

/-- Read an element, defaulting to zero outside the buffer. -/
def Uint32Array.get (a : Uint32Array) (i : Nat) : UInt32 := a.data[i]?.getD 0

/-- An immutable sequence represented by a JavaScript Float32Array. -/
structure Float32Array where
  /-- The elements in index order. -/
  data : Array Float32

/-- The number of elements. -/
def Float32Array.size (a : Float32Array) : Nat := a.data.size

/-- Read an element, defaulting to zero outside the buffer. -/
def Float32Array.get (a : Float32Array) (i : Nat) : Float32 := a.data[i]?.getD 0

/-- Build a fresh Uint8Array with one call to the element function per index. -/
def buildUint8Array (length : Nat) (element : Nat → UInt8) : ByteArray :=
  ⟨((List.range length).map element).toArray⟩

/-- Build a fresh Float64Array with one call to the element function per index. -/
def buildFloat64Array (length : Nat) (element : Nat → Float) : FloatArray :=
  ⟨((List.range length).map element).toArray⟩

/-- Apply each row transformation to all lanes of a private binary64 accumulator.
A cell update can see only its own previous value and lane index. -/
def foldFloat64Rows {ρ : Type u} (length rows : Nat) (initial : Float)
    (prepare : Nat → ρ) (step : ρ → Float → Nat → Float) : FloatArray :=
  (List.range rows).foldl (fun prior row ↦
    let prepared := prepare row
    buildFloat64Array length fun i ↦ step prepared (prior.get! i) i)
    (buildFloat64Array length fun _ ↦ initial)

/-- Build a fresh Int32Array with one call to the element function per index. -/
def buildInt32Array (length : Nat) (element : Nat → Int32) : Int32Array :=
  ⟨((List.range length).map element).toArray⟩

/-- Build a fresh Uint32Array with one call to the element function per index. -/
def buildUint32Array (length : Nat) (element : Nat → UInt32) : Uint32Array :=
  ⟨((List.range length).map element).toArray⟩

/-- Build a fresh Float32Array with one call to the element function per index. -/
def buildFloat32Array (length : Nat) (element : Nat → Float32) : Float32Array :=
  ⟨((List.range length).map element).toArray⟩

/-- Fold a sequence of groups into scalar state and a fresh signed-word table. Each group
starts with a pure state transition. Its bounded inner loop reads and replaces one cell at
a time. An out-of-bounds address reads zero and discards the write. Only the final table
escapes, so no intermediate version can alias the mutable destination in JavaScript. -/
def scatterInt32 {σ α : Type u} (size groups budget : Nat) (initial : σ)
    (beginGroup : σ → Nat → σ) (active : σ → Bool) (address : σ → Nat)
    (update : σ → Int32 → Int32 × σ) (finish : σ → Int32Array → α) : α :=
  let (state, table) := forRangeFold 0 groups 1 (initial, ⟨Array.replicate size 0⟩) fun (state, table) group ↦
    whileState budget (beginGroup state group, table) (fun s ↦ active s.1) fun (s, t) ↦
      let i := address s
      let (word, next) := update s (t.get i)
      (next, ⟨t.data.setIfInBounds i word⟩)
  finish state table

end Falkara.Kernel

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Init.Data.Float
public import Init.Data.SInt.Float
public import Init.Data.List.Nat.Range

/-! # Pure operations for bounded numeric kernels -/

@[expose] public section

namespace Falkara.Kernel
universe u

/-- Count leading zero bits of a 32-bit word (32 for zero). -/
def clz32 (word : UInt32) : Nat := word.toBitVec.clz.toNat
/-- Round once to binary32, then widen exactly to binary64. -/
def fround (x : Float) : Float := x.toFloat32.toFloat
/-- Round toward zero, retaining the sign of zero. -/
def trunc (x : Float) : Float := if x < 0 then x.ceil else x.floor
/-- Whether the binary64 value is finite and integral. -/
def isInteger (x : Float) : Bool := x.isFinite && x == trunc x
/-- Whether every integer up to the magnitude of the value is exactly representable. -/
def isSafeInteger (x : Float) : Bool := isInteger x && x.abs ≤ 9007199254740991
/-- Truncate a binary64 value and reduce modulo {lit}`2^32` (nonfinite maps to zero). -/
def wordOfFloat (x : Float) : UInt32 := UInt32.ofInt (x.toModel.unpack.toInt 0 0)
/-- Whether the signed word conversion preserves the binary64 value. -/
def isInt32 (x : Float) : Bool := (wordOfFloat x).toInt32.toFloat == x
/-- Index of the first equal byte at or after a natural offset, or -1. -/
def indexOf (input : ByteArray) (value : UInt8) (start : Nat) : Int :=
  ((input.findIdx? (· == value) start).map Int.ofNat).getD (-1)
/-- Fold indices below stop. A zero stride visits no indices. -/
def forRangeFold {σ : Type u} (start stop stride : Nat) (init : σ) (step : σ → Nat → σ) : σ :=
  if stride = 0 then init else
    (List.range' start ((stop - start + stride - 1) / stride) stride).foldl step init
/-- Stop at the first false condition or after the supplied number of steps. -/
def whileState {σ : Type u} (fuel : Nat) (init : σ) (test : σ → Bool) (step : σ → σ) : σ :=
  match fuel with
  | 0 => init | n + 1 => if test init then whileState n (step init) test step else init
/-- Observe a bounded loop's final scalar state. -/
def whileResult {σ α : Type u} (fuel : Nat) (init : σ) (test : σ → Bool) (step : σ → σ)
    (finish : σ → α) : α := finish (whileState fuel init test step)

/-- Immutable sequence represented by {lit}`Int32Array`. -/
structure Int32Array where /-- Elements in index order. -/ data : Array Int32
/-- Number of elements. -/
def Int32Array.size (a : Int32Array) : Nat := a.data.size
/-- Read an element, defaulting to zero outside the buffer. -/
def Int32Array.get (a : Int32Array) (i : Nat) : Int32 := a.data[i]?.getD 0
/-- Immutable sequence represented by {lit}`Uint32Array`. -/
structure Uint32Array where /-- Elements in index order. -/ data : Array UInt32
/-- Number of elements. -/
def Uint32Array.size (a : Uint32Array) : Nat := a.data.size
/-- Read an element, defaulting to zero outside the buffer. -/
def Uint32Array.get (a : Uint32Array) (i : Nat) : UInt32 := a.data[i]?.getD 0
/-- Immutable sequence represented by {lit}`Float32Array`. -/
structure Float32Array where /-- Elements in index order. -/ data : Array Float32
/-- Number of elements. -/
def Float32Array.size (a : Float32Array) : Nat := a.data.size
/-- Read an element, defaulting to zero outside the buffer. -/
def Float32Array.get (a : Float32Array) (i : Nat) : Float32 := a.data[i]?.getD 0

/-- Build a fresh {lit}`Uint8Array` with one call per index. -/
def buildUint8Array (n : Nat) (f : Nat → UInt8) : ByteArray := ⟨((List.range n).map f).toArray⟩
/-- Build a fresh {lit}`Float64Array` with one call per index. -/
def buildFloat64Array (n : Nat) (f : Nat → Float) : FloatArray := ⟨((List.range n).map f).toArray⟩
/-- Build a fresh {lit}`Int32Array` with one call per index. -/
def buildInt32Array (n : Nat) (f : Nat → Int32) : Int32Array := ⟨((List.range n).map f).toArray⟩
/-- Build a fresh {lit}`Uint32Array` with one call per index. -/
def buildUint32Array (n : Nat) (f : Nat → UInt32) : Uint32Array := ⟨((List.range n).map f).toArray⟩
/-- Build a fresh {lit}`Float32Array` with one call per index. -/
def buildFloat32Array (n : Nat) (f : Nat → Float32) : Float32Array :=
  ⟨((List.range n).map f).toArray⟩

/-- Apply each row transformation to all lanes of a private binary64 accumulator. -/
def foldFloat64Rows {ρ : Type u} (length rows : Nat) (init : Float) (prepare : Nat → ρ)
    (step : ρ → Float → Nat → Float) : FloatArray :=
  (List.range rows).foldl (fun prior row ↦
    let p := prepare row; buildFloat64Array length fun i ↦ step p (prior.get! i) i)
    (buildFloat64Array length fun _ ↦ init)
/-- Fold groups into scalar state and a fresh signed-word table. -/
def scatterInt32 {σ α : Type u} (size groups budget : Nat) (init : σ) (beginGroup : σ → Nat → σ)
    (active : σ → Bool) (address : σ → Nat) (update : σ → Int32 → Int32 × σ)
    (finish : σ → Int32Array → α) : α :=
  let (st, tbl) := forRangeFold 0 groups 1 (init, ⟨Array.replicate size 0⟩) fun (st, t) g ↦
    whileState budget (beginGroup st g, t) (fun s ↦ active s.1) fun (s, t) ↦
      let i := address s; let (w, next) := update s (t.get i); (next, ⟨t.data.setIfInBounds i w⟩)
  finish st tbl

/-- Return values from a borrowed record sink, including complete triples before a fault. -/
structure RecordResult where
  /-- Caller's storage, with its unwritten suffix preserved. -/ output : Uint32Array
  /-- Number of complete records. -/ count : Nat
  /-- Observation of the last completed state. -/ value : UInt32
  /-- Whether the pending triple did not fit. -/ full : Bool
/-- Host operation over a disjoint byte source and ordinary writable word sink. -/
structure RecordWriter where
  /-- Pure reference execution. -/ run : ByteArray → Uint32Array → RecordResult
/-- Configure a byte-set traversal writing checked triples into a caller-borrowed sink. -/
def recordWriter {σ : Type u} (_probe : Nat) (init : σ) (exits : σ → Array UInt8)
    (decode : σ → Nat → UInt8 → UInt32) (advance : σ → Nat → UInt32 → σ)
    (emit : σ → Nat → UInt32 → Bool) (record : σ → Nat → UInt32 → UInt32 × UInt32 × UInt32)
    (finish : σ → UInt32) : RecordWriter :=
  ⟨fun input sink ↦ visit input.data.toList 0 init sink.data 0⟩
where
  visit : List UInt8 → Nat → σ → Array UInt32 → Nat → RecordResult
    | [], _, s, out, cnt => ⟨⟨out⟩, cnt, finish s, false⟩
    | b :: bs, i, s, out, cnt =>
      if bs.isEmpty || (exits s).contains b then
        let ev := decode s i b
        if emit s i ev then
          let off := cnt * 3
          if out.size < off + 3 then ⟨⟨out⟩, cnt, finish s, true⟩
          else
            let (a, m, z) := record s i ev
            let nxt := ((out.setIfInBounds off a).setIfInBounds (off + 1) m).setIfInBounds
              (off + 2) z
            visit bs (i + 1) (advance s i ev) nxt (cnt + 1)
        else visit bs (i + 1) (advance s i ev) out cnt
      else visit bs (i + 1) s out cnt
/-- Observe the completed prefix of a record writer using fresh zero-filled storage. -/
def writtenWords (writer : RecordWriter) (input : ByteArray) (cap : Nat) : Uint32Array :=
  (writer.run input ⟨Array.replicate cap 0⟩).output

/-- A readonly sequence of binary64 values. -/
structure Samples where /-- Values in view order. -/ data : FloatArray
/-- Zero outside the input view. -/
def Samples.get (src : Samples) (i : Nat) : Float := src.data.data[i]?.getD 0
/-- Completion of a binary64 writer, including caller-visible prefix and scratch at a fault. -/
structure WriteResult where
  /-- Output after last completed store. -/ output : FloatArray
  /-- Work buffer after last completed store. -/ scratch : FloatArray
  /-- A fault stops further writes. -/ fault : Option String := none
/-- Host binary64 writer over disjoint ordinary-ArrayBuffer views. -/
structure Float64Writer where
  /-- Pure reference execution. -/ run : Samples → FloatArray → FloatArray → WriteResult
/-- Validate an integral row extent after truncating toward zero. -/
def checkedCount (operand : Float) (limit : Nat) : Option Nat :=
  let v := trunc operand; if 0 ≤ v ∧ v ≤ Float.ofNat limit then some v.toUInt64.toNat else none
/-- Thread prefix state, destination writes, and first fault through a single row. -/
def publish (width row count : Nat) (read : Nat → Float)
    (step : Float → Float → Float × Float × Bool) (state : WriteResult) : WriteResult := Id.run do
  let mut out := state.output.data; let mut acc := (0 : Float)
  for i in [:width] do
    let mut value := (0 : Float)
    if i < count then
      let (next, cell, ok) := step acc (read i)
      if !ok then return { state with output := ⟨out⟩, fault := some "invalid cell" }
      acc := next; value := cell
    out := out.setIfInBounds (row * width + i) value
  return { state with output := ⟨out⟩ }
/-- Build a checked dense row writer with bounded extent and zero-filled tail. -/
def denseRows (rows width : Nat) (extent : Samples → Nat → Float)
    (read : Samples → Nat → Nat → Float) (step : Float → Float → Float × Float × Bool) :
    Float64Writer := ⟨fun src output scratch ↦ Id.run do
  let mut s : WriteResult := ⟨output, scratch, none⟩
  if output.size < rows * width then return { s with fault := some "output capacity" }
  for row in [:rows] do
    let some count := checkedCount (extent src row) width |
      return { s with fault := some "invalid extent" }
    s := publish width row count (read src row) step s; if s.fault.isSome then return s
  return s⟩
/-- Build a checked scatter-add row writer reusing a resettable scratch buffer per row. -/
def scatterRows (rows width work updates : Nat) (index value : Samples → Nat → Nat → Float)
    (step : Float → Float → Float × Float × Bool) : Float64Writer :=
  ⟨fun src output scratch ↦ Id.run do
    let mut s : WriteResult := ⟨output, scratch, none⟩
    if output.size < rows * width then return { s with fault := some "output capacity" }
    if scratch.size < work || work < width then return { s with fault := some "scratch capacity" }
    for row in [:rows] do
      let mut cells := s.scratch.data; for i in [:work] do cells := cells.setIfInBounds i 0
      for i in [:updates] do
        let slot := (index src row i).floor
        if !(0 ≤ slot && slot < Float.ofNat work) then
          return { s with scratch := ⟨cells⟩, fault := some "invalid slot" }
        let addr := slot.toUInt64.toNat
        cells := cells.setIfInBounds addr (cells[addr]! + value src row i)
      s := publish width row width (fun i ↦ cells[i]!) step { s with scratch := ⟨cells⟩ }
      if s.fault.isSome then return s
    return s⟩
/-- Inspect the destination of a writer run on fresh zeroed storage, including a fault prefix. -/
def writtenCells (writer : Float64Writer) (src : Samples) (length work : Nat) : FloatArray :=
  (writer.run src ⟨Array.replicate length 0⟩ ⟨Array.replicate work 0⟩).output

end Falkara.Kernel

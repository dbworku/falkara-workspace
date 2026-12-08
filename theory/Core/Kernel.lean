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

/-- Truncate a binary64 value and reduce modulo two to the 32nd power.
Nonfinite values convert to the zero word. -/
def wordOfFloat (x : Float) : UInt32 := UInt32.ofInt (x.toModel.unpack.toInt 0 0)

/-- Whether the signed word conversion preserves the binary64 value. -/
def isInt32 (x : Float) : Bool := (wordOfFloat x).toInt32.toFloat == x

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

/-- A byte-set automaton takes a transition only on an active byte. The last byte is always
visited, allowing a distinct final transition table. Positions are relative to the input view. -/
def setTransitions {σ : Type u} (exits : σ → Array UInt8) (step : σ → Nat → UInt8 → σ) :
    List UInt8 → Nat → σ → σ
  | [], _, s => s
  | b :: tail, pos, s =>
    let next := if tail.isEmpty || (exits s).contains b then step s pos b else s
    setTransitions exits step tail (pos + 1) next

/-- Fold over the active bytes of the current state. Probe length changes only the search
strategy, never the observable state or the final transition. -/
def foldByteSet {σ α : Type u} (input : ByteArray) (_probe : Nat) (initial : σ)
    (exits : σ → Array UInt8) (advance : σ → Nat → UInt8 → σ) (finish : σ → α) : α :=
  finish (setTransitions exits advance input.data.toList 0 initial)

/-- A fixed-width record stream. At most one record is emitted per transition. The target
owns the output, including its backing store. The logical view contains exactly the emitted words. -/
def byteRecords {σ : Type u} (input : ByteArray) (_probe : Nat) (initial : σ)
    (exits : σ → Array UInt8) (advance : σ → Nat → UInt8 → σ) (emit : σ → Nat → UInt8 → Bool)
    (record : σ → Nat → UInt8 → UInt32 × UInt32 × UInt32) : Uint32Array :=
  let result := setTransitions (fun x : σ × Array UInt32 ↦ exits x.1) (fun (s, out) i b ↦
    let out := if emit s i b then
      let (kind, first, last) := record s i b
      ((out.push kind).push first).push last
    else out
    (advance s i b, out)) input.data.toList 0 (initial, #[])
  ⟨result.2⟩

/-- Return values from a borrowed record sink, including the complete triples before a fault. -/
structure RecordResult where
  /-- The caller's storage, with its unwritten suffix preserved. -/
  output : Uint32Array
  /-- Number of complete records. -/
  count : Nat
  /-- Observation of the last completed state. -/
  value : UInt32
  /-- The pending triple did not fit. -/
  full : Bool

/-- An operation on a byte source and a word sink. The caller keeps the sink disjoint
from the input and the immutable tables captured by the operation. Writable views use ordinary
ArrayBuffer storage. -/
structure RecordWriter where
  /-- The pure reference execution on the values of the disjoint input and sink. -/
  run : ByteArray → Uint32Array → RecordResult

/-- Configure a byte-set traversal that writes into an existing sink and observes the final
state. The capacity check precedes every store of the next tuple. -/
def recordWriter {σ : Type u} (_probe : Nat) (initial : σ) (exits : σ → Array UInt8)
    (decode : σ → Nat → UInt8 → UInt32) (advance : σ → Nat → UInt32 → σ)
    (emit : σ → Nat → UInt32 → Bool)
    (record : σ → Nat → UInt32 → UInt32 × UInt32 × UInt32) (finish : σ → UInt32) :
    RecordWriter := ⟨fun input sink ↦ visit input.data.toList 0 initial sink.data 0⟩
where
  visit : List UInt8 → Nat → σ → Array UInt32 → Nat → RecordResult
    | [], _, s, out, count => ⟨⟨out⟩, count, finish s, false⟩
    | b :: bs, i, s, out, count =>
      if bs.isEmpty || (exits s).contains b then
        let event := decode s i b
        if emit s i event then
          let offset := count * 3
          if out.size < offset + 3 then ⟨⟨out⟩, count, finish s, true⟩
          else
            let (a, mid, last) := record s i event
            let next := ((out.setIfInBounds offset a).setIfInBounds (offset + 1) mid)
              |>.setIfInBounds (offset + 2) last
            visit bs (i + 1) (advance s i event) next (count + 1)
        else visit bs (i + 1) (advance s i event) out count
      else visit bs (i + 1) s out count

/-- Observe the completed prefix of a record writer using a fresh zero-filled word sink. -/
def writtenWords (writer : RecordWriter) (input : ByteArray) (capacity : Nat) : Uint32Array :=
  (writer.run input ⟨Array.replicate capacity 0⟩).output

/-- A readonly sequence of binary64 values. Reading a binary32 view widens each element. -/
structure Samples where
  /-- Values in view order. -/
  data : FloatArray

/-- Zero outside the input view, matching the numeric get primitive. -/
def Samples.get (source : Samples) (i : Nat) : Float := source.data.data[i]?.getD 0

/-- Completion of a writer, including the caller-visible prefix and scratch at a fault. -/
structure WriteResult where
  /-- Output after the last completed store. -/
  output : FloatArray
  /-- Work buffer after the last completed store. -/
  scratch : FloatArray
  /-- A fault stops further writes. -/
  fault : Option String := none

/-- An explicit host operation. Constructing the operation is pure. Its foreign invocation
borrows disjoint views with ordinary writable ArrayBuffers during the call. The source models
writes and faults by threading explicit storage. -/
structure Float64Writer where
  /-- Run with the values of the three disjoint views. -/
  run : Samples → FloatArray → FloatArray → WriteResult

/-- Validate an integral row extent after truncating towards zero. -/
def checkedCount (operand : Float) (limit : Nat) : Option Nat :=
  let value := trunc operand
  if 0 ≤ value ∧ value ≤ Float.ofNat limit then some value.toUInt64.toNat else none

/-- Thread the prefix, destination and first fault through a single row. -/
def publish (width row count : Nat) (read : Nat → Float)
    (step : Float → Float → Float × Float × Bool) (state : WriteResult) :
    WriteResult := Id.run do
  let mut out := state.output.data
  let mut acc := (0 : Float)
  for i in [:width] do
    let mut value := (0 : Float)
    if i < count then
      let (next, cell, accepted) := step acc (read i)
      if !accepted then return {state with output := ⟨out⟩, fault := some "invalid cell"}
      acc := next
      value := cell
    out := out.setIfInBounds (row * width + i) value
  return {state with output := ⟨out⟩}

/-- Build a checked row writer. Each row has a bounded extent and zero-filled tail. The
callback returns the next prefix state, binary64 cell, and whether the cell may be published. -/
def denseRows (rows width : Nat) (extent : Samples → Nat → Float)
    (read : Samples → Nat → Nat → Float) (step : Float → Float → Float × Float × Bool) : Float64Writer := ⟨fun source output scratch ↦ Id.run do
  let mut s : WriteResult := ⟨output, scratch, none⟩
  if output.size < rows * width then return {s with fault := some "output capacity"}
  for row in [:rows] do
    let some count := checkedCount (extent source row) width |
      return {s with fault := some "invalid extent"}
    s := publish width row count (read source row) step s
    if s.fault.isSome then return s
  return s⟩

/-- Build a scatter-add writer. Each group clears its work area, applies checked updates in
order (including repeated indices), then scans binary64 cells directly into the destination. -/
def scatterRows (rows width work updates : Nat) (index value : Samples → Nat → Nat → Float)
    (step : Float → Float → Float × Float × Bool) : Float64Writer :=
  ⟨fun source output scratch ↦ Id.run do
    let mut s : WriteResult := ⟨output, scratch, none⟩
    if output.size < rows * width then return {s with fault := some "output capacity"}
    if scratch.size < work || work < width then return {s with fault := some "scratch capacity"}
    for row in [:rows] do
      let mut cells := s.scratch.data
      for i in [:work] do cells := cells.setIfInBounds i 0
      for i in [:updates] do
        let slot := (index source row i).floor
        if !(0 ≤ slot && slot < Float.ofNat work) then
          return {s with scratch := ⟨cells⟩, fault := some "invalid slot"}
        let addr := slot.toUInt64.toNat
        cells := cells.setIfInBounds addr (cells[addr]! + value source row i)
      s := publish width row width (fun i ↦ cells[i]!) step {s with scratch := ⟨cells⟩}
      if s.fault.isSome then return s
    return s⟩

/-- Inspect the destination of a writer run on fresh zeroed storage, including a fault prefix. -/
def writtenCells (writer : Float64Writer) (source : Samples) (length work : Nat) : FloatArray :=
  (writer.run source ⟨Array.replicate length 0⟩ ⟨Array.replicate work 0⟩).output

end Falkara.Kernel

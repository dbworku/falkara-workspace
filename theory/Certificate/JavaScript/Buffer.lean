/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.JavaScript.Loops
import all Init.Data.FloatArray.Basic

/-! # Typed array storage

Element types in this fragment are the values after typed-array conversion. The allocation
identity belongs to the backing store. A byte subarray retains this identity and changes only
its offset and extent. Out-of-bounds indexed assignments leave the store unchanged.
-/

public section

namespace Translator.JavaScript

/-- An element-indexed typed array view. Subviews here have the same element type as the parent. -/
structure BufferView where
  /-- Identity of the backing allocation. -/
  store : Nat
  /-- Index of the first accessible element in the backing allocation. -/
  offset : Nat
  /-- Number of accessible elements. -/
  length : Nat
  deriving DecidableEq

/-- Make a subview with the nonnegative offsets of the Lean byte-array fragment. -/
def BufferView.subarray (v : BufferView) (start stop : Nat) : BufferView :=
  ⟨v.store, v.offset + min start v.length, min stop v.length - min start v.length⟩

/-- Read through a view. An absent value denotes JavaScript undefined. -/
def BufferView.read {α} (v : BufferView) (heap : Array (Array α)) (i : Nat) : Option α := do
  guard (i < v.length)
  let data ← heap[v.store]?
  data[v.offset + i]?

/-- Indexed assignment changes at most one element of one backing allocation. -/
def BufferView.write {α} (v : BufferView) (heap : Array (Array α)) (i : Nat) (x : α) :
    Array (Array α) :=
  if i < v.length then
    match heap[v.store]? with
    | some data => heap.setIfInBounds v.store (data.setIfInBounds (v.offset + i) x)
    | none => heap
  else heap

/-- Allocate a zero-initialized backing store, returning its full view. -/
def allocateBuffer {α} (heap : Array (Array α)) (length : Nat) (zero : α) :
    BufferView × Array (Array α) :=
  (⟨heap.size, 0, length⟩, heap.push (Array.replicate length zero))

/-- Every pre-existing allocation retains its elements after allocating a fresh destination. -/
theorem read_allocate_old {α} (heap : Array (Array α)) (n : Nat) (zero : α)
    (v : BufferView) (old : v.store < heap.size) (i : Nat) :
    v.read (allocateBuffer heap n zero).2 i = v.read heap i := by
  simp [BufferView.read, allocateBuffer, Array.getElem?_eq_getElem old, Array.getElem?_push,
    Nat.ne_of_lt old]

/-- Reading an in-bounds element of a byte subarray addresses the corresponding element of its
parent without allocating a backing store. -/
theorem read_subarray {α} (heap : Array (Array α)) (v : BufferView) (start stop i : Nat)
    (inside : i < (v.subarray start stop).length) :
    (v.subarray start stop).read heap i = v.read heap (start + i) := by
  simp only [BufferView.subarray] at inside
  have h₁ : start < v.length := by omega
  have h₂ : start + i < v.length := by omega
  have offset := Nat.min_eq_left (Nat.le_of_lt h₁)
  rw [offset] at inside
  simp [BufferView.read, BufferView.subarray, h₂, offset, inside, Nat.add_assoc]

/-- Distinct backing stores cannot observe one another's writes, including through subviews. -/
theorem read_write_other {α} (heap : Array (Array α)) (reader writer : BufferView)
    (separate : writer.store ≠ reader.store) (i j : Nat) (x : α) :
    reader.read (writer.write heap i x) j = reader.read heap j := by
  unfold BufferView.write
  split
  · split
    · simp [BufferView.read, Array.getElem?_setIfInBounds_ne separate]
    · rfl
  · rfl

/-- Two overlapping views observe the same converted element immediately, even when their
offsets differ. The backing store must contain the addressed cell. -/
theorem read_write_alias {α} (heap : Array (Array α)) (reader writer : BufferView)
    (same : reader.store = writer.store) (i j : Nat) (inWriter : i < writer.length)
    (inReader : j < reader.length) (address : reader.offset + j = writer.offset + i)
    (data : Array α) (present : heap[writer.store]? = some data)
    (within : writer.offset + i < data.size) (x : α) :
    reader.read (writer.write heap i x) j = some x := by
  have stored : writer.store < heap.size := by
    by_cases inside : writer.store < heap.size
    · exact inside
    · simp [Array.getElem?_eq_none (by omega : heap.size ≤ writer.store)] at present
  simp [BufferView.read, BufferView.write, same, address, inWriter, inReader, present,
    Array.getElem?_setIfInBounds_self_of_lt stored, Array.getElem?_setIfInBounds_self_of_lt within]
  rfl

/-- An indexed assignment outside the view is ignored. -/
theorem write_outside {α} (heap : Array (Array α)) (v : BufferView) (i : Nat)
    (outside : v.length ≤ i) (x : α) : v.write heap i x = heap := by
  simp [BufferView.write, Nat.not_lt.mpr outside]

/-- Tabulating a fresh buffer can use a sequence of in-place stores, in increasing index order. -/
theorem fill_prefix {α} (data : Array α) (f : Nat → α) (n : Nat) (within : n ≤ data.size) :
    let out := (List.range n).foldl (fun a i ↦ a.setIfInBounds i (f i)) data
    out.size = data.size ∧ ∀ i < n, out[i]? = some (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨len, read⟩ := ih (by omega)
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Array.size_setIfInBounds, len, true_and]
    intro i hi
    by_cases same : n = i
    · subst i
      apply Array.getElem?_setIfInBounds_self_of_lt
      omega
    · rw [Array.getElem?_setIfInBounds_ne same]
      exact read i (by omega)

/-- The value of one lane in a tabulated binary64 buffer. -/
theorem read_buildFloat64Array (n i : Nat) (f : Nat → Float) (hi : i < n) :
    (Falkara.Kernel.buildFloat64Array n f).get! i = f i := by
  simp [Falkara.Kernel.buildFloat64Array, FloatArray.get!, getElem!_pos, hi]

/-- Each lane sees exactly its ordered sequence of row updates. No lane reads another
lane's old value, so rows can reuse one private destination. -/
theorem foldFloat64Rows_lane {ρ} (length rows lane : Nat) (initial : Float)
    (prepare : Nat → ρ) (step : ρ → Float → Nat → Float) (inside : lane < length) :
    (Falkara.Kernel.foldFloat64Rows length rows initial prepare step).get! lane =
      (List.range rows).foldl (fun prior row ↦ step (prepare row) prior lane) initial := by
  induction rows with
  | zero =>
    simpa [Falkara.Kernel.foldFloat64Rows] using
      read_buildFloat64Array length lane (fun _ ↦ initial) inside
  | succ rows ih =>
    simp only [Falkara.Kernel.foldFloat64Rows, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, read_buildFloat64Array _ _ _ inside] at *
    rw [ih]

/-- Two half-open byte views are disjoint. Offsets and lengths are measured in bytes even
when the source and destination use different element sizes. -/
def BufferView.Disjoint (a b : BufferView) : Prop :=
  a.store ≠ b.store ∨ a.length = 0 ∨ b.length = 0 ∨
    a.offset + a.length ≤ b.offset ∨ b.offset + b.length ≤ a.offset

/-- Negating the writer's runtime overlap test establishes disjointness. -/
theorem disjoint_iff_no_overlap (a b : BufferView) :
    a.Disjoint b ↔ ¬(a.store = b.store ∧ 0 < a.length ∧ 0 < b.length ∧
      a.offset < b.offset + b.length ∧ b.offset < a.offset + a.length) := by
  unfold BufferView.Disjoint
  omega

/-- Writing any byte of a disjoint view leaves all reads through the other view unchanged,
including adjacent views of the very same backing store. -/
theorem read_write_disjoint {α} (heap : Array (Array α)) (reader writer : BufferView)
    (apart : writer.Disjoint reader) (i j : Nat) (x : α) :
    reader.read (writer.write heap i x) j = reader.read heap j := by
  by_cases same : writer.store = reader.store
  · by_cases hi : i < writer.length
    · by_cases hj : j < reader.length
      · have addr : writer.offset + i ≠ reader.offset + j := by
          unfold BufferView.Disjoint at apart
          omega
        cases h : heap[writer.store]? with
        | none => simp [BufferView.write, hi, h]
        | some data =>
          have inside : writer.store < heap.size := by
            by_cases lt : writer.store < heap.size
            · exact lt
            · simp [Array.getElem?_eq_none (by omega : heap.size ≤ writer.store)] at h
          simp [BufferView.write, BufferView.read, hi, hj, ← same, h,
            Array.getElem?_setIfInBounds_self_of_lt inside, Array.getElem?_setIfInBounds_ne addr]
      · simp [BufferView.read, hj, guard]
        rfl
    · simp [BufferView.write, hi]
  · exact read_write_other heap reader writer same i j x

/-- All three words of a record fit when the sink has room for the next record.
Capacity is checked in words and cannot silently truncate the final tuple. -/
theorem triple_indices (written capacity : Nat) (space : 3 * (written + 1) ≤ capacity) :
    3 * written < capacity ∧ 3 * written + 1 < capacity ∧ 3 * written + 2 < capacity := by omega

/-- A checked store of several bytes leaves every read through a disjoint view unchanged.
This covers element stores of different widths with offsets measured in bytes. -/
theorem read_disjoint_byte_writes (heap : Array (Array UInt8)) (reader writer : BufferView)
    (apart : writer.Disjoint reader) (writes : List (Nat × UInt8)) (j : Nat) :
    reader.read (writes.foldl (fun h w ↦ writer.write h w.1 w.2) heap) j = reader.read heap j := by
  induction writes generalizing heap with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, ih, read_write_disjoint _ _ _ apart]

/-- A full record sink faults before its first pending word, preserving the completed prefix,
the record count and its final observation. -/
theorem record_capacity_fault {σ : Type _} (exits : σ → Array UInt8)
    (decode : σ → Nat → UInt8 → UInt32) (advance : σ → Nat → UInt32 → σ)
    (emit : σ → Nat → UInt32 → Bool) (record : σ → Nat → UInt32 → UInt32 × UInt32 × UInt32)
    (finish : σ → UInt32) (b : UInt8) (bs : List UInt8) (i : Nat) (s : σ) (out : Array UInt32)
    (count : Nat) (active : (bs.isEmpty || (exits s).contains b) = true)
    (publishes : emit s i (decode s i b) = true) (full : out.size < count * 3 + 3) :
    Falkara.Kernel.recordWriter.visit exits decode advance emit record finish (b :: bs) i s out
      count = ⟨⟨out⟩, count, finish s, true⟩ := by
  simp only [Falkara.Kernel.recordWriter.visit, active, publishes, full, ite_true]

/-- Dense and scatter preflight faults preserve every caller-owned cell. -/
theorem dense_short (rows width : Nat) (extent read step) (src out scratch)
    (short : FloatArray.size out < rows * width) :
    ((Falkara.Kernel.denseRows rows width extent read step).run src out scratch) =
      ⟨out, scratch, some "output capacity"⟩ := by
  simp [Falkara.Kernel.denseRows, short]

/-- An undersized scatter work area is rejected before the first reset. -/
theorem scatter_short (rows width work updates : Nat) (index value step) (src out scratch)
    (fits : rows * width ≤ FloatArray.size out) (short : FloatArray.size scratch < work) :
    ((Falkara.Kernel.scatterRows rows width work updates index value step).run src out scratch) =
      ⟨out, scratch, some "scratch capacity"⟩ := by
  simp [Falkara.Kernel.scatterRows, Nat.not_lt.mpr fits, short]

/-- Every cell address within a checked {lit}`rows * width` destination slice lies strictly inside
the backing view, so no write can fall outside the destination buffer. -/
theorem safeOutputCapacity_cell {rows width outLen row lane : Nat}
    (cap : rows * width ≤ outLen) (hrow : row < rows) (hlane : lane < width) :
    row * width + lane < outLen := by
  have h1 : (row + 1) * width ≤ rows * width := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hrow)
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- A checked scatter work area ({lit}`width ≤ work ≤ scratchLen`) bounds both scatter slots and
subsequent dense scan lanes. -/
theorem safeScratchCapacity_bounds {width work scratchLen : Nat}
    (ok : width ≤ work ∧ work ≤ scratchLen) :
    (∀ slot, slot < work → slot < scratchLen) ∧
      (∀ lane, lane < width → lane < work ∧ lane < scratchLen) :=
  ⟨fun _ h ↦ Nat.lt_of_lt_of_le h ok.2, fun _ h ↦ ⟨Nat.lt_of_lt_of_le h ok.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h ok.1) ok.2⟩⟩

/-- Disjointness of {lit}`source` and {lit}`out` preserves every source sample read across an
arbitrary sequence of destination stores. -/
theorem denseRows_disjoint_reads (heap : Array (Array Float)) (source out : BufferView)
    (apart : out.Disjoint source) (writes : List (Nat × Float)) (j : Nat) :
    source.read (writes.foldl (fun h w ↦ out.write h w.1 w.2) heap) j = source.read heap j := by
  induction writes generalizing heap with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, ih, read_write_disjoint _ _ _ apart]

/-- Pairwise disjointness of {lit}`source`, {lit}`out`, and {lit}`scratch` isolates both source
reads and output cells from every scratch reset and scatter-add update. -/
theorem scatterRows_scratch_isolated (heap : Array (Array Float)) (source out scratch : BufferView)
    (apartSrc : scratch.Disjoint source) (apartOut : scratch.Disjoint out)
    (writes : List (Nat × Float)) (i j : Nat) :
    let after := writes.foldl (fun h w ↦ scratch.write h w.1 w.2) heap
    source.read after i = source.read heap i ∧ out.read after j = out.read heap j := by
  induction writes generalizing heap with
  | nil => exact ⟨rfl, rfl⟩
  | cons w ws ih =>
    have ⟨hs, ho⟩ := ih (scratch.write heap w.1 w.2)
    rw [List.foldl_cons]
    exact ⟨by rw [hs, read_write_disjoint _ _ _ apartSrc],
      by rw [ho, read_write_disjoint _ _ _ apartOut]⟩

end Translator.JavaScript

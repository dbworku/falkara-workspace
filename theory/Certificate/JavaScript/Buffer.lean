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

end Translator.JavaScript

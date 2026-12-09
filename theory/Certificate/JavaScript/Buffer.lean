/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Kernel
import all Init.Data.FloatArray.Basic
import Lean.Elab.Tactic.Omega

/-! # Typed-array buffer views, disjointness, row lanes, and capacity preflights -/

@[expose] public section

namespace Translator.JavaScript

/-- An element-indexed typed array view. -/
structure BufferView where
  /-- Store id. -/ store : Nat
  /-- Offset. -/ offset : Nat
  /-- Length. -/ length : Nat
  deriving DecidableEq

/-- Subview with nonnegative offsets. -/
def BufferView.subarray (v : BufferView) (start stop : Nat) : BufferView :=
  ⟨v.store, v.offset + min start v.length, min stop v.length - min start v.length⟩

/-- Read through a view ({lit}`none` denotes JavaScript {lit}`undefined`). -/
def BufferView.read {α} (v : BufferView) (heap : Array (Array α)) (i : Nat) : Option α := do
  guard (i < v.length); (← heap[v.store]?)[v.offset + i]?

/-- Indexed assignment updates at most one element of one backing store. -/
def BufferView.write {α} (v : BufferView) (heap : Array (Array α)) (i : Nat) (x : α) :
    Array (Array α) :=
  if i < v.length then match heap[v.store]? with
    | some d => heap.setIfInBounds v.store (d.setIfInBounds (v.offset + i) x) | none => heap
  else heap

/-- Two half-open views are disjoint (distinct stores, empty views, or adjacent slices). -/
def BufferView.Disjoint (a b : BufferView) : Prop :=
  a.store ≠ b.store ∨ a.length = 0 ∨ b.length = 0 ∨
    a.offset + a.length ≤ b.offset ∨ b.offset + b.length ≤ a.offset

/-- Negating the runtime overlap test establishes disjointness. -/
theorem disjoint_iff_no_overlap (a b : BufferView) :
    a.Disjoint b ↔ ¬(a.store = b.store ∧ 0 < a.length ∧ 0 < b.length ∧
      a.offset < b.offset + b.length ∧ b.offset < a.offset + a.length) := by
  unfold BufferView.Disjoint; omega

/-- Writing through a disjoint view leaves every read through {lit}`reader` unchanged. -/
theorem read_write_disjoint {α} (heap : Array (Array α)) (reader writer : BufferView)
    (apart : writer.Disjoint reader) (i j : Nat) (x : α) :
    reader.read (writer.write heap i x) j = reader.read heap j := by
  by_cases same : writer.store = reader.store
  · by_cases hi : i < writer.length
    · by_cases hj : j < reader.length
      · have addr : writer.offset + i ≠ reader.offset + j := by
          unfold BufferView.Disjoint at apart; omega
        cases h : heap[writer.store]? with
        | none => simp [BufferView.write, hi, h]
        | some d => simp [BufferView.write, BufferView.read, hi, hj, ← same, h,
            Array.getElem?_setIfInBounds_self_of_lt (Array.getElem?_eq_some_iff.mp h).1,
            Array.getElem?_setIfInBounds_ne addr]
      · simp [BufferView.read, hj, guard]; rfl
    · simp [BufferView.write, hi]
  · unfold BufferView.write; split
    · split <;> simp [BufferView.read, Array.getElem?_setIfInBounds_ne same]
    · rfl

/-- Subarray addressing, aliasing visibility, disjoint write sequences, and fresh tabulation. -/
theorem buffer_laws {α} (heap : Array (Array α)) (v r w : BufferView) (start stop i j n : Nat)
    (x zero : α) (data : Array α) (f : Nat → α) (ws : List (Nat × α)) :
    (v.store < heap.size → v.read (heap.push (Array.replicate n zero)) i = v.read heap i) ∧
    (i < (v.subarray start stop).length →
      (v.subarray start stop).read heap i = v.read heap (start + i)) ∧
    (r.store = w.store → i < w.length → j < r.length → r.offset + j = w.offset + i →
      heap[w.store]? = some data → w.offset + i < data.size →
      r.read (w.write heap i x) j = some x) ∧
    (w.Disjoint r → r.read (ws.foldl (fun h p ↦ w.write h p.1 p.2) heap) j = r.read heap j) ∧
    (n ≤ data.size → let out := (List.range n).foldl (fun a k ↦ a.setIfInBounds k (f k)) data
      out.size = data.size ∧ ∀ k < n, out[k]? = some (f k)) := by
  refine ⟨fun old ↦ by
      simp [BufferView.read, Array.getElem?_eq_getElem old, Array.getElem?_push, Nat.ne_of_lt old],
    fun ins ↦ by
      simp only [BufferView.subarray] at ins
      have off := Nat.min_eq_left (Nat.le_of_lt (by omega : start < v.length)); rw [off] at ins
      simp [BufferView.read, BufferView.subarray, (by omega : start + i < v.length), off, ins,
        Nat.add_assoc],
    fun same inW inR addr pres wi ↦ by
      simp [BufferView.read, BufferView.write, same, addr, inW, inR, pres,
        Array.getElem?_setIfInBounds_self_of_lt (Array.getElem?_eq_some_iff.mp pres).1,
        Array.getElem?_setIfInBounds_self_of_lt wi]; rfl,
    fun ap ↦ by
      induction ws generalizing heap with
      | nil => rfl | cons _ _ ih => rw [List.foldl_cons, ih, read_write_disjoint _ _ _ ap],
    fun wn ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨len, rd⟩ := ih (by omega)
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Array.size_setIfInBounds, len, true_and]
        intro k hk; by_cases eq : n = k
        · subst k; exact Array.getElem?_setIfInBounds_self_of_lt (by omega)
        · rw [Array.getElem?_setIfInBounds_ne eq]; exact rd k (by omega)⟩

/-- Each lane of {lit}`foldFloat64Rows` sees only its own ordered sequence of row updates. -/
theorem foldFloat64Rows_lane {ρ} (length rows lane : Nat) (init : Float)
    (prep : Nat → ρ) (step : ρ → Float → Nat → Float) (ins : lane < length) :
    (Falkara.Kernel.foldFloat64Rows length rows init prep step).get! lane =
      (List.range rows).foldl (fun p r ↦ step (prep r) p lane) init := by
  have rd : ∀ f, (Falkara.Kernel.buildFloat64Array length f).get! lane = f lane :=
    fun f ↦ by simp [Falkara.Kernel.buildFloat64Array, FloatArray.get!, getElem!_pos, ins]
  induction rows with
  | zero => simpa [Falkara.Kernel.foldFloat64Rows] using rd (fun _ ↦ init)
  | succ _ ih =>
    simp only [Falkara.Kernel.foldFloat64Rows, List.range_succ, List.foldl_append,
      List.foldl_cons, List.foldl_nil, rd] at *; rw [ih]

/-- Capacity bounds and preflight fault preservation for {lit}`recordWriter`, {lit}`denseRows`,
and {lit}`scatterRows`. -/
theorem writer_bounds_and_preflight {σ : Type _}
    {rows width work upd outLen scrLen row lane w c : Nat}
    (exits : σ → Array UInt8) (dec adv emit rec fin) (b bs i s out cnt)
    (ext rd idx val step src fout fscr) :
    (3 * (w + 1) ≤ c → 3 * w < c ∧ 3 * w + 1 < c ∧ 3 * w + 2 < c) ∧
    (rows * width ≤ outLen → row < rows → lane < width → row * width + lane < outLen) ∧
    (width ≤ work ∧ work ≤ scrLen →
      (∀ sl, sl < work → sl < scrLen) ∧ (∀ l, l < width → l < work ∧ l < scrLen)) ∧
    ((bs.isEmpty || (exits s).contains b) = true → emit s i (dec s i b) = true →
      out.size < cnt * 3 + 3 →
      Falkara.Kernel.recordWriter.visit exits dec adv emit rec fin (b :: bs) i s out cnt =
        ⟨⟨out⟩, cnt, fin s, true⟩) ∧
    (FloatArray.size fout < rows * width →
      (Falkara.Kernel.denseRows rows width ext rd step).run src fout fscr =
        ⟨fout, fscr, some "output capacity"⟩) ∧
    (rows * width ≤ FloatArray.size fout → FloatArray.size fscr < work →
      (Falkara.Kernel.scatterRows rows width work upd idx val step).run src fout fscr =
        ⟨fout, fscr, some "scratch capacity"⟩) :=
  ⟨fun _ ↦ by omega, fun _ hr _ ↦ by
      have h := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hr); rw [Nat.succ_mul] at h; omega,
    fun ok ↦ ⟨fun _ h ↦ Nat.lt_of_lt_of_le h ok.2,
      fun _ h ↦ ⟨Nat.lt_of_lt_of_le h ok.1, Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h ok.1) ok.2⟩⟩,
    fun ha he hf ↦ by simp only [Falkara.Kernel.recordWriter.visit, ha, he, hf, ite_true],
    fun h ↦ by simp [Falkara.Kernel.denseRows, h],
    fun f h ↦ by simp [Falkara.Kernel.scatterRows, Nat.not_lt.mpr f, h]⟩

end Translator.JavaScript

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Binding.Effect.Rules
public import Core.Kernel
public import TypeScript.Syntax
import all Binding.Effect.Rules
import all Binding.Effect.Rules.Number
import all Init.Data.FloatArray.Basic
import all TypeScript.Template
import Init.Data.BitVec.Bitblast
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Nat.Notation

/-! # Kernel lowering certificates: loops, byte search, views, imperative execution, numerics -/

@[expose] public section

namespace Translator.JavaScript
open TypeScript
universe u v

/-- An increasing JS for-loop over exact natural indices. -/
inductive RangeExecution {S : Type u} (stop stride : Nat) (body : Nat → S → S → Prop) :
    Nat → S → S → Prop where
  /-- Loop exits when index reaches {lit}`stop`. -/
  | done {i s} : stop ≤ i → RangeExecution stop stride body i s s
  /-- Body executes at {lit}`i` before exact safe-integer increment. -/
  | next {i s t r} : i < stop → i + stride < 2 ^ 53 → body i s t →
      RangeExecution stop stride body (i + stride) t r → RangeExecution stop stride body i s r

/-- A guarded JS range loop implements {lit}`forRangeFold`. -/
theorem rangeExecution_fold {S : Type u} {σ : Type v} (stop stride start : Nat)
    (safe : stop + stride ≤ 2 ^ 53) (body : Nat → S → S → Prop) (rep : S → σ → Prop)
    (step : σ → Nat → σ) (exec : ∀ i s x, i < stop → rep s x → ∃ t, body i s t ∧ rep t (step x i))
    {s x} (init : rep s x) :
    ∃ t, RangeExecution (if stride = 0 then 0 else stop) stride body start s t ∧
      rep t (Falkara.Kernel.forRangeFold start stop stride x step) := by
  by_cases h : stride = 0
  · exact ⟨s, .done (by simp [h]), by simpa [Falkara.Kernel.forRangeFold, h] using init⟩
  simp only [h, ite_false, Falkara.Kernel.forRangeFold]
  have go : ∀ (n i : Nat) {s x}, stop ≤ i + n * stride → (∀ j < n, i + j * stride < stop) →
      rep s x → ∃ t, RangeExecution stop stride body i s t ∧
        rep t ((List.range' i n stride).foldl step x) := fun n ↦ by
    induction n with
    | zero => intro i s x e _ hr; exact ⟨s, .done (by simpa using e), by simpa using hr⟩
    | succ n ih =>
      intro i s x e vis hr; have test : i < stop := by simpa using vis 0 (Nat.zero_lt_succ n)
      obtain ⟨nx, rn, hr'⟩ := exec i s x test hr
      obtain ⟨t, lt, rs⟩ := ih (i + stride)
        (by simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using e)
        (fun j hj ↦ by
          have hv := vis (j + 1) (Nat.succ_lt_succ hj)
          simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hv) hr'
      exact ⟨t, .next test (by omega) rn lt, by simpa [List.range'_succ] using rs⟩
  let d := stop - start + stride - 1; have pos : 0 < stride := Nat.pos_of_ne_zero h
  apply go (d / stride) start _ _ init
  · have u := Nat.lt_mul_div_succ d pos; dsimp [d] at *
    rw [Nat.mul_succ, Nat.mul_comm stride] at u; omega
  · intro j hj; have u := (Nat.lt_div_iff_mul_lt pos).mp hj; dsimp [d] at u; omega

/-- A fuel-guarded while loop with fuel and scalar state in separate locals. -/
inductive WhileExecution {S : Type u} (test : S → Bool) (body : S → S → Prop) :
    Nat → S → S → Prop where
  /-- Fuel exhausted. -/ | exhausted {s} : WhileExecution test body 0 s s
  /-- Condition false. -/ | stop {s n} : test s = false → WhileExecution test body (n + 1) s s
  /-- Condition true; step and decrement fuel. -/
  | next {s t r n} : test s = true → body s t →
      WhileExecution test body n t r → WhileExecution test body (n + 1) s r

/-- A fuel-guarded while loop implements {lit}`whileState`. -/
theorem whileExecution_fold {S : Type u} {σ : Type v} (rep : S → σ → Prop) (test : S → Bool)
    (body : S → S → Prop) (cond : σ → Bool) (step : σ → σ)
    (tests : ∀ s x, rep s x → test s = cond x)
    (updates : ∀ s x, rep s x → test s = true → ∃ t, body s t ∧ rep t (step x))
    (fuel : Nat) {s x} (init : rep s x) :
    ∃ t, WhileExecution test body fuel s t ∧
      rep t (Falkara.Kernel.whileState fuel x cond step) := by
  induction fuel generalizing s x with
  | zero => exact ⟨s, .exhausted, init⟩
  | succ n ih => cases h : test s with
    | false => exact ⟨s, .stop h, by simpa [Falkara.Kernel.whileState, ← tests s x init, h]⟩
    | true =>
      obtain ⟨_, rn, hr'⟩ := updates s x init h; obtain ⟨res, lt, out⟩ := ih hr'
      exact ⟨res, .next h rn lt,
        by simpa [Falkara.Kernel.whileState, ← tests s x init, h] using out⟩

/-- First occurrence of a byte in a bounded suffix, or its exclusive end. -/
def firstStop (input : Nat → UInt8) (b : UInt8) (pos : Nat) : Nat → Nat
  | 0 => pos | n + 1 => if input pos = b then pos else firstStop input b (pos + 1) n
/-- Least-index specification of a byte search over {lit}`[pos, stop)`. -/
def FirstStop (input : Nat → UInt8) (b : UInt8) (pos stop hit : Nat) : Prop :=
  pos ≤ hit ∧ hit ≤ stop ∧ (hit < stop → input hit = b) ∧ ∀ i, pos ≤ i → i < hit → input i ≠ b
/-- {name}`firstStop` realizes {name}`FirstStop`. -/
theorem firstStop_spec (input : Nat → UInt8) (b : UInt8) (pos n : Nat) :
    FirstStop input b pos (pos + n) (firstStop input b pos n) := by
  induction n generalizing pos with
  | zero => simp [firstStop, FirstStop]; omega
  | succ n ih =>
    by_cases h : input pos = b
    · simp [firstStop, FirstStop, h]; omega
    · have ⟨lo, hi, hit, prior⟩ := ih (pos + 1); simp only [firstStop, h, ite_false]
      refine ⟨by omega, by omega, fun hx ↦ hit (by omega), fun i lo' up' ↦ ?_⟩
      by_cases eq : i = pos
      · simpa [eq] using h
      · exact prior i (by omega) up'

/-- Offset-by-one cache: 0 is absent; live {lit}`memo b > pos` encodes {lit}`memo b - 1`. -/
def ValidMemo (input : Nat → UInt8) (pos stop : Nat) (memo : UInt8 → Nat) : Prop :=
  ∀ b, memo b ≤ pos ∨ FirstStop input b pos stop (memo b - 1)
/-- Look up an offset-by-one memo entry, refreshing iff {lit}`memo b ≤ pos`. -/
def lookupMemo (input : Nat → UInt8) (b : UInt8) (pos stop : Nat) (memo : UInt8 → Nat) : Nat :=
  if memo b ≤ pos then firstStop input b pos (stop - pos) + 1 else memo b
/-- Zero table, cursor advance, lookup decoding, and 32-bit cap preserve {name}`ValidMemo`. -/
theorem memo_invariants {input : Nat → UInt8} {pos next stop : Nat}
    {memo : UInt8 → Nat} (b : UInt8) :
    ValidMemo input pos stop (fun _ ↦ 0) ∧
    (ValidMemo input pos stop memo → pos ≤ next → ValidMemo input next stop memo) ∧
    (ValidMemo input pos stop memo → pos ≤ stop →
      pos < lookupMemo input b pos stop memo ∧
      FirstStop input b pos stop (lookupMemo input b pos stop memo - 1) ∧
      ValidMemo input pos stop (fun k ↦ if k = b then
        (if lookupMemo input b pos stop memo ≤ 4294967295
          then lookupMemo input b pos stop memo else 0) else memo k)) := by
  refine ⟨fun _ ↦ Or.inl (Nat.zero_le _), fun h adv k ↦ ?_, fun hv hb ↦ ?_⟩
  · rcases h k with st | ⟨_, hi, hit, prior⟩
    · exact Or.inl (Nat.le_trans st adv)
    · by_cases exp : memo k ≤ next
      · exact Or.inl exp
      · exact Or.inr ⟨by omega, hi, hit, fun i lo lt ↦ prior i (by omega) lt⟩
  · have hlk : pos < lookupMemo input b pos stop memo ∧
        FirstStop input b pos stop (lookupMemo input b pos stop memo - 1) := by
      unfold lookupMemo; split <;> rename_i h
      · have sp := firstStop_spec input b pos (stop - pos)
        rw [Nat.add_sub_of_le hb] at sp; exact ⟨by have := sp.1; omega, by simpa using sp⟩
      · exact (hv b).elim (False.elim ∘ h) fun ex ↦ ⟨by omega, ex⟩
    refine ⟨hlk.1, hlk.2, fun k ↦ ?_⟩
    by_cases eq : k = b
    · subst eq; by_cases fits : lookupMemo input k pos stop memo ≤ 4294967295
      · simpa [fits] using Or.inr hlk.2
      · simp [fits]
    · simpa [eq] using hv k

/-- Minimum over all active keys and the final-byte boundary. -/
def minimumStop (hit : UInt8 → Nat) (last : Nat) (keys : List UInt8) : Nat :=
  keys.foldr (fun b rest ↦ min (hit b) rest) last
/-- {name}`minimumStop` skips only quiet bytes and lands on {lit}`last` or an active key. -/
theorem minimumStop_spec {input : Nat → UInt8} {pos stop last : Nat} (keys : List UInt8)
    (hit : UInt8 → Nat) (valid : ∀ b ∈ keys, FirstStop input b pos stop (hit b))
    (lastBound : last < stop) :
    (∀ i, pos ≤ i → i < minimumStop hit last keys → input i ∉ keys) ∧
      (minimumStop hit last keys = last ∨ input (minimumStop hit last keys) ∈ keys) := by
  induction keys with
  | nil => exact ⟨fun _ _ _ ↦ by simp, Or.inl rfl⟩
  | cons b bs ih =>
    have ⟨qR, tR⟩ := ih (fun k hk ↦ valid k (List.mem_cons_of_mem _ hk))
    have bS := valid b (by simp)
    have leL : minimumStop hit last bs ≤ last := by
      clear ih valid qR tR bS; induction bs with
      | nil => exact Nat.le_refl _ | cons _ _ ih => exact Nat.le_trans (Nat.min_le_right _ _) ih
    refine ⟨fun i lo up ↦ by
        change i < min (hit b) (minimumStop hit last bs) at up
        simp [bS.2.2.2 i lo (by omega), qR i lo (by omega)], ?_⟩
    change min (hit b) (minimumStop hit last bs) = last ∨
      input (min (hit b) (minimumStop hit last bs)) ∈ b :: bs
    by_cases e : hit b ≤ minimumStop hit last bs
    · rw [Nat.min_eq_left e]; exact Or.inr (List.mem_cons.mpr (Or.inl (bS.2.2.1 (by omega))))
    · rw [Nat.min_eq_right (by omega)]
      exact tR.elim Or.inl (fun m ↦ Or.inr (List.mem_cons_of_mem _ m))

/-- Direct single-exit skip and {lit}`O(1)` lazy stamp-table probe soundness. -/
theorem singleExit_and_stamp_sound {input : Nat → UInt8} {pos end_ last : Nat} (k0 : UInt8)
    (posLt : pos ≤ last) (lastLt : last < end_) (marks : UInt8 → Nat) (stamp : Nat)
    (keys : List UInt8) (fresh : ∀ b, marks b ≠ stamp) :
    let target := min (firstStop input k0 pos (end_ - pos)) last
    let m' := keys.foldl (fun m k b ↦ if b = k then stamp else m b) marks
    (∀ i, pos ≤ i → i < target → input i ≠ k0) ∧ (target = last ∨ input target = k0) ∧
      (∀ b, m' b = stamp ↔ b ∈ keys) ∧ (∀ b, m' b ≠ stamp → b ∉ keys) := by
  have sp := firstStop_spec input k0 pos (end_ - pos)
  rw [Nat.add_sub_of_le (by omega : pos ≤ end_)] at sp
  have ht : min (firstStop input k0 pos (end_ - pos)) last = last ∨
      input (min (firstStop input k0 pos (end_ - pos)) last) = k0 := by
    by_cases h : firstStop input k0 pos (end_ - pos) < last
    · rw [Nat.min_eq_left (Nat.le_of_lt h)]; exact Or.inr (sp.2.2.1 (by omega))
    · rw [Nat.min_eq_right (by omega)]; exact Or.inl rfl
  have hm : ∀ b, (keys.foldl (fun m k x ↦ if x = k then stamp else m x) marks) b = stamp ↔
      b ∈ keys := fun b ↦ by
    have h : ∀ (ks : List UInt8) (m : UInt8 → Nat),
        (ks.foldl (fun acc k x ↦ if x = k then stamp else acc x) m) b = stamp ↔
          b ∈ ks ∨ m b = stamp := fun ks ↦ by
      induction ks with
      | nil => intro m; simp
      | cons k r ih => intro m; rw [List.foldl_cons, ih]; by_cases eq : b = k <;> simp [eq]
    simpa [fresh b] using h keys marks
  exact ⟨fun i lo hi ↦ sp.2.2.2 i lo (by omega), ht, hm, fun b miss mem ↦ miss ((hm b).mpr mem)⟩

/-- Full inductive prefix, bounds, and suffix invariant for {lit}`recordWriter.visit`. -/
theorem recordWriter_prefix {σ : Type _} (exits : σ → Array UInt8)
    (dec : σ → Nat → UInt8 → UInt32) (adv : σ → Nat → UInt32 → σ)
    (emit : σ → Nat → UInt32 → Bool) (rec : σ → Nat → UInt32 → UInt32 × UInt32 × UInt32)
    (fin : σ → UInt32) :
    ∀ (bs : List UInt8) (i : Nat) (s : σ) (out : Array UInt32) (cnt : Nat), cnt * 3 ≤ out.size →
      let r := Falkara.Kernel.recordWriter.visit exits dec adv emit rec fin bs i s out cnt
      r.output.size = out.size ∧ cnt ≤ r.count ∧ r.count * 3 ≤ r.output.size ∧
      (∀ j, j < cnt * 3 → r.output.data[j]? = out[j]?) ∧
      (∀ j, r.count * 3 ≤ j → r.output.data[j]? = out[j]?)
  | [], _, _, out, cnt, hb => by
    simp [Falkara.Kernel.recordWriter.visit, Falkara.Kernel.Uint32Array.size, hb]
  | b :: bs, i, s, out, cnt, hb => by
    dsimp only [Falkara.Kernel.recordWriter.visit]; split
    · split
      · split
        · simp [Falkara.Kernel.Uint32Array.size, hb]
        · rename_i _ _ hfit; have hroom : cnt * 3 + 3 ≤ out.size := Nat.not_lt.mp hfit
          generalize hnx : ((out.setIfInBounds (cnt * 3) (rec s i (dec s i b)).1).setIfInBounds
            (cnt * 3 + 1) (rec s i (dec s i b)).2.1).setIfInBounds
            (cnt * 3 + 2) (rec s i (dec s i b)).2.2 = nx
          have hs0 : nx.size = out.size := by rw [← hnx]; simp
          rcases recordWriter_prefix exits dec adv emit rec fin bs (i + 1) (adv s i (dec s i b))
            nx (cnt + 1) (by rw [hs0]; omega) with ⟨hs, hc, hcb, hpre, hsuf⟩
          have hout : ∀ j, (j < cnt * 3 ∨ (cnt + 1) * 3 ≤ j) → nx[j]? = out[j]? := fun j hj ↦ by
            rw [← hnx]; simp only [Array.getElem?_setIfInBounds_ne (by omega : cnt * 3 + 2 ≠ j),
              Array.getElem?_setIfInBounds_ne (by omega : cnt * 3 + 1 ≠ j),
              Array.getElem?_setIfInBounds_ne (by omega : cnt * 3 ≠ j)]
          exact ⟨by rw [hs, hs0], by omega, hcb,
            fun j hj ↦ by rw [hpre j (by omega), hout j (Or.inl hj)],
            fun j hj ↦ by rw [hsuf j hj, hout j (Or.inr (by omega))]⟩
      · exact recordWriter_prefix exits dec adv emit rec fin bs (i + 1) (adv s i (dec s i b))
          out cnt hb
    · exact recordWriter_prefix exits dec adv emit rec fin bs (i + 1) s out cnt hb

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

/-- Imperative machine state: lexical environment and typed-array heap. -/
structure Machine (α : Type) where
  /-- Lexical frames. -/ frames : List (String → Option α)
  /-- Typed-array heap. -/ heap : Array (Array α)
/-- Completion of an imperative statement. -/
inductive Completion (α : Type) where
  /-- Normal. -/ | normal | /-- Throw. -/ thrown (v : α)
/-- Expression semantics for the imperative fragment. -/
structure Operations (α : Type) where
  /-- Evaluate expression. -/ eval : Machine α → Expression → Option (α × Machine α)
  /-- Truthiness. -/ truth : α → Bool
  /-- Store through view. -/
  store : Machine α → Expression → Expression → Expression → Option (Machine α)

/-- Operational semantics for emitted loops, guards, and indexed buffer stores. -/
inductive Executes {α} (o : Operations α) :
    Statement → Machine α → Machine α → Completion α → Prop where
  /-- Indexed buffer write. -/
  | assignIndex {a i e s t} : o.store s a i e = some t → Executes o (.assignIndex a i e) s t .normal
  /-- Throw. -/
  | thrown {e s t v} : o.eval s e = some (v, t) → Executes o (.throwError e) s t (.thrown v)
  /-- Conditional branch. -/
  | branch {e y n s t u v c} : o.eval s e = some (v, t) →
    Executes o (.scope (if o.truth v then y else n)) t u c → Executes o (.ifElse e y n) s u c
  /-- Scoped single step. -/
  | scopeOne {st s t c} : Executes o st s t c → Executes o (.scope [st]) s t c
  /-- Scoped sequence. -/
  | scopeSeq {a b s t u c} : Executes o a s t .normal → Executes o (.scope b) t u c →
    Executes o (.scope (a :: b)) s u c
  /-- While exit. -/
  | whileDone {e body s t v} : o.eval s e = some (v, t) → o.truth v = false →
    Executes o (.whileLoop e body) s t .normal
  /-- While step. -/
  | whileNext {e body s t u r v c} : o.eval s e = some (v, t) → o.truth v = true →
    Executes o (.scope body) t u .normal → Executes o (.whileLoop e body) u r c →
    Executes o (.whileLoop e body) s r c
  /-- Desugared {lit}`forRange`. -/
  | range {i a b d body s t c} :
    Executes o (.scope [.mutable i a, .whileLoop (.binary .lessThan (.identifier i) b)
      [.scope body, .assign i (.binary .add (.identifier i) d)]]) s t c →
    Executes o (.forRange i a b d body) s t c

/-- Realize {name}`WhileExecution`, {name}`RangeExecution`, overlap guard, and atomic triples. -/
theorem execute_and_guard {α S : Type} (o : Operations α) :
    (∀ (cond : Expression) (ss : List Statement) (test : S → Bool) (step : S → S → Prop)
      (lay : Nat → S → Machine α),
      (∀ n s, ∃ v, o.eval (lay n s) cond = some (v, lay n s) ∧
        o.truth v = (decide (0 < n) && test s)) →
      (∀ n s t, step s t → Executes o (.scope ss) (lay (n + 1) s) (lay n t) .normal) →
      ∀ {n s t}, WhileExecution test step n s t →
        ∃ k, Executes o (.whileLoop cond ss) (lay n s) (lay k t) .normal) ∧
    (∀ (idx : String) (start stop stride : Expression) (body : List Statement)
      (stopV strideV startV : Nat) (step : Nat → S → S → Prop) (st : Nat → S → Machine α)
      (s0 : Machine α) (s t : S),
      let wB := [.scope body, .assign idx (.binary .add (.identifier idx) stride)]
      Executes o (.mutable idx start none) s0 (st startV s) .normal →
      (∀ i x, ∃ v, o.eval (st i x) (.binary .lessThan (.identifier idx) stop) =
        some (v, st i x) ∧ o.truth v = decide (i < stopV)) →
      (∀ i x y, i < stopV → i + strideV < 2 ^ 53 → step i x y →
        Executes o (.scope wB) (st i x) (st (i + strideV) y) .normal) →
      RangeExecution stopV strideV step startV s t →
      ∃ e, Executes o (.forRange idx start stop stride body) s0 (st e t) .normal) ∧
    (∀ (s s1 s2 s3 : Machine α) (ovE fault outE k0 k1 k2 v0 v1 v2 : Expression)
      (a b w r : BufferView) (flag reason : α) (j : Nat),
      (¬a.Disjoint b → o.eval s ovE = some (flag, s) →
        o.truth flag = decide (a.store = b.store ∧ 0 < a.length ∧ 0 < b.length ∧
          a.offset < b.offset + b.length ∧ b.offset < a.offset + a.length) →
        o.eval s fault = some (reason, s) →
        Executes o (.ifElse ovE [.throwError fault] []) s s (.thrown reason)) ∧
      (w.Disjoint r → o.store s outE k0 v0 = some s1 → o.store s1 outE k1 v1 = some s2 →
        o.store s2 outE k2 v2 = some s3 →
        (∃ i x, s1.heap = w.write s.heap i x) → (∃ i x, s2.heap = w.write s1.heap i x) →
        (∃ i x, s3.heap = w.write s2.heap i x) →
        Executes o (.scope
          [.assignIndex outE k0 v0, .assignIndex outE k1 v1, .assignIndex outE k2 v2])
          s s3 .normal ∧ r.read s3.heap j = r.read s.heap j)) := by
  refine ⟨fun cond ss test step lay gE bE _ _ _ run ↦ ?_,
    fun idx start stop stride body stopV strideV startV step st s0 s t ini tE iE run ↦ ?_,
    fun s s1 s2 s3 ovE fault outE k0 k1 k2 v0 v1 v2 a b w r flag reason j ↦ ⟨?_, ?_⟩⟩
  · induction run with
    | exhausted => obtain ⟨v, r, h⟩ := gE 0 _; exact ⟨0, .whileDone r (by simpa using h)⟩
    | stop h0 => obtain ⟨v, r, h⟩ := gE (_ + 1) _; exact ⟨_, .whileDone r (by simpa [h0] using h)⟩
    | next go adv _ ih =>
      obtain ⟨k, rs⟩ := ih; obtain ⟨v, r, h⟩ := gE (_ + 1) _
      exact ⟨k, .whileNext r (by simpa [go] using h) (bE _ _ _ adv) rs⟩
  · have hw : ∃ e, Executes o (.whileLoop (.binary .lessThan (.identifier idx) stop)
        [.scope body, .assign idx (.binary .add (.identifier idx) stride)])
        (st startV s) (st e t) .normal := by
      clear ini; induction run with
      | @done i x hd =>
        obtain ⟨v, r, ht⟩ := tE i x; exact ⟨i, .whileDone r (by simpa [Nat.not_lt.mpr hd] using ht)⟩
      | @next i x u _ hl hs hst _ ih =>
        obtain ⟨e, hr⟩ := ih; obtain ⟨v, r, ht⟩ := tE i x
        exact ⟨e, .whileNext r (by simpa [hl] using ht) (iE i x u hl hs hst) hr⟩
    obtain ⟨e, hw⟩ := hw; exact ⟨e, .range (.scopeSeq ini (.scopeOne hw))⟩
  · intro na ev hm fe
    have ht : o.truth flag = true := by
      rw [hm, decide_eq_true_iff]
      exact Classical.not_not.mp (mt (disjoint_iff_no_overlap a b).mpr na)
    exact .branch ev (by rw [ht]; exact .scopeOne (.thrown fe))
  · intro ap h0 h1 h2 ⟨_, _, e0⟩ ⟨_, _, e1⟩ ⟨_, _, e2⟩
    refine ⟨.scopeSeq (.assignIndex h0) (.scopeSeq (.assignIndex h1)
      (.scopeOne (.assignIndex h2))), ?_⟩
    rw [e2, read_write_disjoint _ _ _ ap, e1, read_write_disjoint _ _ _ ap,
      e0, read_write_disjoint _ _ _ ap]

/-- Instantiate the Effect template at the given parameter names. -/
def emitted (p : Core.Primitive) (names : List String) : Option Expression := do
  let .implemented template _ := Effect.rule p | none
  (template.instantiate (names.map .identifier)).toOption
/-- Evaluate 32-bit word expressions (shifts mask distance to five bits). -/
def evalWord (x y : BitVec 32) : Expression → Option (BitVec 32)
  | .binary .bitwiseAnd (.identifier "x") (.identifier "y") => some (x &&& y)
  | .binary .bitwiseOr (.identifier "x") (.identifier "y") => some (x ||| y)
  | .binary .bitwiseExclusiveOr (.identifier "x") (.identifier "y") => some (x ^^^ y)
  | .unary .complement (.identifier "x") => some (~~~x)
  | .binary .shiftLeft (.identifier "x") (.identifier "y") => some (x <<< (y &&& 31))
  | .call (.member (.symbol (.global "Math")) "imul") [.identifier "x", .identifier "y"] =>
    some (x * y)
  | .binary .bitwiseOr (.identifier "x") (.literal (.number 0))
  | .binary .unsignedShiftRight (.identifier "x") (.literal (.number 0)) => some x
  | _ => none
/-- Evaluate scalar float intrinsics, number predicates, {lit}`clz32`, and {lit}`wordOfFloat`. -/
def evalScalar (x : Float) (u : UInt32) : Expression → Option (Float ⊕ Bool ⊕ Nat)
  | .call (.member (.symbol (.global "Math")) m) [.identifier "x"] => match m with
    | "fround" => some (.inl x.toFloat32.toFloat)
    | "trunc" => some (.inl (if x < 0 then x.ceil else x.floor))
    | "abs" => some (.inl x.abs) | "floor" => some (.inl x.floor)
    | "clz32" => some (.inr (.inr u.toBitVec.clz.toNat)) | _ => none
  | .identifier "x" => some (.inl x)
  | .call (.member (.symbol (.global "Number")) m) [.identifier "x"] =>
    let intg := x.isFinite && x == (if x < 0 then x.ceil else x.floor)
    match m with
    | "isInteger" => some (.inr (.inl intg)) | "isFinite" => some (.inr (.inl x.isFinite))
    | "isSafeInteger" => some (.inr (.inl (intg && x.abs ≤ 9007199254740991))) | _ => none
  | .binary .strictEquals (.binary .bitwiseOr (.identifier "x") (.literal (.number 0)))
      (.identifier "x") =>
    some (.inr (.inl ((UInt32.ofInt (x.toModel.unpack.toInt 0 0)).toInt32.toFloat == x)))
  | .binary .unsignedShiftRight (.identifier "x") (.literal (.number 0)) =>
    some (.inr (.inr (UInt32.ofInt (x.toModel.unpack.toInt 0 0)).toNat))
  | _ => none

/-- All 20 emitted scalar numeric intrinsics agree with their Lean specifications. -/
theorem numeric_intrinsics (x y : Int32) (f : Float) (f32 : Float32) (u : UInt32) :
    let runW := fun p ↦ (emitted p ["x", "y"]).bind (evalWord x.toBitVec y.toBitVec)
    let runS := fun p ↦ (emitted p ["x"]).bind (evalScalar f u)
    runW .int32And = some (x &&& y).toBitVec ∧ runW .int32Or = some (x ||| y).toBitVec ∧
    runW .int32Xor = some (x ^^^ y).toBitVec ∧ runW .int32Mul = some (x * y).toBitVec ∧
    runW .int32Complement = some (~~~x).toBitVec ∧ runW .int32ShiftLeft = some (x <<< y).toBitVec ∧
    (emitted .uint32ToInt32 ["x"]).bind (evalWord u.toBitVec 0) = some u.toInt32.toBitVec ∧
    (emitted .int32ToUInt32 ["x"]).bind (evalWord u.toInt32.toBitVec 0) = some u.toBitVec ∧
    runS .floatFround = some (.inl (Falkara.Kernel.fround f)) ∧
    runS .floatToFloat32 = some (.inl f.toFloat32.toFloat) ∧
    runS .floatTrunc = some (.inl (Falkara.Kernel.trunc f)) ∧
    runS .floatAbsolute = some (.inl f.abs) ∧ runS .floatFloor = some (.inl f.floor) ∧
    (emitted .float32ToFloat ["x"]).bind (evalScalar f32.toFloat u) = some (.inl f32.toFloat) ∧
    runS .floatIsFinite = some (.inr (.inl f.isFinite)) ∧
    runS .floatIsInteger = some (.inr (.inl (Falkara.Kernel.isInteger f))) ∧
    runS .floatIsSafeInteger = some (.inr (.inl (Falkara.Kernel.isSafeInteger f))) ∧
    runS .floatIsInt32 = some (.inr (.inl (Falkara.Kernel.isInt32 f))) ∧
    runS .uint32Clz = some (.inr (.inr (Falkara.Kernel.clz32 u))) ∧
    runS .wordOfFloat = some (.inr (.inr (Falkara.Kernel.wordOfFloat f).toNat)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩
  change some (x.toBitVec <<< (y.toBitVec &&& 31)) = some (x.toBitVec <<< y.toBitVec.smod 32)
  have hdist : y.toBitVec &&& 31 = y.toBitVec.smod 32 := by
    apply BitVec.toInt_inj.mp
    have cl : (y.toBitVec &&& 31).msb = false := by
      rw [BitVec.msb_and]; change (y.toBitVec.msb && false) = false; simp
    rw [BitVec.toInt_eq_toNat_of_msb cl, BitVec.toNat_and, BitVec.toInt_smod]
    change ((y.toBitVec.toNat &&& (2 ^ 5 - 1) : Nat) : Int) = y.toBitVec.toInt.fmod 32
    rw [Nat.and_two_pow_sub_one_eq_mod, Int.fmod_eq_emod_of_nonneg _ (by decide),
      BitVec.toInt_eq_msb_cond]
    split <;> omega
  rw [hdist]

end Translator.JavaScript

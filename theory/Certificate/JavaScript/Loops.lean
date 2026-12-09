/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Kernel
import Lean.Elab.Tactic.Omega

/-! # Bounded loops, byte-set search, and record-writer prefix invariants -/

@[expose] public section

namespace Translator.JavaScript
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

end Translator.JavaScript

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Kernel
import Mathlib.Data.Nat.Notation

/-! # Bounded imperative loops

These relations describe the loop back-edge of a first-order JS kernel. The loop-body premise
relates one execution of its statements to the Lean step. Range indices and the final increment
must be exactly representable JS numbers.
-/

public section

namespace Translator.JavaScript

universe u v

/-- An increasing JS for-loop over exact natural indices. -/
inductive RangeExecution {S : Type u} (stop stride : Nat) (body : Nat → S → S → Prop) :
    Nat → S → S → Prop where
  /-- The test fails before executing the body. -/
  | done {i s} : stop ≤ i → RangeExecution stop stride body i s s
  /-- The body runs at the old index, before the increment. -/
  | next {i s t result} : i < stop → i + stride < 2 ^ 53 → body i s t →
      RangeExecution stop stride body (i + stride) t result →
      RangeExecution stop stride body i s result

private theorem range_list {S : Type u} {σ : Type v} {stop stride : Nat}
    {body : Nat → S → S → Prop} {rep : S → σ → Prop} {step : σ → Nat → σ}
    (exec : ∀ i s x, i < stop → rep s x → ∃ t, body i s t ∧ rep t (step x i))
    (safe : stop + stride ≤ 2 ^ 53) (n i : Nat)
    (ends : stop ≤ i + n * stride)
    (visits : ∀ j < n, i + j * stride < stop) {s x} (initial : rep s x) :
    ∃ t, RangeExecution stop stride body i s t ∧
      rep t ((List.range' i n stride).foldl step x) := by
  induction n generalizing i s x with
  | zero => exact ⟨s, .done (by simpa using ends), by simpa using initial⟩
  | succ n ih =>
    have test : i < stop := by simpa using visits 0 (Nat.zero_lt_succ n)
    obtain ⟨next, run, represents⟩ := exec i s x test initial
    obtain ⟨t, later, result⟩ := ih (i + stride)
      (by simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ends)
      (by
        intro j hj
        have h := visits (j + 1) (Nat.succ_lt_succ hj)
        simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h) represents
    exact ⟨t, .next test (by omega) run later, by simpa [List.range'_succ] using result⟩

/-- A guarded JS range loop implements the pure strided fold for every initial accumulator
represented by its scalar locals. Zero stride selects an empty range at lowering time. -/
theorem rangeExecution_fold {S : Type u} {σ : Type v} (stop stride start : Nat)
    (safe : stop + stride ≤ 2 ^ 53) (body : Nat → S → S → Prop) (rep : S → σ → Prop)
    (step : σ → Nat → σ)
    (exec : ∀ i s x, i < stop → rep s x → ∃ t, body i s t ∧ rep t (step x i))
    {s x} (initial : rep s x) :
    ∃ t, RangeExecution (if stride = 0 then 0 else stop) stride body start s t ∧
      rep t (Falkara.Kernel.forRangeFold start stop stride x step) := by
  by_cases h : stride = 0
  · exact ⟨s, .done (by simp [h]), by simpa [Falkara.Kernel.forRangeFold, h] using initial⟩
  simp only [h, ite_false, Falkara.Kernel.forRangeFold]
  let distance := stop - start + stride - 1
  have pos : 0 < stride := Nat.pos_of_ne_zero h
  apply range_list exec safe (distance / stride) start _ _ initial
  · have upper := Nat.lt_mul_div_succ distance pos
    dsimp [distance] at *
    rw [Nat.mul_succ, Nat.mul_comm stride _] at upper
    omega
  · intro j hj
    have upper := (Nat.lt_div_iff_mul_lt pos).mp hj
    dsimp [distance] at upper
    omega

/-- A while loop with the fuel and the scalar locals in separate registers. -/
inductive WhileExecution {S : Type u} (test : S → Bool) (body : S → S → Prop) :
    Nat → S → S → Prop where
  /-- Exhausted fuel short circuits the condition. -/
  | exhausted {s} : WhileExecution test body 0 s s
  /-- The condition is false. -/
  | stop {s n} : test s = false → WhileExecution test body (n + 1) s s
  /-- The condition is true and the next iteration uses one less unit of fuel. -/
  | next {s t result n} : test s = true → body s t →
      WhileExecution test body n t result → WhileExecution test body (n + 1) s result

/-- If the test and one execution of the body preserve the accumulator representation, the
whole loop implements the pure bounded while combinator. -/
theorem whileExecution_fold {S : Type u} {σ : Type v} (rep : S → σ → Prop) (test : S → Bool)
    (body : S → S → Prop) (condition : σ → Bool) (step : σ → σ)
    (tests : ∀ s x, rep s x → test s = condition x)
    (updates : ∀ s x, rep s x → test s = true → ∃ t, body s t ∧ rep t (step x))
    (fuel : Nat) {s x} (initial : rep s x) :
    ∃ t, WhileExecution test body fuel s t ∧
      rep t (Falkara.Kernel.whileState fuel x condition step) := by
  induction fuel generalizing s x with
  | zero => exact ⟨s, .exhausted, initial⟩
  | succ n ih =>
    cases h : test s with
    | false => exact ⟨s, .stop h, by simpa [Falkara.Kernel.whileState, ← tests s x initial, h]⟩
    | true =>
      obtain ⟨next, run, represents⟩ := updates s x initial h
      obtain ⟨result, later, out⟩ := ih represents
      exact ⟨result, .next h run later, by
        simpa [Falkara.Kernel.whileState, ← tests s x initial, h] using out⟩

/-- A native byte search skipping a prefix. A miss consumes the whole remaining view.
A hit consumes the first matching byte, updates the automaton at its offset, and continues. -/
inductive ByteSearch {σ : Type u} (exitByte : σ → UInt8) (advance : σ → Nat → σ) :
    List UInt8 → Nat → σ → σ → Prop where
  /-- No remaining byte matches the state's exit byte. -/
  | miss {xs i s} : exitByte s ∉ xs → ByteSearch exitByte advance xs i s s
  /-- Transfer at the first occurrence and resume at the following byte. -/
  | hit {skip tail i s result} : exitByte s ∉ skip →
    ByteSearch exitByte advance tail (i + skip.length + 1) (advance s (i + skip.length)) result →
    ByteSearch exitByte advance (skip ++ exitByte s :: tail) i s result

private theorem skip_bytes {σ : Type u} (exitByte : σ → UInt8) (advance : σ → Nat → σ)
    (s : σ) (skip rest : List UInt8) (i : Nat) (quiet : exitByte s ∉ skip) :
    Falkara.Kernel.byteTransitions exitByte advance (skip ++ rest) i s =
      Falkara.Kernel.byteTransitions exitByte advance rest (i + skip.length) s := by
  induction skip generalizing i with
  | nil => simp
  | cons b bs ih =>
    have diff : b ≠ exitByte s := fun h ↦ quiet (by simp [h])
    have next : exitByte s ∉ bs := fun h ↦ quiet (List.mem_cons_of_mem _ h)
    simpa [Falkara.Kernel.byteTransitions, diff, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using ih (i + 1) next

/-- Skipping changes neither the sequence of state transitions nor their absolute offsets. -/
theorem byteSearch_fold {σ : Type u} {exitByte : σ → UInt8} {advance : σ → Nat → σ}
    {xs i s t} (search : ByteSearch exitByte advance xs i s t) :
    Falkara.Kernel.byteTransitions exitByte advance xs i s = t := by
  induction search with
  | miss quiet =>
    simpa [Falkara.Kernel.byteTransitions] using skip_bytes exitByte advance _ _ [] _ quiet
  | hit quiet _ ih =>
    rw [skip_bytes _ _ _ _ _ _ quiet]
    simpa [Falkara.Kernel.byteTransitions] using ih

/-- The result observed by a search over a typed view is the result of the pure fold. -/
theorem byteSearch_observe {σ α : Type u} {exitByte : σ → UInt8} {advance : σ → Nat → σ}
    (finish : σ → α) {bytes : ByteArray} {s t}
    (search : ByteSearch exitByte advance bytes.data.toList 0 s t) :
    finish t = Falkara.Kernel.foldByteExits bytes s exitByte advance finish :=
  congrArg finish (byteSearch_fold search).symm

/-- The first occurrence of a byte in a bounded suffix, or its exclusive end. -/
def firstStop (input : Nat → UInt8) (b : UInt8) (pos : Nat) : Nat → Nat
  | 0 => pos
  | n + 1 => if input pos = b then pos else firstStop input b (pos + 1) n

/-- The offset stored for a refreshed cache key. This predicate also describes a native
indexOf result after replacing a miss by the exclusive end of the input. -/
def FirstStop (input : Nat → UInt8) (b : UInt8) (pos stop hit : Nat) : Prop :=
  pos ≤ hit ∧ hit ≤ stop ∧ (hit < stop → input hit = b) ∧
    ∀ i, pos ≤ i → i < hit → input i ≠ b

/-- A bounded search realizes the least-index specification, including an empty suffix. -/
theorem firstStop_spec (input : Nat → UInt8) (b : UInt8) (pos n : Nat) :
    FirstStop input b pos (pos + n) (firstStop input b pos n) := by
  induction n generalizing pos with
  | zero => simp [firstStop, FirstStop]; omega
  | succ n ih =>
    by_cases h : input pos = b
    · simp [firstStop, FirstStop, h]; omega
    · have ⟨lo, hi, hit, prior⟩ := ih (pos + 1)
      simp only [firstStop, h, ite_false]
      refine ⟨by omega, by omega, fun hx ↦ hit (by omega), ?_⟩
      intro i lower upper
      by_cases eq : i = pos
      · simpa [eq] using h
      · exact prior i (by omega) upper

/-- A lazy memo may keep an expired offset, but no live offset can skip an occurrence. Zero
initializes the table; the very first lookup refreshes unconditionally. -/
def ValidStops (input : Nat → UInt8) (pos stop : Nat) (cache : UInt8 → Nat) : Prop :=
  ∀ b, cache b = 0 ∨ cache b < pos ∨ FirstStop input b pos stop (cache b)

/-- Advancing the cursor invalidates only entries which the cursor has passed. -/
theorem validStops_advance {input : Nat → UInt8} {pos next stop : Nat} {cache : UInt8 → Nat}
    (h : ValidStops input pos stop cache) (advance : pos ≤ next) :
    ValidStops input next stop cache := by
  intro b
  rcases h b with zero | stale | ⟨_, hi, hit, prior⟩
  · exact Or.inl zero
  · exact Or.inr (Or.inl (by omega))
  · right
    by_cases expired : cache b < next
    · exact Or.inl expired
    · exact Or.inr ⟨by omega, hi, hit, fun i lo lt ↦ prior i (by omega) lt⟩

/-- Look up one active key, refreshing its entry precisely at initialization or on expiry. -/
def lookupStop (input : Nat → UInt8) (b : UInt8) (pos stop : Nat) (cache : UInt8 → Nat) : Nat :=
  if pos = 0 ∨ cache b < pos then firstStop input b pos (stop - pos) else cache b

/-- A refreshed result remains the first occurrence even if its old entry was produced for a
different state of the automaton. -/
theorem lookupStop_spec {input : Nat → UInt8} (b : UInt8) {pos stop : Nat} {cache : UInt8 → Nat}
    (valid : ValidStops input pos stop cache) (bound : pos ≤ stop) :
    FirstStop input b pos stop (lookupStop input b pos stop cache) := by
  unfold lookupStop
  split <;> rename_i h
  · simpa [Nat.add_sub_of_le bound] using firstStop_spec input b pos (stop - pos)
  · rcases valid b with zero | stale | exact
    · exfalso
      apply h
      omega
    · exact False.elim (h (Or.inr stale))
    · assumption

/-- Writing one lookup back to its key preserves validity of the entire table. -/
theorem validStops_refresh {input : Nat → UInt8} {pos stop : Nat} {cache : UInt8 → Nat}
    (b : UInt8) (valid : ValidStops input pos stop cache) (bound : pos ≤ stop) :
    ValidStops input pos stop
      (fun key ↦ if key = b then lookupStop input b pos stop cache else cache key) := by
  intro key
  by_cases eq : key = b
  · subst key
    exact Or.inr (Or.inr (by simpa using lookupStop_spec b valid bound))
  · simpa [eq] using valid key

/-- The uninitialized zero table remains stale or correct when a short probe advances.
An untouched zero at cursor zero is never used as an exact answer. -/
theorem zeroStops (input : Nat → UInt8) (pos stop : Nat) :
    ValidStops input pos stop (fun _ ↦ 0) := by
  intro b
  exact Or.inl rfl

/-- The minimum over all active keys and the final-byte boundary. -/
def minimumStop (hit : UInt8 → Nat) (last : Nat) (keys : List UInt8) : Nat :=
  keys.foldr (fun b rest ↦ min (hit b) rest) last

/-- Every ordinary byte before the selected transition is a self-loop byte. -/
theorem minimumStop_quiet {input : Nat → UInt8} {pos stop last i : Nat} (keys : List UInt8)
    (hit : UInt8 → Nat) (valid : ∀ b ∈ keys, FirstStop input b pos stop (hit b))
    (lo : pos ≤ i) (upper : i < minimumStop hit last keys) : input i ∉ keys := by
  induction keys with
  | nil => simp
  | cons b bs ih =>
    change i < min (hit b) (minimumStop hit last bs) at upper
    have h := (valid b (by simp)).2.2.2 i lo (by omega)
    have rest := ih (fun k hk ↦ valid k (List.mem_cons_of_mem _ hk)) (by omega)
    simp [h,rest]

/-- A scalar traversal may skip an arbitrary prefix of ordinary self-loops, preserving the
last-byte transition even when the final byte is absent from the exit set. -/
theorem setTransitions_skip {σ : Type u} (exits : σ → Array UInt8)
    (advance : σ → Nat → UInt8 → σ) (s : σ) (skip : List UInt8) (hit : UInt8)
    (tail : List UInt8) (pos : Nat) (quiet : ∀ b ∈ skip, (exits s).contains b = false) :
    Falkara.Kernel.setTransitions exits advance (skip ++ hit :: tail) pos s =
      Falkara.Kernel.setTransitions exits advance (hit :: tail) (pos + skip.length) s := by
  induction skip generalizing pos with
  | nil => simp
  | cons b bs ih =>
    have nonempty : (bs ++ hit :: tail).isEmpty = false := by simp
    rw [List.cons_append, Falkara.Kernel.setTransitions]
    simp only [nonempty, quiet b (by simp), Bool.or_self, Bool.false_eq_true, ite_false]
    rw [ih (pos + 1) (fun k hk ↦ quiet k (List.mem_cons_of_mem _ hk))]
    congr 1
    simp [Nat.add_comm, Nat.add_left_comm]

/-- The selected offset is either the final byte or an actual active-key occurrence. -/
theorem minimumStop_transition {input : Nat → UInt8} {pos stop last : Nat} (keys : List UInt8)
    (hit : UInt8 → Nat) (valid : ∀ b ∈ keys, FirstStop input b pos stop (hit b))
    (lastBound : last < stop) :
    minimumStop hit last keys = last ∨ input (minimumStop hit last keys) ∈ keys := by
  induction keys with
  | nil => exact Or.inl rfl
  | cons b bs ih =>
    change min (hit b) (minimumStop hit last bs) = last ∨
      input (min (hit b) (minimumStop hit last bs)) ∈ b :: bs
    have bound : minimumStop hit last bs ≤ last := by
      clear ih valid
      induction bs with
      | nil => exact Nat.le_refl _
      | cons c cs ih => exact Nat.le_trans (Nat.min_le_right _ _) ih
    by_cases early : hit b ≤ minimumStop hit last bs
    · rw [Nat.min_eq_left early]
      exact Or.inr (List.mem_cons.mpr (Or.inl ((valid b (by simp)).2.2.1 (by omega))))
    · rw [Nat.min_eq_right (by omega)]
      rcases ih (fun k hk ↦ valid k (List.mem_cons_of_mem _ hk)) with eq | member
      · exact Or.inl eq
      · exact Or.inr (List.mem_cons_of_mem _ member)

/-- A cached traversal visits a final byte or an active byte after a quiet prefix. -/
inductive SetSearch {σ : Type u} (exits : σ → Array UInt8) (advance : σ → Nat → UInt8 → σ) :
    List UInt8 → Nat → σ → σ → Prop where
  /-- An empty range has no transition. -/
  | empty {i s} : SetSearch exits advance [] i s s
  /-- Skip only ordinary self-loops before processing an active or final byte. -/
  | step {skip byte tail i s t} : (∀ b ∈ skip, (exits s).contains b = false) →
    (tail.isEmpty || (exits s).contains byte) = true →
    SetSearch exits advance tail (i + skip.length + 1) (advance s (i + skip.length) byte) t →
    SetSearch exits advance (skip ++ byte :: tail) i s t

/-- The traversals agree at every absolute cursor, including inside a larger byte view. -/
theorem setSearch_fold {σ : Type u} {exits : σ → Array UInt8} {advance : σ → Nat → UInt8 → σ}
    {xs i s t} (search : SetSearch exits advance xs i s t) :
    Falkara.Kernel.setTransitions exits advance xs i s = t := by
  induction search with
  | empty => rfl
  | step quiet active _ ih =>
    rw [setTransitions_skip _ _ _ _ _ _ _ quiet, Falkara.Kernel.setTransitions, active]
    exact ih

/-- Repeated cache skips and scalar probes yield the source traversal's final observation. -/
theorem setSearch_observe {σ α : Type u} {exits : σ → Array UInt8} {advance : σ → Nat → UInt8 → σ}
    (finish : σ → α) {input : ByteArray} {probe : Nat} {s t : σ}
    (search : SetSearch exits advance input.data.toList 0 s t) :
    Falkara.Kernel.foldByteSet input probe s exits advance finish = finish t :=
  congrArg finish (setSearch_fold search)

/-- One aligned triple per input position fits in three times the byte length. -/
theorem byteRecords_bound {σ : Type u} (bytes : ByteArray) (probe : Nat) (initial : σ)
    (exits : σ → Array UInt8) (advance : σ → Nat → UInt8 → σ) (emit : σ → Nat → UInt8 → Bool)
    (record : σ → Nat → UInt8 → UInt32 × UInt32 × UInt32) :
    (Falkara.Kernel.byteRecords bytes probe initial exits advance emit record).size ≤
      3 * bytes.size := by
  let keys := fun v : σ × Array UInt32 ↦ exits v.1
  let step := fun (v : σ × Array UInt32) i b ↦
    let (s,out) := v
    let out := if emit s i b then
      let (a,m,z) := record s i b
      ((out.push a).push m).push z
    else out
    (advance s i b, out)
  have growth (s : σ × Array UInt32) (i : Nat) (b : UInt8) :
      (step s i b).2.size ≤ s.2.size + 3 := by
    cases s with
    | mk s out =>
      simp only [step]
      split <;> simp
  have bound (xs : List UInt8) (i : Nat) (s : σ × Array UInt32) :
      (Falkara.Kernel.setTransitions keys step xs i s).2.size ≤ s.2.size + 3 * xs.length := by
    induction xs generalizing i s with
    | nil => simp [Falkara.Kernel.setTransitions]
    | cons b bs ih =>
      rw [Falkara.Kernel.setTransitions]
      split
      · specialize ih (i + 1) (step s i b)
        have := growth s i b
        simp only [List.length_cons]
        omega
      · specialize ih (i + 1) s
        simp only [List.length_cons]
        omega
  change (Falkara.Kernel.setTransitions keys step bytes.data.toList 0 (initial, #[])).2.size ≤ _
  have h := bound bytes.data.toList 0 (initial, #[])
  simpa only [Array.size_empty, Nat.zero_add, Array.length_toList, ByteArray.size_data] using h

/-- A lookup that cannot be represented in a 32-bit cache may leave a zero marker. -/
theorem validStops_storeWord {input : Nat → UInt8} {pos stop : Nat} {cache : UInt8 → Nat}
    (b : UInt8) (valid : ValidStops input pos stop cache) (bound : pos ≤ stop) :
    let hit := lookupStop input b pos stop cache
    ValidStops input pos stop (fun key ↦ if key = b then if hit ≤ 4294967295 then hit else 0
      else cache key) := by
  intro hit
  by_cases fits : hit ≤ 4294967295
  · simpa [fits, hit] using validStops_refresh b valid bound
  · intro key
    by_cases eq : key = b
    · exact Or.inl (by simp [eq, fits])
    · simpa [eq] using valid key

end Translator.JavaScript

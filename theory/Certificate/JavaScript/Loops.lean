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

end Translator.JavaScript

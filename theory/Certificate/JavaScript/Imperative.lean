/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.JavaScript.Buffer
public import Certificate.JavaScript.Loops
public import TypeScript.Syntax

/-! # Imperative statement semantics, loop realization, and overlap/atomic-triple guards -/

@[expose] public section

namespace Translator.JavaScript
open TypeScript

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

end Translator.JavaScript

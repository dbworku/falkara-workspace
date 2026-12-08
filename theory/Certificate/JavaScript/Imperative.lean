/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.JavaScript.Buffer
public import TypeScript.Syntax

/-! # Execution of the first-order imperative fragment

A frame contains the lexical names of one block. Declarations start uninitialized, so both
a missing binding and a read in the temporal dead zone get stuck. Expression evaluation is
a parameter, as are typed-array element conversion and the representation of scalar values.
The statement rules fix evaluation order, assignment, iteration and abrupt completion.
-/

@[expose] public section

namespace Translator.JavaScript.Imperative
open TypeScript

/-- A declared lexical name and its initialized value, if any. -/
structure Slot (α : Type) where
  /-- Whether an assignment may replace this value after initialization. -/
  writable : Bool
  /-- Absent until execution reaches the declaration. -/
  value : Option α

/-- A frame in declaration order, with distinct names for a well-formed block. -/
abbrev Frame (α : Type) := List (String × Slot α)

/-- The lexical frames, innermost first, and the element-indexed backing allocations. -/
structure Machine (α : Type) where
  /-- Lexical frames. -/
  frames : List (Frame α)
  /-- The contents of typed-array allocations after element conversion. -/
  heap : Array (Array α)

/-- Create uninitialized slots for all lexical declarations directly in a block. -/
def frameFor {α : Type} (body : List Statement) : Frame α := body.filterMap fun
  | .mutable name _ _ => some (name, ⟨true, none⟩)
  | .constant _ false name _ _ => some (name, ⟨false, none⟩)
  | _ => none

/-- Resolve a lexical name, including an uninitialized slot that shadows an outer name. -/
def lookup {α : Type} (name : String) : List (Frame α) → Option (Slot α)
  | [] => none
  | frame :: rest => (frame.lookup name).orElse fun _ ↦ lookup name rest

/-- Change the nearest binding, only if it exists and the requested change is legal. -/
def change {α : Type} (name : String) (f : Slot α → Option (Slot α)) :
    List (Frame α) → Option (List (Frame α))
  | [] => none
  | frame :: rest => match frame.lookup name with
    | some slot => do
      let updated ← f slot
      return frame.set (frame.findIdx (·.1 == name)) (name, updated) :: rest
    | none => (frame :: ·) <$> change name f rest

/-- A normal completion, return, or throw. -/
inductive Completion (α : Type) where
  /-- Execution continues to the next statement. -/
  | normal
  /-- A return carries its result out of the function. -/
  | returned (value : α)
  /-- An exception carries its value out of the kernel. -/
  | thrown (value : α)

/-- The numeric expression fragment supplies evaluation, truth values, array references,
element addresses and the conversion performed by each typed-array store. -/
structure Operations (α : Type) where
  /-- Evaluate an expression with read-only lexical bindings. Allocations extend the heap. -/
  eval : List (Frame α) → Array (Array α) → Expression → Option (α × Array (Array α))
  /-- The boolean value of a condition. -/
  truth : α → Bool
  /-- Resolve a typed-array reference to a view. -/
  view : α → Option BufferView
  /-- A nonnegative integer index, absent for other numeric indices. -/
  index : α → Option Nat
  /-- Convert the right-hand value to the element representation of the destination. -/
  convert : α → α → α

/-- Evaluate an expression and carry the resulting heap forward. -/
def evaluate {α} (o : Operations α) (s : Machine α) (e : Expression) :
    Option (α × Machine α) := do
  let (v, h) ← o.eval s.frames s.heap e
  return (v, { s with heap := h })

/-- Initialize an uninitialized slot. -/
def initializeSlot {α} (s : Machine α) (name : String) (v : α) : Option (Machine α) := do
  let frames ← change name (fun slot ↦ do
    guard slot.value.isNone
    return { slot with value := some v }) s.frames
  return { s with frames }

/-- Replace an initialized writable slot. -/
def assign {α} (s : Machine α) (name : String) (v : α) : Option (Machine α) := do
  let frames ← change name (fun slot ↦ do
    guard (slot.writable && slot.value.isSome)
    return { slot with value := some v }) s.frames
  return { s with frames }

/-- Store through the typed-array view after evaluating base, index, and value in that order. -/
def store {α} (o : Operations α) (s : Machine α) (base index value : Expression) :
    Option (Machine α) := do
  let (array, s) ← evaluate o s base
  let (key, s) ← evaluate o s index
  let (v, s) ← evaluate o s value
  let view ← o.view array
  match o.index key with
  | none => return s
  | some i => return { s with heap := view.write s.heap i (o.convert array v) }

mutual

/-- Execution of a single statement on a normal incoming path. -/
inductive Executes {α : Type} (o : Operations α) :
    Statement → Machine α → Machine α → Completion α → Prop where
  /-- Initialize a mutable slot in the current scope. -/
  | mutable {n e ty s t u v} : evaluate o s e = some (v,t) → initializeSlot t n v = some u →
    Executes o (.mutable n e ty) s u .normal
  /-- Initialize the lexical constant after computing its initializer. -/
  | constant {d n ty e s t u v} : evaluate o s e = some (v,t) → initializeSlot t n v = some u →
    Executes o (.constant d false n ty e) s u .normal
  /-- Update the nearest mutable binding. -/
  | assignName {n e s t u v} : evaluate o s e = some (v,t) → assign t n v = some u →
    Executes o (.assign n e) s u .normal
  /-- Update one typed-array cell. -/
  | assignIndex {a i e s t} : store o s a i e = some t → Executes o (.assignIndex a i e) s t .normal
  /-- Return the evaluated expression. -/
  | returned {e s t v} : evaluate o s e = some (v,t) → Executes o (.return e) s t (.returned v)
  /-- Throw the evaluated expression. -/
  | thrown {e s t v} : evaluate o s e = some (v,t) → Executes o (.throwError e) s t (.thrown v)
  /-- Leave a lexical frame on both normal and abrupt exits. -/
  | scope {body s f outer h c} :
    Runs o body { s with frames := frameFor body :: s.frames } ⟨f :: outer, h⟩ c →
    Executes o (.scope body) s ⟨outer, h⟩ c
  /-- Enter only the selected branch. -/
  | branch {e yes no s t u v c} : evaluate o s e = some (v,t) →
    Executes o (.scope (if o.truth v then yes else no)) t u c →
    Executes o (.ifElse e yes no) s u c
  /-- A false condition terminates the loop. -/
  | whileDone {e body s t v} : evaluate o s e = some (v,t) → o.truth v = false →
    Executes o (.whileLoop e body) s t .normal
  /-- A normal iteration tests the condition again. -/
  | whileNext {e body s t u r v c} : evaluate o s e = some (v,t) → o.truth v = true →
    Executes o (.scope body) t u .normal → Executes o (.whileLoop e body) u r c →
    Executes o (.whileLoop e body) s r c
  /-- A return or throw bypasses the back edge. -/
  | whileAbrupt {e body s t u v c} : evaluate o s e = some (v,t) → o.truth v = true →
    c ≠ .normal → Executes o (.scope body) t u c → Executes o (.whileLoop e body) s u c
  /-- Evaluate the initializer once, the bound per test, and the stride after a normal body. -/
  | range {i start stop stride body s t c} :
    Executes o (.scope [.mutable i start, .whileLoop (.binary .lessThan (.identifier i) stop)
      [.scope body, .assign i (.binary .add (.identifier i) stride)]]) s t c →
    Executes o (.forRange i start stop stride body) s t c

/-- Sequence statements up to the first return or throw. -/
inductive Runs {α : Type} (o : Operations α) :
    List Statement → Machine α → Machine α → Completion α → Prop where
  /-- An empty sequence completes normally. -/
  | nil {s} : Runs o [] s s .normal
  /-- Continue after a normal statement. -/
  | next {h tail s t u c} : Executes o h s t .normal → Runs o tail t u c → Runs o (h :: tail) s u c
  /-- Propagate an abrupt completion. -/
  | abrupt {h tail s t c} : c ≠ .normal → Executes o h s t c → Runs o (h :: tail) s t c
end

/-- Throw bypasses all following statements, including indexed writes. -/
theorem throw_stops {α} (o : Operations α) {e s t v} (rest : List Statement)
    (h : evaluate o s e = some (v,t)) : Runs o (.throwError e :: rest) s t (.thrown v) :=
  .abrupt (by intro h; cases h) (.thrown h)

/-- A rejected write branches to a throw before either the store or later statements can run.
The fault expression only reads the supplied message, so the fault exposes exactly the heap
at the guard, including writes completed by earlier iterations. -/
theorem rejected_write {α} (o : Operations α) (s : Machine α)
    (invalid fault base index value : Expression) (tail : List Statement) (flag reason : α)
    (test : evaluate o s invalid = some (flag,s)) (bad : o.truth flag = true)
    (message : evaluate o { s with frames := frameFor [.throwError fault] :: s.frames } fault =
      some (reason, { s with frames := frameFor [.throwError fault] :: s.frames })) :
    Runs o (.ifElse invalid [.throwError fault] [] :: .assignIndex base index value :: tail)
      s s (.thrown reason) := by
  apply Runs.abrupt (by intro h; cases h)
  apply Executes.branch test
  rw [bad]
  exact .scope (throw_stops o [] message)

/-- A successful prefix followed by an invalid cell exposes the prefix's final machine.
This includes earlier writes within the faulting row and scratch cleared before a scatter. -/
theorem append_normal {α} {o : Operations α} {before tail : List Statement} {s u : Machine α}
    (run : Runs o before s u .normal) {t c} (after : Runs o tail u t c) :
    Runs o (before ++ tail) s t c := by
  induction before generalizing s with
  | nil => cases run; exact after
  | cons head rest ih =>
    cases run with
    | next h following => exact .next h (ih following)
    | abrupt bad _ => exact False.elim (bad rfl)

/-- A failure after a successful write exposes that write through every alias of the output.
Statements after the throw leave the caller-visible heap at the fault site. -/
theorem store_then_throw {α} (o : Operations α) (s : Machine α)
    (base key value fault : Expression) (rest : List Statement)
    (a k v exception : α) (writer reader : BufferView) (i j : Nat)
    (baseEval : evaluate o s base = some (a, s)) (keyEval : evaluate o s key = some (k, s))
    (valueEval : evaluate o s value = some (v, s)) (resolve : o.view a = some writer)
    (index : o.index k = some i) (same : reader.store = writer.store)
    (inWriter : i < writer.length) (inReader : j < reader.length)
    (address : reader.offset + j = writer.offset + i) (data : Array α)
    (present : s.heap[writer.store]? = some data) (within : writer.offset + i < data.size)
    (faultEval : ∀ h, evaluate o { s with heap := h } fault = some (exception, { s with heap := h })) :
    ∃ t, Runs o (.assignIndex base key value :: .throwError fault :: rest) s t (.thrown exception) ∧
      reader.read t.heap j = some (o.convert a v) := by
  let t := { s with heap := writer.write s.heap i (o.convert a v) }
  refine ⟨t, .next (.assignIndex ?_) (throw_stops o rest (faultEval _)), ?_⟩
  · simp [store, baseEval, keyEval, valueEval, resolve, index]
  · exact read_write_alias s.heap reader writer same i j inWriter inReader address data present within _

/-- Realize the bounded-loop relation with the actual while statement. The generated fuel
local and scalar state may be represented by any layout that the guard and body preserve. -/
theorem execute_while {α S : Type} (o : Operations α) (condition : Expression)
    (statements : List Statement) (test : S → Bool) (step : S → S → Prop)
    (layout : Nat → S → Machine α)
    (guardEval : ∀ n s, ∃ v, evaluate o (layout n s) condition = some (v, layout n s) ∧
      o.truth v = (decide (0 < n) && test s))
    (bodyEval : ∀ n s t, step s t →
      Executes o (.scope statements) (layout (n + 1) s) (layout n t) .normal)
    {n s t} (run : WhileExecution test step n s t) :
    ∃ k, Executes o (.whileLoop condition statements) (layout n s) (layout k t) .normal := by
  induction run with
  | exhausted =>
    obtain ⟨v, read, h⟩ := guardEval 0 _
    exact ⟨0, .whileDone read (by simpa using h)⟩
  | stop halt =>
    obtain ⟨v, read, h⟩ := guardEval (_ + 1) _
    exact ⟨_, .whileDone read (by simpa [halt] using h)⟩
  | next go advance _ ih =>
    obtain ⟨k, rest⟩ := ih
    obtain ⟨v, read, h⟩ := guardEval (_ + 1) _
    exact ⟨k, .whileNext read (by simpa [go] using h) (bodyEval _ _ _ advance) rest⟩

/-- Realize {name}`RangeExecution` on the desugared loop body of {lit}`forRange`. -/
theorem execute_forRange_while {α S : Type} (o : Operations α) (idx : String)
    (stop stride : Expression) (body : List Statement)
    (stopVal strideVal : Nat) (step : Nat → S → S → Prop)
    (stateOf : Nat → S → Machine α)
    (testEval : ∀ i s, ∃ v,
      evaluate o (stateOf i s) (.binary .lessThan (.identifier idx) stop) = some (v, stateOf i s) ∧
      o.truth v = decide (i < stopVal))
    (iterEval : ∀ i s t, i < stopVal → i + strideVal < 2 ^ 53 → step i s t →
      Executes o (.scope [.scope body, .assign idx (.binary .add (.identifier idx) stride)])
        (stateOf i s) (stateOf (i + strideVal) t) .normal)
    {startVal s t} (run : RangeExecution stopVal strideVal step startVal s t) :
    ∃ endIdx, Executes o (.whileLoop (.binary .lessThan (.identifier idx) stop)
      [.scope body, .assign idx (.binary .add (.identifier idx) stride)])
      (stateOf startVal s) (stateOf endIdx t) .normal := by
  induction run with
  | @done i s hdone =>
    obtain ⟨v, read, ht⟩ := testEval i s
    exact ⟨i, .whileDone read (by simpa [Nat.not_lt.mpr hdone] using ht)⟩
  | @next i s u r hlt hsafe hstep _ ih =>
    obtain ⟨endIdx, hrest⟩ := ih
    obtain ⟨v, read, ht⟩ := testEval i s
    exact ⟨endIdx, .whileNext read (by simpa [hlt] using ht) (iterEval i s u hlt hsafe hstep) hrest⟩

/-- Realize {name}`RangeExecution` directly with the emitted {lit}`forRange` statement. -/
theorem execute_forRange {α S : Type} (o : Operations α) (idx : String)
    (start stop stride : Expression) (body : List Statement)
    (stopVal strideVal startVal : Nat) (step : Nat → S → S → Prop)
    (stateOf : Nat → S → Machine α) (s0 : Machine α) (s t : S)
    (initStep :
      Executes o (.mutable idx start none)
        { s0 with frames :=
            frameFor [.mutable idx start none,
              .whileLoop (.binary .lessThan (.identifier idx) stop)
                [.scope body, .assign idx (.binary .add (.identifier idx) stride)]] :: s0.frames }
        (stateOf startVal s) .normal)
    (testEval : ∀ i x, ∃ v,
      evaluate o (stateOf i x) (.binary .lessThan (.identifier idx) stop) = some (v, stateOf i x) ∧
      o.truth v = decide (i < stopVal))
    (iterEval : ∀ i x y, i < stopVal → i + strideVal < 2 ^ 53 → step i x y →
      Executes o (.scope [.scope body, .assign idx (.binary .add (.identifier idx) stride)])
        (stateOf i x) (stateOf (i + strideVal) y) .normal)
    (run : RangeExecution stopVal strideVal step startVal s t)
    (frameShape : ∀ endIdx, ∃ f outer, (stateOf endIdx t).frames = f :: outer) :
    ∃ endIdx f outer, (stateOf endIdx t).frames = f :: outer ∧
      Executes o (.forRange idx start stop stride body) s0 ⟨outer, (stateOf endIdx t).heap⟩ .normal := by
  obtain ⟨endIdx, hwhile⟩ := execute_forRange_while o idx stop stride body stopVal strideVal step
    stateOf testEval iterEval run
  obtain ⟨f, outer, hframes⟩ := frameShape endIdx
  refine ⟨endIdx, f, outer, hframes, .range (.scope (f := f) ?_)⟩
  have hruns : Runs o [.mutable idx start none,
      .whileLoop (.binary .lessThan (.identifier idx) stop)
        [.scope body, .assign idx (.binary .add (.identifier idx) stride)]]
      { s0 with frames :=
          frameFor [.mutable idx start none,
            .whileLoop (.binary .lessThan (.identifier idx) stop)
              [.scope body, .assign idx (.binary .add (.identifier idx) stride)]] :: s0.frames }
      (stateOf endIdx t) .normal :=
    .next initStep (.next hwhile .nil)
  cases hend : stateOf endIdx t with
  | mk frames heap =>
    rw [hend] at hframes hruns
    dsimp only at hframes
    subst hframes
    exact hruns

/-- An overlap guard rejects non-disjoint views before any subsequent writes execute. -/
theorem overlap_guard_rejects {α} (o : Operations α) (s : Machine α)
    (overlapExpr fault : Expression) (body : List Statement) (a b : BufferView)
    (flag reason : α)
    (notApart : ¬a.Disjoint b)
    (evalOverlap : evaluate o s overlapExpr = some (flag, s))
    (matchesModel : o.truth flag =
      decide (a.store = b.store ∧ 0 < a.length ∧ 0 < b.length ∧
        a.offset < b.offset + b.length ∧ b.offset < a.offset + a.length))
    (faultEval : evaluate o { s with frames := frameFor [.throwError fault] :: s.frames } fault =
      some (reason, { s with frames := frameFor [.throwError fault] :: s.frames })) :
    Runs o (.ifElse overlapExpr [.throwError fault] [] :: body) s s (.thrown reason) := by
  have htrue : o.truth flag = true := by
    rw [matchesModel, decide_eq_true_iff]
    exact Classical.not_not.mp (mt (disjoint_iff_no_overlap a b).mpr notApart)
  apply Runs.abrupt (by intro h; cases h)
  apply Executes.branch evalOverlap
  rw [htrue]
  exact .scope (throw_stops o [] faultEval)

/-- Three checked word stores execute atomically after capacity verification and preserve every
disjoint view of the heap. -/
theorem atomic_triple_preserves_disjoint {α} (o : Operations α) (s : Machine α)
    (outExpr k0 k1 k2 v0 v1 v2 : Expression) (writer reader : BufferView)
    (apart : writer.Disjoint reader) (s1 s2 s3 : Machine α)
    (h0 : store o s outExpr k0 v0 = some s1)
    (h1 : store o s1 outExpr k1 v1 = some s2)
    (h2 : store o s2 outExpr k2 v2 = some s3)
    (viewOnly : (∃ i x, s1.heap = writer.write s.heap i x) ∧
      (∃ i x, s2.heap = writer.write s1.heap i x) ∧
      (∃ i x, s3.heap = writer.write s2.heap i x)) (j : Nat) :
    Runs o [.assignIndex outExpr k0 v0, .assignIndex outExpr k1 v1, .assignIndex outExpr k2 v2]
      s s3 .normal ∧ reader.read s3.heap j = reader.read s.heap j := by
  rcases viewOnly with ⟨⟨i0, x0, e0⟩, ⟨i1, x1, e1⟩, ⟨i2, x2, e2⟩⟩
  refine ⟨.next (.assignIndex h0) (.next (.assignIndex h1) (.next (.assignIndex h2) .nil)), ?_⟩
  rw [e2, read_write_disjoint _ _ _ apart, e1, read_write_disjoint _ _ _ apart,
    e0, read_write_disjoint _ _ _ apart]

end Translator.JavaScript.Imperative

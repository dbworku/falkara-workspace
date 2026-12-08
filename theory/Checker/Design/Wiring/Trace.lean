/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Checker.Design.Wiring

meta import Mathlib.Init -- shake: keep

/-!
# Synchronous traces

The inputs and outputs of a wiring term are signals indexed by the clock tick. A leaf relates
its input to its output from its own initial state. Plumbing acts pointwise. Feedback feeds
the initial value into the first tick and the loop output of each tick into the next one,
as in {cite "katis2002feedback"}[Section 2]. The checker builds at most one feedback around the
scheduled leaves. Its identity plumbing can be elided at any position of the schedule.
-/

public section

namespace Translator.Wiring

/-- Reads a selection at one tick, looking up constants by box identifier. -/
def Selection.read (constants : String → Option Value) (input : Value) : Selection → Option Value
  | .whole => some input
  | .first selection => do
    let .pair x _ ← selection.read constants input | none
    return x
  | .second selection => do
    let .pair _ y ← selection.read constants input | none
    return y
  | .pair left right => return .pair (← left.read constants input) (← right.read constants input)
  | .constant id => constants id

/-- Rebasing a port selection preserves its value when a leaf extends the environment. -/
theorem Selection.read_rebase {constants : String → Option Value} {input saved : Value}
    {base : Selection} (h : base.read constants input = some saved) (selection : Selection) :
    (Selection.rebase base selection).read constants input = selection.read constants saved := by
  induction selection with
  | whole => exact h
  | constant => rfl
  | first _ ih | second _ ih => simp only [Selection.rebase, Selection.read, ih]
  | pair _ _ left right => simp only [Selection.rebase, Selection.read, left, right]

/-- Each source selected by the scheduler belongs to a wire of the original diagram entering
exactly the requested box and port. -/
theorem wire_of_wireSource {design : Design} {box : Design.Box} {port : String}
    {source : String × String} (h : wireSource design box port = .ok source) :
    ∃ wire ∈ design.wires, wire.to.box = box.id ∧ wire.to.port = port ∧
      (wire.from.box, wire.from.port) = source := by
  unfold wireSource at h
  split at h
  next wire found =>
    have target := List.find?_some found
    simp only [Bool.and_eq_true, beq_iff_eq] at target
    exact ⟨wire, List.mem_of_find?_eq_some found, target.1, target.2, Except.ok.inj h⟩
  next => contradiction

/-- Packing the live ports and selecting their components in the next environment preserves
every port value in order, including when the only live port is the whole product. -/
theorem Selection.read_componentsOf {constants : String → Option Value} {input target : Value}
    (ports : List Selection) {packed base : Selection} {saved : Value}
    (pack : Selection.pairOf ports = some packed)
    (source : packed.read constants input = some saved)
    (placed : base.read constants target = some saved) :
    ((Selection.componentsOf ports.length base).map (Selection.read constants target)) =
      ports.map (Selection.read constants input) := by
  induction ports generalizing packed base saved with
  | nil => cases pack
  | cons head rest ih =>
    cases rest with
    | nil =>
      cases pack
      simpa [Selection.componentsOf] using placed.trans source.symm
    | cons second tail =>
      cases right : Selection.pairOf (second :: tail) with
      | none => simp [Selection.pairOf, right] at pack
      | some rightPort =>
        have hp : Selection.pair head rightPort = packed := by
          simpa only [Selection.pairOf, right, Option.map_some, Option.some.injEq] using pack
        subst packed
        cases hhead : head.read constants input <;> cases htail : rightPort.read constants input <;>
          simp only [Selection.read, hhead, htail, bind, Option.bind] at source <;> cases source
        simp only [List.length_cons, Selection.componentsOf, List.map_cons]
        congr 1
        · simp [Selection.read, placed, hhead]
        · exact ih right htail (by simp [Selection.read, placed])

/-- The signals of a diagram, sampled at natural-number clock ticks. -/
abbrev Signal := Nat → Value

/-- Input and output ports carry the same signal on every wire of the design. -/
def WiresAgree (design : Design) (inputs outputs : String → String → Signal) : Prop :=
  ∀ wire ∈ design.wires, inputs wire.to.box wire.to.port = outputs wire.from.box wire.from.port

/-- Reading the source chosen by the scheduler gives the signal at the requested input port. -/
theorem WiresAgree.signal_of_source {design : Design} {inputs outputs : String → String → Signal}
    (agree : WiresAgree design inputs outputs) {box : Design.Box} {port : String}
    {source : String × String} (h : wireSource design box port = .ok source) :
    inputs box.id port = outputs source.1 source.2 := by
  obtain ⟨wire, member, targetBox, targetPort, rfl⟩ := wire_of_wireSource h
  simpa only [targetBox, targetPort] using agree wire member

/-- Pairs two signals at each tick. -/
def pairSignals (first second : Signal) : Signal := fun tick => .pair (first tick) (second tick)

/-- Delays a signal by one tick from its initial value. -/
def delaySignal (initial : Value) (signal : Signal) : Signal
  | 0 => initial
  | tick + 1 => signal tick

/-- The synchronous input and output trace relation of the wiring grammar. Each leaf starts
from the state specified by its box. -/
def Term.Behavior (leaf : String → Signal → Signal → Prop) (constants : String → Option Value)
    (initial : Value) : Term → Signal → Signal → Prop
  | .box id, x, y => leaf id x y
  | .identity _, x, y => x = y
  | .ofFunction _ selection, x, y => ∀ n, selection.read constants (x n) = some (y n)
  | .series first second, x, y =>
    ∃ mid, first.Behavior leaf constants initial x mid ∧
      second.Behavior leaf constants initial mid y
  | .parallel first second, x, y => ∃ a b c d,
    x = pairSignals a b ∧ y = pairSignals c d ∧
      first.Behavior leaf constants initial a c ∧ second.Behavior leaf constants initial b d
  | .feedback body, x, y => ∃ loop, body.Behavior leaf constants initial
    (pairSignals x (delaySignal initial loop)) (pairSignals y loop)

variable {leaf : String → Signal → Signal → Prop} {constants : String → Option Value}
  {initial : Value}

/-- Identity plumbing relates exactly equal input and output signals. -/
theorem Term.behavior_of_passesInput (term : Term) (h : Term.passesInput term)
    (x y : Signal) : term.Behavior leaf constants initial x y ↔ x = y := by
  cases term <;> simp_all only [Term.passesInput, Bool.false_eq_true, Term.Behavior, iff_self]
  rename_i selection
  cases selection <;> simp_all [Selection.read, funext_iff]

/-- Removing a unit carrier when composing machines preserves the serial trace relation. -/
theorem Term.behavior_seriesOf (first second : Term) (x y : Signal) :
    (first.seriesOf second).Behavior leaf constants initial x y ↔
      ∃ mid, first.Behavior leaf constants initial x mid ∧
      second.Behavior leaf constants initial mid y := by
  unfold Term.seriesOf
  split <;> rename_i h
  · simp [first.behavior_of_passesInput h]
  · split <;> rename_i h'
    · simp [second.behavior_of_passesInput h']
    · rfl

/-- Pairing selections succeeds precisely when both selected values are available. -/
theorem Selection.read_pair_eq_some {constants : String → Option Value} {input a b : Value}
    {left right : Selection} :
    (Selection.pair left right).read constants input = some (.pair a b) ↔
      left.read constants input = some a ∧ right.read constants input = some b := by
  cases hl : left.read constants input <;> cases hr : right.read constants input <;>
    simp [Selection.read, hl, hr]

/-- A scheduled leaf reads the selected operand, keeps the selected live wires, and pairs them
with its output. This covers both keeping the whole environment and compacting its live ports. -/
theorem Term.behavior_leafStage (environment keptType : Lean.Expr) (kept operand : Selection)
    (id : String) (x y : Signal) :
    (Term.seriesOf (.ofFunction environment (.pair kept operand))
      (.parallel (.identity keptType) (.box id))).Behavior leaf constants initial x y ↔
      ∃ saved argument output : Signal,
        (∀ n, kept.read constants (x n) = some (saved n)) ∧
        (∀ n, operand.read constants (x n) = some (argument n)) ∧
        leaf id argument output ∧ y = pairSignals saved output := by
  rw [Term.behavior_seriesOf]
  constructor
  · rintro ⟨_, select, a, b, c, d, rfl, rfl, same, box⟩
    change a = c at same
    subst c
    exact ⟨a, b, d, fun n ↦ (Selection.read_pair_eq_some.mp (select n)).1,
      fun n ↦ (Selection.read_pair_eq_some.mp (select n)).2, box, rfl⟩
  · rintro ⟨a, b, d, saved, argument, box, rfl⟩
    exact ⟨pairSignals a b, fun n ↦ Selection.read_pair_eq_some.mpr ⟨saved n, argument n⟩,
      a, b, a, d, rfl, rfl, rfl, box⟩

/-- A schedule has one output signal per stage. Each stage reads the output of its predecessor,
and the last selection reads the final signal. -/
def Schedule.Runs (steps : List Term) (last : Term) (leaf : String → Signal → Signal → Prop)
    (constants : String → Option Value) (initial : Value) (x y : Signal) : Prop :=
  ∃ outputs : List Signal,
    steps.length = outputs.length ∧
    (∀ edge ∈ steps.zip ((x :: outputs).zip outputs),
      edge.1.Behavior leaf constants initial edge.2.1 edge.2.2) ∧
    last.Behavior leaf constants initial ((x :: outputs).getLast (by simp)) y

/-- Serial composition with identity elimination realizes exactly the individual stages at
the successive signals of the schedule. -/
theorem behavior_schedule (steps : List Term) (last : Term) (x y : Signal) :
    (steps.foldr Term.seriesOf last).Behavior leaf constants initial x y ↔
      Schedule.Runs steps last leaf constants initial x y := by
  induction steps generalizing x with
  | nil =>
    constructor
    · intro h
      exact ⟨[], rfl, by simp, h⟩
    · rintro ⟨outputs, length, edges, result⟩
      cases outputs with
      | nil => exact result
      | cons => contradiction
  | cons first rest ih =>
    rw [List.foldr_cons, Term.behavior_seriesOf]
    constructor
    · rintro ⟨mid, step, tail⟩
      obtain ⟨outputs, length, edges, result⟩ := (ih mid).mp tail
      exact ⟨mid :: outputs, congrArg Nat.succ length, by simpa using And.intro step edges, result⟩
    · rintro ⟨outputs, length, edges, result⟩
      cases outputs with
      | nil => contradiction
      | cons mid tail =>
        simp only [List.zip_cons_cons, List.forall_mem_cons] at edges
        exact ⟨mid, edges.1, (ih mid).mpr ⟨tail, Nat.succ.inj length, edges.2, result⟩⟩

/-- At every stage the output is the input of the next stage. Feedback relates the stored signal
to the next value of each delay, with the initial values at tick zero. -/
def Schedule.Realizes (plan : Schedule) (leaf : String → Signal → Signal → Prop)
    (constants : String → Option Value) (initial : Value) (x y : Signal) : Prop :=
  let run := Schedule.Runs plan.steps plan.last leaf constants initial
  if plan.loops.isSome then
    ∃ loop, run (pairSignals x (delaySignal initial loop)) (pairSignals y loop)
  else run x y

/-- The machine produced by successful compilation realizes the scheduled synchronous trace,
including the delayed feedback boundary. -/
theorem behavior_of_compile {grammar : Grammar} {leaves : Leaves} {diagram : Design}
    {compiled : Compiled} (h : compile grammar leaves diagram = .ok compiled) :
    ∃ plan, schedule grammar leaves diagram = .ok plan ∧ ∀ x y,
      compiled.term.Behavior leaf constants initial x y ↔
        plan.Realizes leaf constants initial x y := by
  cases hs : schedule grammar leaves diagram with
  | error e =>
    change Except.map Schedule.assemble (schedule grammar leaves diagram) = .ok compiled at h
    rw [hs] at h
    cases h
  | ok plan =>
    change Except.map Schedule.assemble (schedule grammar leaves diagram) = .ok compiled at h
    rw [hs] at h
    cases h
    refine ⟨plan, rfl, fun x y ↦ ?_⟩
    simp only [Schedule.assemble, Schedule.Realizes]
    split <;> simp only [Term.Behavior, behavior_schedule]

end Translator.Wiring

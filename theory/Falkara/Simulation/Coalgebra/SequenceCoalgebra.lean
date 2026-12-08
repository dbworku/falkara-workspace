/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Simulation.Functor
public import Falkara.Simulation.Functor.BinaryProductFunctor
public import Falkara.Simulation.MonadicStream
public import Mathlib.CategoryTheory.Endofunctor.Algebra

import Mathlib.Data.Seq.Basic

/-!
# Sequence Coalgebra

The module defines the sequence coalgebras, the coalgebras of the options of the binary products
with a type of outputs, their behavior, the map into the sequences of outputs, the final coalgebra
of the functor, their steps, which keep the next state beside every output, and the coalgebra that
maps every output.

## Implementation Notes

The behavior takes its name from the behavior map of Jacobs, as that of a stream coalgebra does,
and its sequence from {name}`Stream'.Seq.corec` of Mathlib, whose step gives either nothing or the
output and the next state, as the coalgebra structure does.

The coalgebra gives its step in a lawful monad, the identity monad {name}`Id` unless a monad is
given, as {lit}`StreamCoalgebra` does, so that a step may take an effect, and the coalgebras in the
identity monad are those of the section. The coalgebra that maps every output is stated for every
lawful monad, and the behavior and the steps in a monad, {lit}`behaviorM` and {lit}`stepsM`, are
the unfold of the step in the monad until it gives nothing, a stream in the monad by its
prefixes, which in the identity monad are the prefixes of the behavior and of the steps. Their
laws hold in every lawful monad as well.
-/

@[expose] public section

namespace Falkara.Simulation

universe u

/-- A sequence coalgebra, which gives from every state either nothing or an output and the next
state in a monad.

{cite "jacobs2017introduction"}[Section 2.2.1] -/
abbrev SequenceCoalgebra (Output : Type u) (m : Type u → Type u := Id) [Monad m]
    [LawfulMonad m] :=
  CategoryTheory.Endofunctor.Coalgebra
    (Functor.comp (Functor.comp (binaryProductFunctor.obj Output)
      (CategoryTheory.ofTypeFunctor Option)) (CategoryTheory.ofTypeFunctor m))

/-- The behavior of a sequence coalgebra, which gives from every state the sequence of the outputs
that the coalgebra gives from the state on until it gives nothing.

{cite "jacobs2017introduction"}[Definition 2.3.1] -/
def SequenceCoalgebra.behavior {Output : Type u} (coalgebra : SequenceCoalgebra Output)
    (state : coalgebra.V) : Stream'.Seq Output :=
  Stream'.Seq.corec (fun current ↦
    (coalgebra.str current : Option (Output × coalgebra.V)).map fun step ↦ (step.1, step.2)) state

/-- The steps of a sequence coalgebra, which gives from every state the sequence of the steps that
the coalgebra takes from the state on until it gives nothing, each an output with the next state,
the behavior of the coalgebra whose output is the whole step.

{cite "jacobs2017introduction"}[generalizes Definition 2.3.1] -/
def SequenceCoalgebra.steps {Output : Type u} (coalgebra : SequenceCoalgebra Output)
    (state : coalgebra.V) : Stream'.Seq ((binaryProductFunctor.obj Output).obj coalgebra.V) :=
  Stream'.Seq.corec (fun current ↦
    let step : Option (Output × coalgebra.V) := coalgebra.str current
    step.map fun step ↦ (step, step.2)) state

/-- The coalgebra that maps every output of a sequence coalgebra by a function, upon the state space
of the coalgebra.

{name}`CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans` -/
def SequenceCoalgebra.mapOutput {Output MappedOutput : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (coalgebra : SequenceCoalgebra Output m)
    (f : (output : Output) → MappedOutput) : SequenceCoalgebra MappedOutput m where
  V := coalgebra.V
  str := TypeCat.ofHom fun state ↦
    ((fun (step : Option (Output × coalgebra.V)) ↦ step.map fun step ↦ (f step.1, step.2)) <$>
      (coalgebra.str state : m (Option (Output × coalgebra.V))) :
      m (Option (MappedOutput × coalgebra.V)))

/-- The behavior of a sequence coalgebra in a monad, which gives from every state the stream in the
monad of the outputs that the coalgebra gives from the state on until it gives nothing.

{cite "jacobs2017introduction"}[generalizes Definition 2.3.1] -/
def SequenceCoalgebra.behaviorM {Output : Type u} {m : Type u → Type u} [Monad m] [LawfulMonad m]
    (coalgebra : SequenceCoalgebra Output m) (state : coalgebra.V) : MonadicStream m Output :=
  MonadicStream.unfoldOption (fun current ↦
    (fun (step : Option (Output × coalgebra.V)) ↦ step.map fun step ↦ (step.1, step.2)) <$>
      (coalgebra.str current : m (Option (Output × coalgebra.V)))) state

/-- The steps of a sequence coalgebra in a monad, which gives from every state the stream in the
monad of the steps that the coalgebra takes from the state on until it gives nothing, each an
output with the next state.

{cite "jacobs2017introduction"}[generalizes Definition 2.3.1] -/
def SequenceCoalgebra.stepsM {Output : Type u} {m : Type u → Type u} [Monad m] [LawfulMonad m]
    (coalgebra : SequenceCoalgebra Output m) (state : coalgebra.V) :
    MonadicStream m ((binaryProductFunctor.obj Output).obj coalgebra.V) :=
  MonadicStream.unfoldOption (fun current ↦
    (fun (step : Option (Output × coalgebra.V)) ↦ step.map fun step ↦ (step, step.2)) <$>
      (coalgebra.str current : m (Option (Output × coalgebra.V)))) state

namespace SequenceCoalgebra

/-- The coalgebra that maps every output of a sequence coalgebra by a function is the image of the
coalgebra under the functor of coalgebras of the natural transformation that maps every output by
the function.

{name}`CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans` -/
theorem mapOutput_eq_functorOfNatTrans_obj {Output MappedOutput : Type u} {m : Type u → Type u}
    [Monad m] [LawfulMonad m] (coalgebra : SequenceCoalgebra Output m)
    (f : (output : Output) → MappedOutput) :
    coalgebra.mapOutput f = (CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans
      (CategoryTheory.Functor.whiskerRight
        (CategoryTheory.Functor.whiskerRight (binaryProductFunctor.map (TypeCat.ofHom f))
          (CategoryTheory.ofTypeFunctor Option))
        (CategoryTheory.ofTypeFunctor m))).obj coalgebra :=
  rfl

/-- In the identity monad, every prefix of the behavior of a sequence coalgebra in a monad is the
prefix of its behavior. -/
theorem behaviorM_take {Output : Type u} (coalgebra : SequenceCoalgebra Output)
    (state : coalgebra.V) (count : ℕ) :
    coalgebra.behaviorM state count = (coalgebra.behavior state).take count :=
  MonadicStream.unfoldOption_id _ _ _

/-- In the identity monad, every prefix of the steps of a sequence coalgebra in a monad is the
prefix of its steps. -/
theorem stepsM_take {Output : Type u} (coalgebra : SequenceCoalgebra Output)
    (state : coalgebra.V) (count : ℕ) :
    coalgebra.stepsM state count = (coalgebra.steps state).take count :=
  MonadicStream.unfoldOption_id _ _ _

/-- In every lawful monad, the behavior of a sequence coalgebra is the stream of the outputs of its
steps. -/
theorem behaviorM_eq_map_stepsM {Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (coalgebra : SequenceCoalgebra Output m) (state : coalgebra.V) (count : ℕ) :
    coalgebra.behaviorM state count =
      MonadicStream.map (fun (step : Output × coalgebra.V) ↦ step.1) (coalgebra.stepsM state)
        count := by
  -- The two maps meet on the computation of the option, which the step of the coalgebra is.
  have h (step : m (Option (Output × coalgebra.V))) :
      (fun (step : Option (Output × coalgebra.V)) ↦ step.map fun step ↦ (step.1, step.2)) <$>
        step =
      (fun (result : Option ((Output × coalgebra.V) × coalgebra.V)) ↦
          result.map fun result ↦ (result.1.1, result.2)) <$>
        (fun (step : Option (Output × coalgebra.V)) ↦ step.map fun step ↦ (step, step.2)) <$>
          step := by
    rw [Functor.map_map]
    exact congrArg (· <$> step) (funext fun step ↦ by rcases step with _ | step <;> rfl)
  exact (congrArg (MonadicStream.unfoldOption · state count) (funext fun _ ↦ h _)).trans
    (MonadicStream.unfoldOption_map _ _ state count)

/-- In every lawful monad, the behavior of the coalgebra that maps every output of a sequence
coalgebra maps every output of the behavior of the coalgebra. -/
theorem behaviorM_mapOutput {Output MappedOutput : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (coalgebra : SequenceCoalgebra Output m)
    (f : (output : Output) → MappedOutput) (state : coalgebra.V) (count : ℕ) :
    (coalgebra.mapOutput f).behaviorM state count =
      MonadicStream.map f (coalgebra.behaviorM state) count := by
  -- The two maps meet on the computation of the option, which the step of the coalgebra is.
  have h (step : m (Option (Output × coalgebra.V))) :
      (fun (step : Option (MappedOutput × coalgebra.V)) ↦
          step.map fun step ↦ (step.1, step.2)) <$>
        (fun (step : Option (Output × coalgebra.V)) ↦ step.map fun step ↦ (f step.1, step.2)) <$>
          step =
      (fun (result : Option (Output × coalgebra.V)) ↦
          result.map fun result ↦ (f result.1, result.2)) <$>
        (fun (step : Option (Output × coalgebra.V)) ↦ step.map fun step ↦ (step.1, step.2)) <$>
          step := by
    rw [Functor.map_map, Functor.map_map]
    exact congrArg (· <$> step) (funext fun step ↦ by rcases step with _ | step <;> rfl)
  exact (congrArg (MonadicStream.unfoldOption · state count) (funext fun _ ↦ h _)).trans
    (MonadicStream.unfoldOption_map _ f state count)

/-- Projecting the two fields of a step leaves the step of the unfold fixed. -/
private theorem behavior_eq_corec {Output : Type u} (coalgebra : SequenceCoalgebra Output)
    (state : coalgebra.V) : coalgebra.behavior state = Stream'.Seq.corec coalgebra.str state := by
  unfold SequenceCoalgebra.behavior
  congr 1
  funext current
  exact Option.map_id'

/-- Equality of mapped finite observations determines a mapped sequence. -/
private theorem eq_map_of_take {α β : Type u} (s : Stream'.Seq α) (t : Stream'.Seq β)
    (f : β → α) (h : ∀ n, s.take n = (t.take n).map f) : s = t.map f := by
  apply Stream'.Seq.ext
  intro n
  have observed := congrArg (·[n]?) (h (n + 1))
  simpa only [List.getElem?_map, Stream'.Seq.getElem?_take, Nat.lt_succ_self, ite_true,
    Stream'.Seq.map_get?] using observed

/-- The behavior of a sequence coalgebra at a state ends where the coalgebra gives nothing from the
state, and otherwise opens with the output that the coalgebra gives and goes on with the behavior at
the next state.

{cite "jacobs2017introduction"}[Proposition 1.2.1] -/
theorem behavior_destruct {Output : Type u}
    (coalgebra : SequenceCoalgebra Output) (state : coalgebra.V) :
    (coalgebra.behavior state).destruct =
      Stream'.Seq.omap coalgebra.behavior (coalgebra.str state) :=
  by
    rw [show coalgebra.behavior = Stream'.Seq.corec coalgebra.str from
      funext (behavior_eq_corec coalgebra)]
    exact Stream'.Seq.corec_eq _ _

/-- The behavior of a sequence coalgebra at a state ends where the coalgebra gives nothing, and
otherwise opens with the output that the coalgebra gives and goes on with the behavior at the next
state.

{cite "jacobs2017introduction"}[Proposition 1.2.1] -/
theorem behavior_eq {Output : Type u} (coalgebra : SequenceCoalgebra Output)
    (state : coalgebra.V) :
    let step : Option (Output × coalgebra.V) := coalgebra.str state
    coalgebra.behavior state =
      (step.map fun step ↦ Stream'.Seq.cons step.1 (coalgebra.behavior step.2)).getD
        Stream'.Seq.nil := by
  intro step
  have h := coalgebra.behavior_destruct state
  rcases hs : (coalgebra.str state : Option (Output × coalgebra.V)) with _ | ⟨output, next⟩
  · rw [hs] at h
    simp only [step, hs]
    exact Stream'.Seq.destruct_eq_none h
  · rw [hs] at h
    simp only [step, hs]
    exact Stream'.Seq.destruct_eq_cons h

/-- The steps of a sequence coalgebra at a state end where the coalgebra gives nothing, and
otherwise open with the step that the coalgebra takes and go on with the steps from the next
state. -/
theorem steps_eq {Output : Type u} (coalgebra : SequenceCoalgebra Output)
    (state : coalgebra.V) :
    let step : Option (Output × coalgebra.V) := coalgebra.str state
    coalgebra.steps state =
      (step.map fun step ↦ Stream'.Seq.cons step (coalgebra.steps step.2)).getD
        Stream'.Seq.nil := by
  intro step
  have h := Stream'.Seq.corec_eq (fun current ↦
    let step : Option (Output × coalgebra.V) := coalgebra.str current
    step.map fun step ↦ (step, step.2)) state
  rcases hs : (coalgebra.str state : Option (Output × coalgebra.V)) with _ | ⟨output, next⟩
  · simp only [hs, Stream'.Seq.omap] at h
    simp only [step, hs]
    exact Stream'.Seq.destruct_eq_none h
  · simp only [hs, Stream'.Seq.omap] at h
    simp only [step, hs]
    exact Stream'.Seq.destruct_eq_cons h

/-- The behavior of a sequence coalgebra at a state is the sequence of the outputs of its steps. -/
theorem behavior_eq_map_steps {Output : Type u}
    (coalgebra : SequenceCoalgebra Output) (state : coalgebra.V) :
    coalgebra.behavior state = (coalgebra.steps state).map Prod.fst :=
  eq_map_of_take _ _ _ fun n ↦
    ((behaviorM_take coalgebra state n).symm.trans
      (behaviorM_eq_map_stepsM coalgebra state n)).trans
      (congrArg (List.map Prod.fst) (stepsM_take coalgebra state n))

/-- The behavior of the coalgebra that maps every output of a sequence coalgebra maps every output
of the behavior of the coalgebra. -/
theorem behavior_mapOutput {Output MappedOutput : Type u}
    (coalgebra : SequenceCoalgebra Output) (f : (output : Output) → MappedOutput)
    (state : coalgebra.V) :
    (coalgebra.mapOutput f).behavior state = (coalgebra.behavior state).map f :=
  eq_map_of_take _ _ _ fun n ↦ by
    rw [← behaviorM_take (coalgebra.mapOutput f) state n, ← behaviorM_take]
    exact behaviorM_mapOutput coalgebra f state n

end SequenceCoalgebra

end Falkara.Simulation

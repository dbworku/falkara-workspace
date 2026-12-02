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

import Citation.Counterpart
import Falkara.References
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

open Falkara.References

universe u

/-- A sequence coalgebra, which gives from every state either nothing or an output and the next
state in a monad.

{cite "jacobs2017introduction"}[Section 2.2.1] -/
@[counterpart Jacobs.introductionToCoalgebra "Section 2.2.1"]
abbrev SequenceCoalgebra (Output : Type u) (m : Type u → Type u := Id) [Monad m]
    [LawfulMonad m] :=
  CategoryTheory.Endofunctor.Coalgebra
    (Functor.comp (Functor.comp (binaryProductFunctor.obj Output)
      (CategoryTheory.ofTypeFunctor Option)) (CategoryTheory.ofTypeFunctor m))

/-- The behavior of a sequence coalgebra, which gives from every state the sequence of the outputs
that the coalgebra gives from the state on until it gives nothing.

{cite "jacobs2017introduction"}[Definition 2.3.1] -/
@[counterpart Jacobs.introductionToCoalgebra "Definition 2.3.1"]
def SequenceCoalgebra.behavior {Output : Type u} (coalgebra : SequenceCoalgebra Output)
    (state : coalgebra.V) : Stream'.Seq Output :=
  Stream'.Seq.corec coalgebra.str state

/-- The steps of a sequence coalgebra, which gives from every state the sequence of the steps that
the coalgebra takes from the state on until it gives nothing, each an output with the next state,
the behavior of the coalgebra whose output is the whole step.

{cite "jacobs2017introduction"}[generalizes Definition 2.3.1] -/
@[counterpart Jacobs.introductionToCoalgebra "generalizes Definition 2.3.1"]
def SequenceCoalgebra.steps {Output : Type u} (coalgebra : SequenceCoalgebra Output)
    (state : coalgebra.V) : Stream'.Seq ((binaryProductFunctor.obj Output).obj coalgebra.V) :=
  Stream'.Seq.corec (fun current ↦
    let step : Option (Output × coalgebra.V) := coalgebra.str current
    step.map fun step ↦ (step, step.2)) state

/-- The coalgebra that maps every output of a sequence coalgebra by a function, upon the state space
of the coalgebra.

{name}`CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans` -/
@[counterpart Mathlib.library CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans]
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
@[counterpart Jacobs.introductionToCoalgebra "generalizes Definition 2.3.1"]
def SequenceCoalgebra.behaviorM {Output : Type u} {m : Type u → Type u} [Monad m] [LawfulMonad m]
    (coalgebra : SequenceCoalgebra Output m) (state : coalgebra.V) : MonadicStream m Output :=
  MonadicStream.unfoldOption (fun current ↦
    (fun (step : Option (Output × coalgebra.V)) ↦ step.map fun step ↦ (step.1, step.2)) <$>
      (coalgebra.str current : m (Option (Output × coalgebra.V)))) state

/-- The steps of a sequence coalgebra in a monad, which gives from every state the stream in the
monad of the steps that the coalgebra takes from the state on until it gives nothing, each an
output with the next state.

{cite "jacobs2017introduction"}[generalizes Definition 2.3.1] -/
@[counterpart Jacobs.introductionToCoalgebra "generalizes Definition 2.3.1"]
def SequenceCoalgebra.stepsM {Output : Type u} {m : Type u → Type u} [Monad m] [LawfulMonad m]
    (coalgebra : SequenceCoalgebra Output m) (state : coalgebra.V) :
    MonadicStream m ((binaryProductFunctor.obj Output).obj coalgebra.V) :=
  MonadicStream.unfoldOption (fun current ↦
    (fun (step : Option (Output × coalgebra.V)) ↦ step.map fun step ↦ (step, step.2)) <$>
      (coalgebra.str current : m (Option (Output × coalgebra.V)))) state

/-- The sequence that a step gives, with every output mapped by a function, is the sequence that the
step gives with the function applied to every output it gives. -/
private theorem map_corec {Output MappedOutput State : Type u}
    (step : State → Option (Output × State)) (f : Output → MappedOutput) (state : State) :
    Stream'.Seq.map f (Stream'.Seq.corec step state) =
      Stream'.Seq.corec (fun current ↦ (step current).map fun some ↦ (f some.1, some.2)) state := by
  refine Stream'.Seq.eq_of_bisim (fun first second ↦ ∃ current,
    first = Stream'.Seq.map f (Stream'.Seq.corec step current) ∧
      second = Stream'.Seq.corec (fun current ↦ (step current).map fun some ↦ (f some.1, some.2))
        current) ?_ ⟨state, rfl, rfl⟩
  rintro _ _ ⟨current, rfl, rfl⟩
  have original := Stream'.Seq.corec_eq step current
  have mapped := Stream'.Seq.corec_eq
    (fun current ↦ (step current).map fun some ↦ (f some.1, some.2)) current
  rcases h : step current with _ | ⟨output, next⟩
  · simp only [h, Option.map_none, Stream'.Seq.omap] at original mapped
    rw [Stream'.Seq.destruct_eq_none original, Stream'.Seq.destruct_eq_none mapped,
      Stream'.Seq.map_nil]
    exact trivial
  · simp only [h, Option.map_some, Stream'.Seq.omap] at original mapped
    rw [Stream'.Seq.destruct_eq_cons original, Stream'.Seq.destruct_eq_cons mapped,
      Stream'.Seq.map_cons]
    simp only [Stream'.Seq.destruct_cons, Stream'.Seq.BisimO]
    exact ⟨trivial, next, rfl, rfl⟩

namespace SequenceCoalgebra

/-- The coalgebra that maps every output of a sequence coalgebra by a function is the image of the
coalgebra under the functor of coalgebras of the natural transformation that maps every output by
the function.

{name}`CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans` -/
@[counterpart Mathlib.library CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans]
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
    coalgebra.behaviorM state count = (coalgebra.behavior state).take count := by
  rw [SequenceCoalgebra.behaviorM, MonadicStream.unfoldOption_id]
  -- The step maps every pair to the pair of its components, the pair itself.
  congr 2
  funext current
  exact Option.map_id'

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

/-- The behavior of a sequence coalgebra at a state ends where the coalgebra gives nothing from the
state, and otherwise opens with the output that the coalgebra gives and goes on with the behavior at
the next state.

{cite "jacobs2017introduction"}[Proposition 1.2.1] -/
@[counterpart Jacobs.introductionToCoalgebra "Proposition 1.2.1"]
theorem behavior_destruct {Output : Type u}
    (coalgebra : SequenceCoalgebra Output) (state : coalgebra.V) :
    (coalgebra.behavior state).destruct =
      Stream'.Seq.omap coalgebra.behavior (coalgebra.str state) :=
  Stream'.Seq.corec_eq _ _

/-- The behavior of a sequence coalgebra at a state ends where the coalgebra gives nothing, and
otherwise opens with the output that the coalgebra gives and goes on with the behavior at the next
state.

{cite "jacobs2017introduction"}[Proposition 1.2.1] -/
@[counterpart Jacobs.introductionToCoalgebra "Proposition 1.2.1"]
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
    coalgebra.behavior state = (coalgebra.steps state).map Prod.fst := by
  refine Stream'.Seq.eq_of_bisim
    (fun first second ↦ ∃ current, first = coalgebra.behavior current ∧
      second = (coalgebra.steps current).map Prod.fst) ?_ ⟨state, rfl, rfl⟩
  rintro _ _ ⟨current, rfl, rfl⟩
  have behavior := Stream'.Seq.corec_eq coalgebra.str current
  have steps := Stream'.Seq.corec_eq
    (fun current ↦ (coalgebra.str current : Option (Output × coalgebra.V)).map
      fun step ↦ (step, step.2)) current
  rcases h : (coalgebra.str current : Option (Output × coalgebra.V)) with _ | ⟨output, next⟩
  · simp only [h, Option.map_none, Stream'.Seq.omap] at behavior steps
    rw [SequenceCoalgebra.behavior, SequenceCoalgebra.steps, Stream'.Seq.destruct_eq_none behavior,
      Stream'.Seq.destruct_eq_none steps]
    -- The steps take their elements as objects of the functor, which `map_nil` reaches only by
    -- unfolding them into products.
    erw [Stream'.Seq.map_nil]
    exact trivial
  · simp only [h, Stream'.Seq.omap] at behavior steps
    simp only [SequenceCoalgebra.behavior, SequenceCoalgebra.steps,
      Stream'.Seq.destruct_eq_cons behavior, Stream'.Seq.destruct_eq_cons steps,
      Stream'.Seq.destruct_cons, Stream'.Seq.BisimO]
    exact ⟨rfl, next, rfl, rfl⟩

/-- The behavior of the coalgebra that maps every output of a sequence coalgebra maps every output
of the behavior of the coalgebra. -/
theorem behavior_mapOutput {Output MappedOutput : Type u}
    (coalgebra : SequenceCoalgebra Output) (f : (output : Output) → MappedOutput)
    (state : coalgebra.V) :
    (coalgebra.mapOutput f).behavior state = (coalgebra.behavior state).map f :=
  (map_corec (fun current ↦ (coalgebra.str current : Option (Output × coalgebra.V))) f state).symm

end SequenceCoalgebra

end Falkara.Simulation

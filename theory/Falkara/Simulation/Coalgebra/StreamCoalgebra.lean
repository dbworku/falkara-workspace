/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Simulation.Coalgebra.MealyMachine

import Citation.Counterpart
import Falkara.References

/-!
# Stream Coalgebra

The module defines the stream coalgebras, the coalgebras of the functor of binary products with a
type of outputs, their behavior, the map into the streams of outputs, the final coalgebra of the
functor, their steps, which keep the next state beside every output, the coalgebra that maps every
output, and the Mealy machine that a coalgebra runs as, which takes inputs that carry nothing.

## Implementation Notes

The product takes the output before the state, as
{name}`CategoryTheory.Limits.Types.binaryProductFunctor` of Mathlib and the head and the tail of a
stream in Jacobs take it, whereas the corollary that names the stream coalgebras takes the state
first. The two products are isomorphic.

The coalgebra gives its step in a lawful monad, the identity monad {name}`Id` unless a monad is
given, as a coalgebra of the functor composed with the functor of the monad, so that a step may
take an effect. The coalgebras in the identity monad are those of the corollary. The coalgebra that
maps every output and the Mealy machine of a coalgebra are stated for every lawful monad, and the
behavior and the steps in a monad, {lit}`behaviorM` and {lit}`stepsM`, are the unfold of the step in
the monad, a stream in the monad by its prefixes, which in the identity monad are the prefixes of
the behavior and of the steps. Their laws hold in every lawful monad as well.

The behavior takes its name from the behavior map of Jacobs, which some works call an unfold, and
its stream from {name}`Stream'.corec'` of Mathlib, whose step gives the output and the next state
together, as the coalgebra structure does.

The Mealy machine of a coalgebra takes inputs of the type with one value, so that a coalgebra
composes with a machine as the module {lit}`MealyMachine` composes machines.
-/

@[expose] public section

namespace Falkara.Simulation

open Falkara.References

universe u

/-- A stream coalgebra, which gives from every state an output and the next state in a monad.

{cite "jacobs2017introduction"}[Corollary 2.3.6.1] -/
@[counterpart Jacobs.introductionToCoalgebra "Corollary 2.3.6.1"]
abbrev StreamCoalgebra (Output : Type u) (m : Type u → Type u := Id) [Monad m] [LawfulMonad m] :=
  CategoryTheory.Endofunctor.Coalgebra
    (Functor.comp (binaryProductFunctor.obj Output) (CategoryTheory.ofTypeFunctor m))

/-- The behavior of a stream coalgebra, which gives from every state the stream of the outputs that
the coalgebra gives from the state on.

{cite "jacobs2017introduction"}[Definition 2.3.1] -/
@[counterpart Jacobs.introductionToCoalgebra "Definition 2.3.1"]
def StreamCoalgebra.behavior {Output : Type u} (coalgebra : StreamCoalgebra Output)
    (state : coalgebra.V) : Stream' Output :=
  Stream'.corec' coalgebra.str state

/-- The steps of a stream coalgebra, which gives from every state the stream of the steps that the
coalgebra takes from the state on, each an output with the next state, the behavior of the
coalgebra whose output is the whole step.

{cite "jacobs2017introduction"}[generalizes Definition 2.3.1] -/
@[counterpart Jacobs.introductionToCoalgebra "generalizes Definition 2.3.1"]
def StreamCoalgebra.steps {Output : Type u} (coalgebra : StreamCoalgebra Output)
    (state : coalgebra.V) : Stream' ((binaryProductFunctor.obj Output).obj coalgebra.V) :=
  Stream'.corec' (fun current ↦
    let step : Output × coalgebra.V := coalgebra.str current
    (step, step.2)) state

/-- The coalgebra that maps every output of a stream coalgebra by a function, upon the state space
of the coalgebra.

{name}`CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans` -/
@[counterpart Mathlib.library CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans]
def StreamCoalgebra.mapOutput {Output MappedOutput : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (coalgebra : StreamCoalgebra Output m)
    (f : (output : Output) → MappedOutput) : StreamCoalgebra MappedOutput m where
  V := coalgebra.V
  str := TypeCat.ofHom fun state ↦
    ((fun (step : Output × coalgebra.V) ↦ (f step.1, step.2)) <$>
      (coalgebra.str state : m (Output × coalgebra.V)) : m (MappedOutput × coalgebra.V))

/-- The Mealy machine that a stream coalgebra runs as, which takes inputs that carry nothing and
gives upon every one of them the step of the coalgebra, upon the state space of the coalgebra.

{name}`CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans` -/
@[counterpart Mathlib.library CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans]
def StreamCoalgebra.toMealyMachine {Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (coalgebra : StreamCoalgebra Output m) : MealyMachine PUnit Output m where
  V := coalgebra.V
  str := TypeCat.ofHom fun state ↦
    (TypeCat.ofHom fun _ ↦ (coalgebra.str state : m (Output × coalgebra.V)) :
      PUnit ⟶ m (Output × coalgebra.V))

/-- The behavior of a stream coalgebra in a monad, which gives from every state the stream in the
monad of the outputs that the coalgebra gives from the state on.

{cite "jacobs2017introduction"}[generalizes Definition 2.3.1] -/
@[counterpart Jacobs.introductionToCoalgebra "generalizes Definition 2.3.1"]
def StreamCoalgebra.behaviorM {Output : Type u} {m : Type u → Type u} [Monad m] [LawfulMonad m]
    (coalgebra : StreamCoalgebra Output m) (state : coalgebra.V) : MonadicStream m Output :=
  MonadicStream.unfold (fun current ↦
    (fun (step : Output × coalgebra.V) ↦ (step.1, step.2)) <$>
      (coalgebra.str current : m (Output × coalgebra.V))) state

/-- The steps of a stream coalgebra in a monad, which gives from every state the stream in the monad
of the steps that the coalgebra takes from the state on, each an output with the next state.

{cite "jacobs2017introduction"}[generalizes Definition 2.3.1] -/
@[counterpart Jacobs.introductionToCoalgebra "generalizes Definition 2.3.1"]
def StreamCoalgebra.stepsM {Output : Type u} {m : Type u → Type u} [Monad m] [LawfulMonad m]
    (coalgebra : StreamCoalgebra Output m) (state : coalgebra.V) :
    MonadicStream m ((binaryProductFunctor.obj Output).obj coalgebra.V) :=
  MonadicStream.unfold (fun current ↦
    (fun (step : Output × coalgebra.V) ↦ (step, step.2)) <$>
      (coalgebra.str current : m (Output × coalgebra.V))) state

namespace StreamCoalgebra

/-- The coalgebra that maps every output of a stream coalgebra by a function is the image of the
coalgebra under the functor of coalgebras of the natural transformation that maps every output by
the function.

{name}`CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans` -/
@[counterpart Mathlib.library CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans]
theorem mapOutput_eq_functorOfNatTrans_obj {Output MappedOutput : Type u} {m : Type u → Type u}
    [Monad m] [LawfulMonad m] (coalgebra : StreamCoalgebra Output m)
    (f : (output : Output) → MappedOutput) :
    coalgebra.mapOutput f = (CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans
      (CategoryTheory.Functor.whiskerRight (binaryProductFunctor.map (TypeCat.ofHom f))
        (CategoryTheory.ofTypeFunctor m))).obj coalgebra :=
  rfl

/-- The Mealy machine of a stream coalgebra is the image of the coalgebra under the functor of
coalgebras of the natural transformation into the functions from the type with one value.

{name}`CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans` -/
@[counterpart Mathlib.library CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans]
theorem toMealyMachine_eq_functorOfNatTrans_obj {Output : Type u} {m : Type u → Type u}
    [Monad m] [LawfulMonad m] (coalgebra : StreamCoalgebra Output m) :
    coalgebra.toMealyMachine = (CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans
      (CategoryTheory.CategoryStruct.comp (CategoryTheory.Functor.rightUnitor _).inv
        (CategoryTheory.Functor.whiskerLeft _ CategoryTheory.Coyoneda.punitIso.inv))).obj
      coalgebra :=
  rfl

/-- In the identity monad, every prefix of the behavior of a stream coalgebra in a monad is the
prefix of its behavior. -/
theorem behaviorM_take {Output : Type u} (coalgebra : StreamCoalgebra Output)
    (state : coalgebra.V) (count : ℕ) :
    coalgebra.behaviorM state count = (coalgebra.behavior state).take count :=
  MonadicStream.unfold_id _ _ _

/-- In the identity monad, every prefix of the steps of a stream coalgebra in a monad is the prefix
of its steps. -/
theorem stepsM_take {Output : Type u} (coalgebra : StreamCoalgebra Output)
    (state : coalgebra.V) (count : ℕ) :
    coalgebra.stepsM state count = (coalgebra.steps state).take count :=
  MonadicStream.unfold_id _ _ _

/-- In every lawful monad, the behavior of a stream coalgebra is the stream of the outputs of its
steps. -/
theorem behaviorM_eq_map_stepsM {Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (coalgebra : StreamCoalgebra Output m) (state : coalgebra.V) (count : ℕ) :
    coalgebra.behaviorM state count =
      MonadicStream.map (fun (step : Output × coalgebra.V) ↦ step.1) (coalgebra.stepsM state)
        count := by
  -- The two maps meet on the computation of the pair, which the step of the coalgebra is.
  have h (step : m (Output × coalgebra.V)) :
      (fun (step : Output × coalgebra.V) ↦ (step.1, step.2)) <$> step =
      (fun (result : (Output × coalgebra.V) × coalgebra.V) ↦ (result.1.1, result.2)) <$>
        (fun (step : Output × coalgebra.V) ↦ (step, step.2)) <$> step := by
    rw [Functor.map_map]
  exact (congrArg (MonadicStream.unfold · state count) (funext fun _ ↦ h _)).trans
    (MonadicStream.unfold_map _ _ state count)

/-- In every lawful monad, the behavior of the coalgebra that maps every output of a stream
coalgebra maps every output of the behavior of the coalgebra. -/
theorem behaviorM_mapOutput {Output MappedOutput : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (coalgebra : StreamCoalgebra Output m)
    (f : (output : Output) → MappedOutput) (state : coalgebra.V) (count : ℕ) :
    (coalgebra.mapOutput f).behaviorM state count =
      MonadicStream.map f (coalgebra.behaviorM state) count := by
  -- The two maps meet on the computation of the pair, which the step of the coalgebra is.
  have h (step : m (Output × coalgebra.V)) :
      (fun (step : MappedOutput × coalgebra.V) ↦ (step.1, step.2)) <$>
        (fun (step : Output × coalgebra.V) ↦ (f step.1, step.2)) <$> step =
      (fun (result : Output × coalgebra.V) ↦ (f result.1, result.2)) <$>
        (fun (step : Output × coalgebra.V) ↦ (step.1, step.2)) <$> step := by
    rw [Functor.map_map, Functor.map_map]
  exact (congrArg (MonadicStream.unfold · state count) (funext fun _ ↦ h _)).trans
    (MonadicStream.unfold_map _ f state count)

/-- In every lawful monad, the Mealy machine of a stream coalgebra behaves upon any inputs as the
coalgebra. -/
theorem behaviorM_toMealyMachine {Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (coalgebra : StreamCoalgebra Output m) (state : coalgebra.V)
    (inputs : Stream' PUnit) (count : ℕ) :
    coalgebra.toMealyMachine.behaviorM state inputs count = coalgebra.behaviorM state count :=
  MonadicStream.mapAccum_eq_unfold (fun current ↦
    (fun (step : Output × coalgebra.V) ↦ (step.1, step.2)) <$>
      (coalgebra.str current : m (Output × coalgebra.V))) state inputs count

/-- The behavior of a stream coalgebra at a state opens with the output that the coalgebra gives
from the state and goes on with the behavior at the next state.

{cite "jacobs2017introduction"}[Corollary 2.3.6.1] -/
@[counterpart Jacobs.introductionToCoalgebra "Corollary 2.3.6.1"]
theorem behavior_eq {Output : Type u} (coalgebra : StreamCoalgebra Output)
    (state : coalgebra.V) :
    coalgebra.behavior state =
      Stream'.cons (coalgebra.str state).1 (coalgebra.behavior (coalgebra.str state).2) :=
  Stream'.corec'_eq _ _

/-- The steps of a stream coalgebra at a state open with the step that the coalgebra takes from the
state and go on with the steps from the next state. -/
theorem steps_eq {Output : Type u} (coalgebra : StreamCoalgebra Output) (state : coalgebra.V) :
    coalgebra.steps state =
      Stream'.cons (coalgebra.str state) (coalgebra.steps (coalgebra.str state).2) :=
  Stream'.corec'_eq _ _

/-- The behavior of a stream coalgebra at a state is the stream of the outputs of its steps. -/
theorem behavior_eq_map_steps {Output : Type u}
    (coalgebra : StreamCoalgebra Output) (state : coalgebra.V) :
    coalgebra.behavior state = (coalgebra.steps state).map Prod.fst := by
  simp only [StreamCoalgebra.behavior, StreamCoalgebra.steps, Stream'.corec', Stream'.corec_def]
  rfl

/-- The behavior of the coalgebra that maps every output of a stream coalgebra maps every output of
the behavior of the coalgebra. -/
theorem behavior_mapOutput {Output MappedOutput : Type u}
    (coalgebra : StreamCoalgebra Output) (f : (output : Output) → MappedOutput)
    (state : coalgebra.V) :
    (coalgebra.mapOutput f).behavior state = (coalgebra.behavior state).map f := by
  refine Stream'.eq_of_bisim (fun first second ↦ ∃ current,
    first = (coalgebra.mapOutput f).behavior current ∧
      second = (coalgebra.behavior current).map f) ?_ ⟨state, rfl, rfl⟩
  rintro _ _ ⟨current, rfl, rfl⟩
  refine ⟨rfl, _, congrArg Stream'.tail (StreamCoalgebra.behavior_eq _ _), ?_⟩
  -- The state of the mapped coalgebra is one of the coalgebra, which a rewrite finds by unfolding.
  erw [StreamCoalgebra.behavior_eq coalgebra current, Stream'.map_cons]
  rfl

/-- The Mealy machine of a stream coalgebra behaves upon any inputs as the coalgebra. -/
theorem behavior_toMealyMachine {Output : Type u}
    (coalgebra : StreamCoalgebra Output) (state : coalgebra.V) (inputs : Stream' PUnit) :
    coalgebra.toMealyMachine.behavior state inputs = coalgebra.behavior state := by
  refine Stream'.eq_of_bisim (fun first second ↦ ∃ current rest,
    first = coalgebra.toMealyMachine.behavior current rest ∧
      second = coalgebra.behavior current) ?_ ⟨state, inputs, rfl, rfl⟩
  rintro _ _ ⟨current, rest, rfl, rfl⟩
  refine ⟨rfl, _, rest.tail, congrArg Stream'.tail (MealyMachine.behavior_eq _ _ _), ?_⟩
  -- The state of the machine is one of the coalgebra, which a rewrite finds by unfolding.
  erw [StreamCoalgebra.behavior_eq coalgebra current]
  rfl

end StreamCoalgebra

end Falkara.Simulation

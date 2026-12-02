/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Simulation.Coalgebra.SequenceCoalgebra
public import Falkara.Simulation.Functor.BinaryCoproductFunctor
public import Falkara.Simulation.MonadicResumption

import Citation.Counterpart
import Falkara.References

/-!
# Resumption Coalgebra

The module defines the resumption coalgebras, the coalgebras of the binary coproducts of a type of
results with the binary products of a type of outputs, which give from every state either a result
or an output and the next state, the sequence coalgebra that a resumption coalgebra runs as once it
leaves its result out, their behavior and their steps, which the sequence coalgebra gives, and
their channel, the resumption of the outputs and of the result. The outputs of the channel are the
behavior, and so they are in every lawful monad.

## Implementation Notes

Jacobs gives the functor no name. The coalgebra cites the section of the sequence coalgebras, whose
functor $`1 + (A \times X)` is the case of the type with one value as the type of results, as
Section 2.2.2 replaces that type by another type $`B` only for trees, whose behavior trees end in
values of $`B`. The module names the coalgebras after the resumptions, {lit}`Resumption`, the final
coalgebras of the functors $`X \mapsto B + F X`, of which the functor of the binary products with
the outputs gives the finite and the infinite sequences of outputs that end in a result where
they end.

The channel is the map into the final coalgebra of the functor, the resumptions. The behavior and
the steps leave the result out, as most users take the outputs alone, and are those of the sequence
coalgebra that the transformation of the coproducts into the options gives, which keeps every value
that goes on and forgets every result.

The coalgebra gives its step in a lawful monad, the identity monad {name}`Id` unless a monad is
given, as {lit}`StreamCoalgebra` does, so that a step may take an effect. The sequence coalgebra
that a coalgebra runs as is stated for every lawful monad, and so are the behavior and the steps in
a monad, {lit}`behaviorM` and {lit}`stepsM`, those of the sequence coalgebra, and the channel in a
monad, {lit}`channelM`, a resumption in the monad.
-/

@[expose] public section

namespace Falkara.Simulation

open Falkara.References

universe u

/-- A resumption coalgebra, which gives from every state either a result or an output and the next
state in a monad.

{cite "jacobs2017introduction"}[Section 2.2.1] -/
@[counterpart Jacobs.introductionToCoalgebra "Section 2.2.1"]
abbrev ResumptionCoalgebra (Output Done : Type u) (m : Type u → Type u := Id) [Monad m]
    [LawfulMonad m] :=
  CategoryTheory.Endofunctor.Coalgebra
    (Functor.comp (Functor.comp (binaryProductFunctor.obj Output) (binaryCoproductFunctor Done))
      (CategoryTheory.ofTypeFunctor m))

/-- The sequence coalgebra that a resumption coalgebra runs as without its result, which gives
nothing where the resumption coalgebra gives a result, upon the state space of the coalgebra.

{name}`CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans` -/
@[counterpart Mathlib.library CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans]
def ResumptionCoalgebra.toSequenceCoalgebra {Output Done : Type u} {m : Type u → Type u}
    [Monad m] [LawfulMonad m] (coalgebra : ResumptionCoalgebra Output Done m) :
    SequenceCoalgebra Output m where
  V := coalgebra.V
  str := TypeCat.ofHom fun state ↦
    ((fun (step : Done ⊕ (Output × coalgebra.V)) ↦ step.getRight?) <$>
      (coalgebra.str state : m (Done ⊕ (Output × coalgebra.V))) :
      m (Option (Output × coalgebra.V)))

/-- The behavior of a resumption coalgebra, which gives from every state the sequence of the outputs
that the coalgebra gives from the state on until it gives a result.

{cite "jacobs2017introduction"}[Definition 2.3.1] -/
@[counterpart Jacobs.introductionToCoalgebra "Definition 2.3.1"]
def ResumptionCoalgebra.behavior {Output Done : Type u}
    (coalgebra : ResumptionCoalgebra Output Done) (state : coalgebra.V) : Stream'.Seq Output :=
  coalgebra.toSequenceCoalgebra.behavior state

/-- The steps of a resumption coalgebra, which gives from every state the sequence of the steps that
the coalgebra takes from the state on until it gives a result, each an output with the next state.

{cite "jacobs2017introduction"}[generalizes Definition 2.3.1] -/
@[counterpart Jacobs.introductionToCoalgebra "generalizes Definition 2.3.1"]
def ResumptionCoalgebra.steps {Output Done : Type u}
    (coalgebra : ResumptionCoalgebra Output Done) (state : coalgebra.V) :
    Stream'.Seq ((binaryProductFunctor.obj Output).obj coalgebra.V) :=
  coalgebra.toSequenceCoalgebra.steps state

/-- The behavior of a resumption coalgebra in a monad, which gives from every state the stream in
the monad of the outputs that the coalgebra gives from the state on until it gives a result.

{cite "jacobs2017introduction"}[generalizes Definition 2.3.1] -/
@[counterpart Jacobs.introductionToCoalgebra "generalizes Definition 2.3.1"]
def ResumptionCoalgebra.behaviorM {Output Done : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (coalgebra : ResumptionCoalgebra Output Done m) (state : coalgebra.V) :
    MonadicStream m Output :=
  coalgebra.toSequenceCoalgebra.behaviorM state

/-- The steps of a resumption coalgebra in a monad, which gives from every state the stream in the
monad of the steps that the coalgebra takes from the state on until it gives a result, each an
output with the next state.

{cite "jacobs2017introduction"}[generalizes Definition 2.3.1] -/
@[counterpart Jacobs.introductionToCoalgebra "generalizes Definition 2.3.1"]
def ResumptionCoalgebra.stepsM {Output Done : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (coalgebra : ResumptionCoalgebra Output Done m) (state : coalgebra.V) :
    MonadicStream m ((binaryProductFunctor.obj Output).obj coalgebra.V) :=
  coalgebra.toSequenceCoalgebra.stepsM state

/-- The channel of a resumption coalgebra, which gives from every state the resumption of the
outputs that the coalgebra gives from the state on and of the result that it gives at last.

{cite "jacobs2017introduction"}[Definition 2.3.1] -/
@[counterpart Jacobs.introductionToCoalgebra "Definition 2.3.1"]
def ResumptionCoalgebra.channel {Output Done : Type u}
    (coalgebra : ResumptionCoalgebra Output Done) (state : coalgebra.V) : Resumption Output Done :=
  Resumption.corec (fun current ↦
    (fun (step : Output × coalgebra.V) ↦ (step.1, step.2)) <$>
      (coalgebra.str current : Done ⊕ (Output × coalgebra.V))) state

/-- The channel of a resumption coalgebra in a monad, which gives from every state the resumption in
the monad of the outputs that the coalgebra gives from the state on and of the result that it gives
at last.

{cite "jacobs2017introduction"}[generalizes Definition 2.3.1] -/
@[counterpart Jacobs.introductionToCoalgebra "generalizes Definition 2.3.1"]
def ResumptionCoalgebra.channelM {Output Done : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (coalgebra : ResumptionCoalgebra Output Done m) (state : coalgebra.V) :
    MonadicResumption m Output Done :=
  MonadicResumption.unfold (fun current ↦
    (fun (step : Done ⊕ (Output × coalgebra.V)) ↦
      (fun (step : Output × coalgebra.V) ↦ (step.1, step.2)) <$> step) <$>
      (coalgebra.str current : m (Done ⊕ (Output × coalgebra.V)))) state

namespace ResumptionCoalgebra

/-- The sequence coalgebra of a resumption coalgebra is the image of the coalgebra under the functor
of coalgebras of the natural transformation that gives nothing in place of a result.

{name}`CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans` -/
@[counterpart Mathlib.library CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans]
theorem toSequenceCoalgebra_eq_functorOfNatTrans_obj {Output Done : Type u}
    {m : Type u → Type u} [Monad m] [LawfulMonad m]
    (coalgebra : ResumptionCoalgebra Output Done m) :
    coalgebra.toSequenceCoalgebra = (CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans
      (CategoryTheory.Functor.whiskerRight
        (CategoryTheory.Functor.whiskerLeft (binaryProductFunctor.obj Output)
          { app := fun _ ↦ TypeCat.ofHom Sum.getRight?
            naturality := fun _ _ _ ↦ by
              ext step
              rcases step with result | next <;> rfl } :
          Functor.comp (binaryProductFunctor.obj Output) (binaryCoproductFunctor Done) ⟶
            Functor.comp (binaryProductFunctor.obj Output) (CategoryTheory.ofTypeFunctor Option))
        (CategoryTheory.ofTypeFunctor m))).obj coalgebra :=
  rfl

/-- In the identity monad, every prefix of the channel of a resumption coalgebra in a monad is the
prefix of its channel. -/
theorem channelM_take {Output Done : Type u} (coalgebra : ResumptionCoalgebra Output Done)
    (state : coalgebra.V) (count : ℕ) :
    coalgebra.channelM state count = (coalgebra.channel state).take count :=
  MonadicResumption.unfold_id _ _ _

/-- In every lawful monad, the outputs of the channel of a resumption coalgebra are its behavior. -/
theorem channelM_outputs {Output Done : Type u} {m : Type u → Type u} [Monad m] [LawfulMonad m]
    (coalgebra : ResumptionCoalgebra Output Done m) (state : coalgebra.V) (count : ℕ) :
    (coalgebra.channelM state).outputs count = coalgebra.behaviorM state count := by
  rw [channelM, MonadicResumption.outputs_unfold]
  simp only [behaviorM, SequenceCoalgebra.behaviorM, toSequenceCoalgebra]
  congr 1
  funext current
  -- The two maps meet on the computation of the sum, which the step of the coalgebra is.
  have h (step : m (Done ⊕ (Output × coalgebra.V))) :
      (fun (result : Done ⊕ (Output × coalgebra.V)) ↦ result.getRight?) <$>
        (fun (step : Done ⊕ (Output × coalgebra.V)) ↦
          (fun (step : Output × coalgebra.V) ↦ (step.1, step.2)) <$> step) <$> step =
      (fun (step : Option (Output × coalgebra.V)) ↦ step.map fun step ↦ (step.1, step.2)) <$>
        (fun (result : Done ⊕ (Output × coalgebra.V)) ↦ result.getRight?) <$> step := by
    rw [Functor.map_map, Functor.map_map]
    congr 1
    funext result
    rcases result with result | result <;> rfl
  exact h _

/-- In the identity monad, every prefix of the behavior of a resumption coalgebra in a monad is the
prefix of its behavior. -/
theorem behaviorM_take {Output Done : Type u} (coalgebra : ResumptionCoalgebra Output Done)
    (state : coalgebra.V) (count : ℕ) :
    coalgebra.behaviorM state count = (coalgebra.behavior state).take count :=
  coalgebra.toSequenceCoalgebra.behaviorM_take state count

/-- In the identity monad, every prefix of the steps of a resumption coalgebra in a monad is the
prefix of its steps. -/
theorem stepsM_take {Output Done : Type u} (coalgebra : ResumptionCoalgebra Output Done)
    (state : coalgebra.V) (count : ℕ) :
    coalgebra.stepsM state count = (coalgebra.steps state).take count :=
  coalgebra.toSequenceCoalgebra.stepsM_take state count

/-- The outputs of the channel of a resumption coalgebra are its behavior. -/
theorem channel_outputs {Output Done : Type u} (coalgebra : ResumptionCoalgebra Output Done)
    (state : coalgebra.V) :
    (coalgebra.channel state).outputs = coalgebra.behavior state := by
  rw [channel, Resumption.outputs_corec]
  simp only [behavior, SequenceCoalgebra.behavior, toSequenceCoalgebra]
  congr 1
  funext current
  -- The map of the pair of a step is the identity, which the right summand keeps.
  have h (step : Done ⊕ (Output × coalgebra.V)) :
      ((fun (step : Output × coalgebra.V) ↦ (step.1, step.2)) <$> step).getRight? =
        step.getRight? := by
    rcases step with result | result <;> rfl
  exact h _

/-- The behavior of a resumption coalgebra at a state is the sequence of the outputs of its steps.
-/
theorem behavior_eq_map_steps {Output Done : Type u}
    (coalgebra : ResumptionCoalgebra Output Done) (state : coalgebra.V) :
    coalgebra.behavior state = (coalgebra.steps state).map Prod.fst :=
  coalgebra.toSequenceCoalgebra.behavior_eq_map_steps state

end ResumptionCoalgebra

end Falkara.Simulation

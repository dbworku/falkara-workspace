/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.Data.PFunctor.Univariate.M
public import Mathlib.Data.Seq.Defs

import Citation.Counterpart
import Falkara.Linter
import Falkara.References

/-!
# Resumption

The module defines the resumptions, the finite or infinite sequences of outputs that end in a
result where they end, as the final coalgebra of the functor that gives either a result or an output
and a next state, the resumption that a step unfolds from a seed, its step, its prefix at a count
of steps, and its outputs, the sequence that forgets its result. The step of the resumption that a
step unfolds is the step that the step gives, and every map from the seeds whose step is so is that
unfold, which makes the resumptions the final coalgebra. The outputs of the resumption that a step
unfolds are the sequence that the step unfolds once it forgets its result.

## Implementation Notes

Jacobs proves that every finite Kripke polynomial functor has a final coalgebra and gives this one
no description of its own. Mathlib constructs the final coalgebra of every polynomial functor as
{name}`PFunctor.M`, whose shapes are here the results and the outputs, with no position at a result
and one at an output, and states no face of it that a step of the functor reaches, as it states
{name}`Stream'.Seq` for the sequences. The module states that face, the corecursor and the step of
the functor, on which the other modules rely, so that only the module names {name}`PFunctor.M`.

The result comes first in the sum, as the functor of the binary coproducts takes it, and the output
before the state, as the functor of the binary products takes it.

The outputs are the sequence of Mathlib, {name}`Stream'.Seq`, that the right summand of every step
gives as an option, {name}`Sum.getRight?`, which ends where the resumption ends and forgets its
result.
-/

@[expose] public section

namespace Falkara.Simulation

open Falkara.References

universe u

/-- The polynomial functor that gives either a result or an output and a next state.

{name}`PFunctor` -/
@[counterpart Mathlib.library PFunctor]
def resumptionFunctor (α β : Type u) : PFunctor.{u, u} :=
  ⟨β ⊕ α, fun shape ↦ Sum.elim (fun _ ↦ PEmpty) (fun _ ↦ PUnit) shape⟩

/-- A resumption, a finite or an infinite sequence of outputs that ends in a result where it ends:
the final coalgebra of the functor that gives either a result or an output and a next state.

{name}`PFunctor.M` -/
@[counterpart Mathlib.library PFunctor.M]
def Resumption (α β : Type u) : Type u :=
  PFunctor.M (resumptionFunctor α β)

namespace Resumption

variable {α β σ : Type u}

/-- The resumption of the outputs that a step gives from a seed on, each from the state that the
step before gives, which ends with the result that a step gives.

{name}`PFunctor.M.corec` -/
@[counterpart Mathlib.library PFunctor.M.corec]
def corec (step : σ → β ⊕ (α × σ)) (state : σ) : Resumption α β :=
  PFunctor.M.corec (fun current ↦
    match step current with
    | .inl result => (⟨.inl result, PEmpty.elim⟩ : resumptionFunctor α β σ)
    | .inr (output, next) => ⟨.inr output, fun _ ↦ next⟩) state

/-- The step of a resumption: its result, or its first output and the rest of it.

{name}`PFunctor.M.dest` -/
@[counterpart Mathlib.library PFunctor.M.dest]
def destruct (resumption : Resumption α β) : β ⊕ (α × Resumption α β) :=
  match PFunctor.M.dest resumption with
  | ⟨.inl result, _⟩ => .inl result
  | ⟨.inr output, rest⟩ => .inr (output, rest PUnit.unit)

/-- The prefix of a resumption at a count of steps: the first outputs, at most as many as the
count, and the result where the resumption reaches it within the count. -/
@[counterpart none "Mathlib states no prefix of a resumption as a list and a result",
  nolint sourced]
def take : ℕ → Resumption α β → List α × Option β
  | 0, _ => ([], none)
  | count + 1, resumption =>
    match resumption.destruct with
    | .inl result => ([], some result)
    | .inr (output, rest) => (take count rest).map (output :: ·) id

/-- The step of the resumption that a step unfolds is the step that the step gives at the seed, with
the resumption unfolded from the next state.

{name}`PFunctor.M.dest_corec` -/
@[counterpart Mathlib.library PFunctor.M.dest_corec]
theorem destruct_corec (step : σ → β ⊕ (α × σ)) (state : σ) :
    (corec step state).destruct =
      (fun (next : α × σ) ↦ (next.1, corec step next.2)) <$> step state := by
  unfold destruct corec
  rw [PFunctor.M.dest_corec]
  rcases step state with result | ⟨output, next⟩ <;> rfl

/-- Every map from the seeds whose step is the step that a step gives is the resumption that the
step unfolds.

{name}`PFunctor.M.corec_unique` -/
@[counterpart Mathlib.library PFunctor.M.corec_unique]
theorem corec_unique (step : σ → β ⊕ (α × σ)) (f : σ → Resumption α β)
    (h : ∀ state, (f state).destruct = (fun (next : α × σ) ↦ (next.1, f next.2)) <$> step state) :
    f = corec step := by
  refine PFunctor.M.corec_unique _ f fun state ↦ ?_
  have hs := h state
  unfold destruct at hs
  rcases hd : PFunctor.M.dest (f state) with ⟨shape, rest⟩
  rw [hd] at hs
  rcases shape with result | output <;> rcases hstep : step state with result' | ⟨output', next⟩ <;>
    rw [hstep] at hs
  · cases hs
    congr 1
    funext position
    exact position.elim
  · cases hs
  · cases hs
  · obtain ⟨rfl, hrest⟩ := Prod.mk.inj (Sum.inr.inj hs)
    congr 1
    funext position
    exact hrest

/-- The outputs of a resumption, the sequence that forgets its result.

{name}`Stream'.Seq.corec` -/
@[counterpart Mathlib.library Stream'.Seq.corec]
def outputs (resumption : Resumption α β) : Stream'.Seq α :=
  Stream'.Seq.corec (fun current ↦ current.destruct.getRight?) resumption

/-- The outputs of the resumption that a step unfolds are the sequence that the step unfolds once
it forgets its result. -/
theorem outputs_corec (step : σ → β ⊕ (α × σ)) (state : σ) :
    (corec step state).outputs =
      Stream'.Seq.corec (fun current ↦ (step current).getRight?) state := by
  refine Stream'.Seq.eq_of_bisim (fun first second ↦ ∃ current,
    first = (corec step current).outputs ∧
      second = Stream'.Seq.corec (fun current ↦ (step current).getRight?) current) ?_
    ⟨state, rfl, rfl⟩
  rintro _ _ ⟨current, rfl, rfl⟩
  have hl := Stream'.Seq.corec_eq (fun (current : Resumption α β) ↦ current.destruct.getRight?)
    (corec step current)
  have hr := Stream'.Seq.corec_eq (fun current ↦ (step current).getRight?) current
  rw [destruct_corec] at hl
  unfold outputs
  rw [hl, hr]
  rcases step current with result | ⟨output, next⟩
  · exact trivial
  · exact ⟨rfl, next, rfl, rfl⟩

end Resumption

end Falkara.Simulation

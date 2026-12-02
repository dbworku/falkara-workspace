/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Simulation.MonadicStream
public import Falkara.Simulation.Resumption

import Citation.Counterpart
import Falkara.Linter

/-!
# Monadic Resumption

The module defines the resumptions in a monad, whose outputs come one computation of the monad
after another until a computation gives the result, by the computation of every prefix of a
resumption at a count of steps, and the resumption that a step unfolds from a seed. In the identity
monad, every prefix of an unfold is the prefix of the resumption that the same step gives, and in
every lawful monad, the outputs of an unfold, the stream in the monad that forgets its result, are
the stream in the monad that the step gives once it forgets its result.

## Implementation Notes

The module states a resumption in a monad as {name}`Falkara.Simulation.MonadicStream` states a
stream in a monad, by the computations of its prefixes, the finite traces that Jacobs gives a
coalgebra of a functor in a monad. The count is a count of steps rather than of outputs, as the step
that gives the result gives no output. Only the unfold of the module makes a resumption in a monad,
and it gives at a larger count a prefix that extends the prefix at a smaller one and keeps a result
once given, which a function of the counts need not. The outputs map every prefix to its outputs,
so they keep that coherence, as {name}`Falkara.Simulation.MonadicStream.map` does.

The unfold takes the form of {name}`Falkara.Simulation.Resumption.corec`, the result before the
output and the next state.
-/

@[expose] public section

namespace Falkara.Simulation

universe u

/-- A resumption in a monad, by the computations that give its prefixes: at every count of steps
the first outputs, at most as many as the count, and the result where it is reached. -/
@[counterpart none "Mathlib states no resumption in a monad that its lemmas reach", nolint sourced]
def MonadicResumption (m : Type u → Type u) (α β : Type u) : Type u := ℕ → m (List α × Option β)

namespace MonadicResumption

variable {m : Type u → Type u} [Monad m] [LawfulMonad m] {α β σ : Type u}

/-- The resumption in a monad of the outputs that a step gives from a seed on, each from the state
that the step before gives, which ends with the result that a step gives. -/
@[counterpart none "generalizes the unfold of a resumption to a monad", nolint sourced]
def unfold (step : σ → m (β ⊕ (α × σ))) : σ → MonadicResumption m α β
  | _, 0 => pure ([], none)
  | state, count + 1 =>
    step state >>= fun
      | .inl result => pure ([], some result)
      | .inr next => (fun rest ↦ (next.1 :: rest.1, rest.2)) <$> unfold step next.2 count

/-- In the identity monad, every prefix of an unfold is the prefix of the resumption that the step
gives. -/
theorem unfold_id (step : σ → β ⊕ (α × σ)) (state : σ) (count : ℕ) :
    unfold (m := Id) step state count = (Resumption.corec step state).take count := by
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
    have h := Resumption.destruct_corec step state
    rcases hs : step state with result | ⟨output, next⟩
    · rw [hs] at h
      simp only [unfold, Resumption.take, hs, h]
      rfl
    · rw [hs] at h
      simp only [unfold, Resumption.take, hs, h]
      exact congrArg (fun rest ↦ (output :: rest.1, rest.2)) (ih next)

/-- The outputs of a resumption in a monad, the stream in the monad that forgets its result. -/
@[counterpart none "generalizes the outputs of a resumption to a monad", nolint sourced]
def outputs (resumption : MonadicResumption m α β) : MonadicStream m α :=
  fun count ↦ (fun (result : List α × Option β) ↦ result.1) <$> resumption count

/-- In every lawful monad, the outputs of an unfold are the unfold, until the step gives none, of
the step that forgets its result. -/
theorem outputs_unfold (step : σ → m (β ⊕ (α × σ))) (state : σ) (count : ℕ) :
    (unfold step state).outputs count =
      MonadicStream.unfoldOption
        (fun current ↦ (fun (result : β ⊕ (α × σ)) ↦ result.getRight?) <$> step current) state
        count := by
  unfold outputs
  induction count generalizing state with
  | zero => simp [unfold, MonadicStream.unfoldOption]
  | succ count ih =>
    simp only [unfold, MonadicStream.unfoldOption, map_bind, bind_map_left]
    congr 1
    funext result
    rcases result with result | next
    · simp
    · simp [← ih, Functor.map_map]

end MonadicResumption

end Falkara.Simulation

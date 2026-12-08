/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.Data.Stream.Defs

import Falkara.Linter
import Mathlib.Data.Stream.Init
import Mathlib.Tactic.TypeStar

/-!
# Stream

The module defines the accumulating map and the scan of a stream, which a step takes through the
elements of the stream one after another from a state, and states their prefixes upon a stream that
opens with a list: the scan opens with the scan of the list, {name}`List.scanl`, and the
accumulating map opens with as many outputs as the list, whatever follows the list.

## Implementation Notes

Mathlib, Batteries, and the core of Lean state neither on {name}`Stream'`, so the module states both
in its namespace, as Mathlib would take them, each by {name}`Stream'.corec'` over the pair of the
state and the rest of the stream, and both are candidates for a contribution to Mathlib. The scan
takes the name of the scans from the left of Lean, Batteries, and Mathlib, {name}`List.scanl`,
{name}`Array.scanl`, and `Stream'.WSeq.scanl`. The step is curried, as `List.mapAccumr` takes its
own, and gives the output before the state, as {name}`Stream'.corec'` and the functor of the binary
products take them, whereas `List.mapAccumr` gives the state first.

The behaviors of the systems that take inputs are an accumulating map and the map of a scan.

A stream never ends, so a run upon inputs that end is stated by its prefix upon every stream that
opens with them, {name}`Stream'.appendStream'` (`++ₛ`), whatever follows: the scan of a list is the
iterated transition of Jacobs, (2.22) of Section 2.2.3, at every prefix of the list, and the
accumulating map reads no more of its inputs than its prefix is long.
-/

@[expose] public section

namespace Stream'

universe u

/-- The stream of the outputs that a step gives from a state upon the elements of a stream one after
another, each from the state that the step before gives. -/
@[nolint sourced] -- A candidate for a contribution to Mathlib.
def mapAccum {σ α β : Type u} (step : σ → α → β × σ) (state : σ) (inputs : Stream' α) :
    Stream' β :=
  corec' (fun (current, rest) ↦ ((step current rest.head).1, (step current rest.head).2, rest.tail))
    (state, inputs)

/-- The accumulating map of a stream opens with the output that the step gives from the state upon
the first element and goes on with the accumulating map from the next state upon the rest. -/
theorem mapAccum_eq {σ α β : Type u} (step : σ → α → β × σ) (state : σ) (inputs : Stream' α) :
    mapAccum step state inputs =
      cons (step state inputs.head).1 (mapAccum step (step state inputs.head).2 inputs.tail) :=
  corec'_eq _ _

/-- The stream of a state and of every state that a step gives upon the elements of a stream one
after another. -/
@[nolint sourced] -- A candidate for a contribution to Mathlib.
def scanl {σ α : Type u} (step : σ → α → σ) (state : σ) (inputs : Stream' α) : Stream' σ :=
  corec' (fun (current, rest) ↦ (current, step current rest.head, rest.tail)) (state, inputs)

/-- The scan of a stream opens with the state and goes on with the scan from the state that the
step gives upon the first element upon the rest. -/
theorem scanl_eq {σ α : Type u} (step : σ → α → σ) (state : σ) (inputs : Stream' α) :
    scanl step state inputs = cons state (scanl step (step state inputs.head) inputs.tail) :=
  corec'_eq _ _

/-- The prefix of a scan upon inputs that open with a list, one longer than the list, is the scan
of the list. -/
theorem take_scanl_append {σ α : Type u} (step : σ → α → σ) (state : σ) (inputs : List α)
    (rest : Stream' α) :
    (scanl step state (inputs ++ₛ rest)).take (inputs.length + 1) = inputs.scanl step state := by
  induction inputs generalizing state with
  | nil => rw [scanl_eq, List.length_nil, take_succ_cons, take_zero, List.scanl_nil]
  | cons input inputs ih =>
    rw [scanl_eq, List.length_cons, take_succ_cons, List.scanl_cons]
    exact congrArg (List.cons state) (ih (step state input))

/-- The prefix of an accumulating map upon inputs that open with a list, as long as the list, is
the same whatever follows the list. -/
theorem take_mapAccum_append {σ α β : Type u} (step : σ → α → β × σ) (state : σ)
    (inputs : List α) (rest other : Stream' α) :
    (mapAccum step state (inputs ++ₛ rest)).take inputs.length =
      (mapAccum step state (inputs ++ₛ other)).take inputs.length := by
  induction inputs generalizing state with
  | nil => rfl
  | cons input inputs ih =>
    rw [mapAccum_eq, mapAccum_eq step state (_ ++ₛ other), List.length_cons, take_succ_cons,
      take_succ_cons]
    exact congrArg (List.cons (step state input).1) (ih (step state input).2)

/-- Pairing two stream prefixes gives the prefix of the paired streams.

{name}`Stream'.zip`, {name}`Stream'.take`, {name}`List.zip` -/
theorem zip_take {α β : Type*} (first : Stream' α) (second : Stream' β) (n : ℕ) :
    (first.take n).zip (second.take n) = (zip Prod.mk first second).take n := by
  induction n generalizing first second with
  | zero => rfl
  | succ n ih => exact congrArg (List.cons (first.head, second.head)) (ih first.tail second.tail)

end Stream'

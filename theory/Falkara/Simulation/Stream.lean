/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.Data.Stream.Defs

import Mathlib.Data.Stream.Init

/-!
# Stream

The module defines the accumulating map and the scan of a stream, which a step takes through the
elements of the stream one after another from a state.

## Implementation Notes

Mathlib states neither on `Stream'`, so the module states both in its namespace, as Mathlib would
take them, each by `Stream'.corec'` over the pair of the state and the rest of the stream. The step
is curried, as `List.mapAccumr` takes its own, and gives the output before the state, as
`Stream'.corec'` and the functor of the binary products take them, whereas `List.mapAccumr` gives
the state first.

The behaviors of the systems that take inputs are an accumulating map and the map of a scan, so
that the translator writes them by the accumulating map and the scan of Effect.
-/

@[expose] public section

namespace Stream'

universe u

/-- The stream of the outputs that a step gives from a state upon the elements of a stream one after
another, each from the state that the step before gives. -/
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
def scan {σ α : Type u} (step : σ → α → σ) (state : σ) (inputs : Stream' α) : Stream' σ :=
  corec' (fun (current, rest) ↦ (current, step current rest.head, rest.tail)) (state, inputs)

end Stream'

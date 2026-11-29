/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Simulation.Stream
public import Mathlib.Data.Seq.Defs

import Mathlib.Control.Basic
import Mathlib.Data.Seq.Basic

/-!
# Monadic Stream

The module defines the streams in a monad, whose elements come one computation of the monad after
another, by the computation of every prefix of a stream, the first elements of the stream as many as
a count, and the streams that a step unfolds from a seed, until it gives nothing or without end,
that a step takes through the elements of a stream from a state, as an accumulating map or a scan,
and that a function maps. In the identity monad, every prefix of each is the prefix of the stream
or the sequence of Mathlib that the same step gives, and in every lawful monad, the map of the
outputs of an unfold is the unfold of the step that maps its outputs.

## Implementation Notes

A computation of a monad gives its value only after the computations before it, so a stream in a
monad is no stream of values, and Mathlib states no stream in a monad that its lemmas reach, as
`Stream'.WSeq` and `Computation` model partiality alone. The module states a stream in a monad by
the computations of its prefixes, the finite traces that Jacobs gives a coalgebra of a functor in a
monad, as a function of the count of the elements. Only the combinators of the module make a
stream in a monad, and each gives at a larger count a prefix that extends the prefix at a smaller
one, which a function of the counts need not.

The combinators take the forms of `Stream'.corec'`, `Stream'.Seq.corec`, `Stream'.mapAccum`, and
`Stream'.scan`, the state before the next element, so that the translator writes them by the
streams of Effect whose steps are effects, `Stream.unfold`, `Stream.mapAccumEffect`, and
`Stream.scanEffect`, and the runs of the systems in a monad by them.
-/

@[expose] public section

namespace Falkara.Simulation

universe u

/-- A stream in a monad, by the computations that give its prefixes: the first elements of the
stream at every count, as many as the count. -/
def MonadicStream (m : Type u → Type u) (α : Type u) : Type u := ℕ → m (List α)

namespace MonadicStream

variable {m : Type u → Type u} [Monad m] [LawfulMonad m]

/-- The stream in a monad of the first components of the pairs that a step gives from a seed on,
each from the second component of the pair before. -/
def unfold {σ β : Type u} (step : σ → m (β × σ)) : σ → MonadicStream m β
  | _, 0 => pure []
  | state, count + 1 =>
    step state >>= fun result ↦ (fun rest ↦ result.1 :: rest) <$> unfold step result.2 count

/-- The stream in a monad of the first components of the pairs that a step gives from a seed on,
each from the second component of the pair before, until the step gives none. -/
def unfoldOption {σ β : Type u} (step : σ → m (Option (β × σ))) : σ → MonadicStream m β
  | _, 0 => pure []
  | state, count + 1 =>
    step state >>= fun
      | none => pure []
      | some result => (fun rest ↦ result.1 :: rest) <$> unfoldOption step result.2 count

/-- The stream in a monad of the outputs that a step gives from a state upon the elements of a
stream one after another, each from the state that the step before gives. -/
def mapAccum {σ α β : Type u} (step : σ → α → m (β × σ)) (state : σ) (inputs : Stream' α) :
    MonadicStream m β :=
  unfold (fun (current, rest) ↦
    (fun (result : β × σ) ↦ (result.1, result.2, rest.tail)) <$> step current rest.head)
    (state, inputs)

/-- The stream in a monad of a state and of every state that a step gives upon the elements of a
stream one after another, the state before any computation of the step. -/
def scan {σ α : Type u} (step : σ → α → m σ) : σ → Stream' α → MonadicStream m σ
  | _, _, 0 => pure []
  | state, _, 1 => pure [state]
  | state, inputs, count + 2 =>
    step state inputs.head >>= fun next ↦
      (fun rest ↦ state :: rest) <$> scan step next inputs.tail (count + 1)

/-- The stream in a monad of the values that a function gives at the elements of a stream in the
monad. -/
def map {α β : Type u} (f : α → β) (stream : MonadicStream m α) : MonadicStream m β :=
  fun count ↦ List.map f <$> stream count

/-- In the identity monad, every prefix of an unfold is the prefix of the stream that the step
gives. -/
theorem unfold_id {σ β : Type u} (step : σ → β × σ) (state : σ) (count : ℕ) :
    unfold (m := Id) step state count = (Stream'.corec' step state).take count := by
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
    rw [Stream'.corec'_eq, Stream'.take_succ_cons]
    exact congrArg ((step state).1 :: ·) (ih (step state).2)

/-- In the identity monad, every prefix of an unfold until the step gives none is the prefix of the
sequence that the step gives. -/
theorem unfoldOption_id {σ β : Type u} (step : σ → Option (β × σ)) (state : σ) (count : ℕ) :
    unfoldOption (m := Id) step state count = (Stream'.Seq.corec step state).take count := by
  induction count generalizing state with
  | zero => rfl
  | succ count ih =>
    have h := Stream'.Seq.corec_eq step state
    rcases hs : step state with _ | ⟨output, next⟩
    · simp only [hs, Stream'.Seq.omap] at h
      rw [Stream'.Seq.destruct_eq_none h]
      simp [unfoldOption, hs]
      rfl
    · simp only [hs, Stream'.Seq.omap] at h
      rw [Stream'.Seq.destruct_eq_cons h, Stream'.Seq.take_succ_cons]
      simp only [unfoldOption, hs]
      exact congrArg (output :: ·) (ih next)

/-- In the identity monad, every prefix of an accumulating map is the prefix of the accumulating
map of the stream. -/
theorem mapAccum_id {σ α β : Type u} (step : σ → α → β × σ) (state : σ) (inputs : Stream' α)
    (count : ℕ) :
    mapAccum (m := Id) step state inputs count = (Stream'.mapAccum step state inputs).take count :=
  unfold_id _ _ _

/-- In the identity monad, every prefix of a scan is the prefix of the scan of the stream. -/
theorem scan_id {σ α : Type u} (step : σ → α → σ) (state : σ) (inputs : Stream' α) (count : ℕ) :
    scan (m := Id) step state inputs count = (Stream'.scan step state inputs).take count := by
  induction count generalizing state inputs with
  | zero => rfl
  | succ count ih =>
    cases count with
    | zero =>
      rw [Stream'.scan, Stream'.corec'_eq]; rfl
    | succ count =>
      rw [Stream'.scan, Stream'.corec'_eq, Stream'.take_succ_cons]
      exact congrArg (state :: ·) (ih (step state inputs.head) inputs.tail)

/-- In the identity monad, every prefix of a map is the map of the prefix. -/
theorem map_id {α β : Type u} (f : α → β) (stream : MonadicStream Id α) (count : ℕ) :
    map f stream count = (stream count).map f :=
  rfl

/-- In every lawful monad, the map of the outputs of an unfold is the unfold of the step that maps
its outputs. -/
theorem unfold_map {σ β γ : Type u} (step : σ → m (β × σ)) (f : β → γ) (state : σ) (count : ℕ) :
    unfold (fun current ↦ (fun (result : β × σ) ↦ (f result.1, result.2)) <$> step current)
      state count = map f (unfold step state) count := by
  induction count generalizing state with
  | zero => simp [unfold, map]
  | succ count ih => simp [unfold, map, ih, map_bind, bind_map_left, Functor.map_map]

end MonadicStream

end Falkara.Simulation

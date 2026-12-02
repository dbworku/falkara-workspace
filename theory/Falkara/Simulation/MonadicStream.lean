/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Mathlib.Applicative
public import Falkara.Mathlib.Stream
public import Mathlib.Control.Basic
public import Mathlib.Data.Seq.Defs

import Citation.Counterpart
import Falkara.Linter
import Mathlib.Data.Seq.Basic

/-!
# Monadic Stream

The module defines the streams in a monad, whose elements come one computation of the monad after
another, by the computation of every prefix of a stream, the first elements of the stream as many as
a count, and the streams that a step unfolds from a seed, until it gives nothing or without end,
that a step takes through the elements of a stream from a state, as an accumulating map or a scan,
and that a function maps. In the identity monad, every prefix of each is the prefix of the stream
or the sequence of Mathlib that the same step gives, and in every lawful monad, the map of the
outputs of an unfold or an accumulating map is the combinator of the step that maps its outputs,
the accumulating map and the scan of mapped inputs are those of the step that maps its inputs, an
accumulating map that reads no input is an unfold, two maps are the map of their composite, the
accumulating map of the step that gives the state it leaves is the scan one longer, without its
last state, and a map of the states that takes one step to another takes the accumulating map of
the one to that of the other. In a commutative lawful monad, the accumulating map of two steps in
series is the accumulating map of the second upon the outputs of the first, and that of two steps
side by side pairs their accumulating maps.

## Implementation Notes

A computation of a monad gives its value only after the computations before it, so a stream in a
monad is no stream of values, and Mathlib states no stream in a monad that its lemmas reach, as
`Stream'.WSeq` and {name}`Computation` model partiality alone. The module states a stream in a monad
by the computations of its prefixes, the finite traces that Jacobs gives a coalgebra of a functor in
a monad, as a function of the count of the elements. Only the combinators of the module make a
stream in a monad, and each gives at a larger count a prefix that extends the prefix at a smaller
one, which a function of the counts need not.

The combinators take the forms of {name}`Stream'.corec'`, {name}`Stream'.Seq.corec`,
{name}`Stream'.mapAccum`, and {name}`Stream'.scanl`, the state before the next element, and the runs
of the systems in a monad are stated by them.

A commutative monad is the class {name}`CommApplicative` of Mathlib, whose law runs two computations
in either order to the same pairs, as Definition 5.2.9 of Jacobs states it by the double strength.
The identity monad is one, while the monad of the results that may fail is none, as two failures
fail with the first. The laws of two steps in series and side by side bind the law to the rest of
each law, so that the step of the second and the rest of the first run in either order.
-/

@[expose] public section

namespace Falkara.Simulation

universe u

/-- A stream in a monad, by the computations that give its prefixes: the first elements of the
stream at every count, as many as the count. -/
@[counterpart none "Mathlib states no stream in a monad that its lemmas reach", nolint sourced]
def MonadicStream (m : Type u → Type u) (α : Type u) : Type u := ℕ → m (List α)

namespace MonadicStream

variable {m : Type u → Type u} [Monad m] [LawfulMonad m]

/-- The stream in a monad of the first components of the pairs that a step gives from a seed on,
each from the second component of the pair before. -/
@[counterpart none "generalizes Stream'.corec' of Mathlib to a monad", nolint sourced]
def unfold {σ β : Type u} (step : σ → m (β × σ)) : σ → MonadicStream m β
  | _, 0 => pure []
  | state, count + 1 =>
    step state >>= fun result ↦ (fun rest ↦ result.1 :: rest) <$> unfold step result.2 count

/-- The stream in a monad of the first components of the pairs that a step gives from a seed on,
each from the second component of the pair before, until the step gives none. -/
@[counterpart none "generalizes Stream'.Seq.corec of Mathlib to a monad", nolint sourced]
def unfoldOption {σ β : Type u} (step : σ → m (Option (β × σ))) : σ → MonadicStream m β
  | _, 0 => pure []
  | state, count + 1 =>
    step state >>= fun
      | none => pure []
      | some result => (fun rest ↦ result.1 :: rest) <$> unfoldOption step result.2 count

/-- The stream in a monad of the outputs that a step gives from a state upon the elements of a
stream one after another, each from the state that the step before gives. -/
@[counterpart none "generalizes the accumulating map of a stream to a monad", nolint sourced]
def mapAccum {σ α β : Type u} (step : σ → α → m (β × σ)) (state : σ) (inputs : Stream' α) :
    MonadicStream m β :=
  unfold (fun (current, rest) ↦
    (fun (result : β × σ) ↦ (result.1, result.2, rest.tail)) <$> step current rest.head)
    (state, inputs)

/-- The stream in a monad of a state and of every state that a step gives upon the elements of a
stream one after another, the state before any computation of the step. -/
@[counterpart none "generalizes the scan of a stream to a monad", nolint sourced]
def scan {σ α : Type u} (step : σ → α → m σ) : σ → Stream' α → MonadicStream m σ
  | _, _, 0 => pure []
  | state, _, 1 => pure [state]
  | state, inputs, count + 2 =>
    step state inputs.head >>= fun next ↦
      (fun rest ↦ state :: rest) <$> scan step next inputs.tail (count + 1)

/-- The stream in a monad of the values that a function gives at the elements of a stream in the
monad. -/
@[counterpart none "generalizes Stream'.map of Mathlib to a monad", nolint sourced]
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
    scan (m := Id) step state inputs count = (Stream'.scanl step state inputs).take count := by
  induction count generalizing state inputs with
  | zero => rfl
  | succ count ih =>
    cases count with
    | zero =>
      rw [Stream'.scanl, Stream'.corec'_eq]; rfl
    | succ count =>
      rw [Stream'.scanl, Stream'.corec'_eq, Stream'.take_succ_cons]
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

/-- In every lawful monad, the map of the outputs of an unfold until the step gives none is the
unfold of the step that maps its outputs. -/
theorem unfoldOption_map {σ β γ : Type u} (step : σ → m (Option (β × σ))) (f : β → γ)
    (state : σ) (count : ℕ) :
    unfoldOption (fun current ↦
      (fun (result : Option (β × σ)) ↦ result.map fun result ↦ (f result.1, result.2)) <$>
        step current) state count = map f (unfoldOption step state) count := by
  induction count generalizing state with
  | zero => simp [unfoldOption, map]
  | succ count ih =>
    simp only [unfoldOption, map, map_bind, bind_map_left]
    congr 1
    funext result
    rcases result with _ | result
    · simp
    · simp [ih, map, Functor.map_map]

/-- In every lawful monad, the map of the outputs of an accumulating map is the accumulating map of
the step that maps its outputs. -/
theorem mapAccum_map {σ α β γ : Type u} (step : σ → α → m (β × σ)) (f : β → γ) (state : σ)
    (inputs : Stream' α) (count : ℕ) :
    mapAccum (fun current input ↦ (fun (result : β × σ) ↦ (f result.1, result.2)) <$>
      step current input) state inputs count = map f (mapAccum step state inputs) count := by
  rw [mapAccum, mapAccum, ← unfold_map]
  congr 1
  funext ⟨current, rest⟩
  simp [Functor.map_map]

/-- In every lawful monad, the accumulating map of the step that maps its inputs is the accumulating
map of the mapped inputs. -/
theorem mapAccum_inputs_map {σ α γ β : Type u} (step : σ → α → m (β × σ)) (f : γ → α)
    (state : σ) (inputs : Stream' γ) (count : ℕ) :
    mapAccum (fun current input ↦ step current (f input)) state inputs count =
      mapAccum step state (inputs.map f) count := by
  induction count generalizing state inputs with
  | zero => rfl
  | succ count ih =>
    simp only [mapAccum, unfold, Stream'.head_map, Stream'.tail_map, bind_map_left] at ih ⊢
    congr 1
    funext result
    rw [ih]

/-- In every lawful monad, the accumulating map of a step that reads no input is the unfold of the
step. -/
theorem mapAccum_eq_unfold {σ α β : Type u} (step : σ → m (β × σ)) (state : σ)
    (inputs : Stream' α) (count : ℕ) :
    mapAccum (fun current (_ : α) ↦ step current) state inputs count =
      unfold step state count := by
  induction count generalizing state inputs with
  | zero => rfl
  | succ count ih =>
    simp only [mapAccum, unfold, bind_map_left] at ih ⊢
    congr 1
    funext result
    rw [ih]

omit [LawfulMonad m] in
/-- In every monad, the scan of the step that maps its inputs is the scan of the mapped inputs. -/
theorem scan_inputs_map {σ α γ : Type u} (step : σ → α → m σ) (f : γ → α) (state : σ)
    (inputs : Stream' γ) (count : ℕ) :
    scan (fun current input ↦ step current (f input)) state inputs count =
      scan step state (inputs.map f) count := by
  induction count generalizing state inputs with
  | zero => rfl
  | succ count ih =>
    cases count with
    | zero => rfl
    | succ count =>
      simp only [scan, Stream'.head_map, Stream'.tail_map]
      congr 1
      funext next
      rw [ih]

/-- In every lawful monad, two maps of a stream in the monad are the map of their composite. -/
theorem map_map {α β γ : Type u} (f : β → γ) (g : α → β) (stream : MonadicStream m α)
    (count : ℕ) : map f (map g stream) count = map (f ∘ g) stream count := by
  simp [map, Functor.map_map]

/-- In every lawful monad, the accumulating map of the step that gives the state it leaves is the
scan that is one longer, without its last state. -/
theorem mapAccum_eq_dropLast_scan {σ α : Type u} (step : σ → α → m σ) (state : σ)
    (inputs : Stream' α) (count : ℕ) :
    mapAccum (fun current input ↦ (fun next ↦ (current, next)) <$> step current input) state
      inputs count = List.dropLast <$> scan step state inputs (count + 1) := by
  induction count generalizing state inputs with
  | zero => simp [mapAccum, unfold, scan]
  | succ count ih =>
    simp only [mapAccum, unfold, scan, bind_map_left, map_bind, Functor.map_map] at ih ⊢
    congr 1
    funext next
    rw [ih]
    cases count <;> simp [scan, Functor.map_map, List.dropLast]

/-- In every lawful monad, the accumulating map opens with the step upon the first input and goes on
with the accumulating map from the next state upon the rest. -/
theorem mapAccum_succ {σ α β : Type u} (step : σ → α → m (β × σ)) (state : σ)
    (inputs : Stream' α) (count : ℕ) :
    mapAccum step state inputs (count + 1) =
      step state inputs.head >>= fun result ↦
        (fun rest ↦ result.1 :: rest) <$> mapAccum step result.2 inputs.tail count := by
  simp only [mapAccum, unfold, bind_map_left]

/-- In every lawful monad, the accumulating map of a step from the image of a state under a map of
the states is the accumulating map of another step from the state, where the first step gives from
the image of every state what the second gives from the state, its next state mapped. -/
theorem mapAccum_eq_of_map_state {σ τ α β : Type u} (step : σ → α → m (β × σ))
    (mappedStep : τ → α → m (β × τ)) (f : σ → τ)
    (h : ∀ state input, mappedStep (f state) input =
      (fun (result : β × σ) ↦ (result.1, f result.2)) <$> step state input)
    (state : σ) (inputs : Stream' α) (count : ℕ) :
    mapAccum mappedStep (f state) inputs count = mapAccum step state inputs count := by
  induction count generalizing state inputs with
  | zero => rfl
  | succ count ih => simp only [mapAccum_succ, h, bind_map_left, ih]

/-- In a commutative lawful monad, the accumulating map of two steps in series is the accumulating
map of the second upon the outputs of the first, whatever follows them. -/
theorem mapAccum_series [CommApplicative m] {σ τ α β γ : Type u} (first : σ → α → m (β × σ))
    (second : τ → β → m (γ × τ)) (firstState : σ) (secondState : τ) (inputs : Stream' α)
    (rest : Stream' β) (count : ℕ) :
    mapAccum (fun (current : σ × τ) input ↦
        first current.1 input >>= fun firstResult ↦
          (fun (secondResult : γ × τ) ↦ (secondResult.1, firstResult.2, secondResult.2)) <$>
            second current.2 firstResult.1)
      (firstState, secondState) inputs count =
      mapAccum first firstState inputs count >>= fun middles ↦
        mapAccum second secondState (middles ++ₛ rest) count := by
  induction count generalizing firstState secondState inputs with
  | zero => simp [mapAccum, unfold]
  | succ count ih =>
    simp only [mapAccum_succ, bind_assoc, bind_map_left, ih, map_bind]
    congr 1
    funext firstResult
    -- The step of the second and the rest of the first run in either order, as the monad is
    -- commutative, which its law states of their pairs.
    have h := congrArg (· >>= fun (pair : (γ × τ) × List β) ↦
        (fun rest ↦ pair.1.1 :: rest) <$> mapAccum second pair.1.2 (pair.2 ++ₛ rest) count)
      (CommApplicative.commutative_prod (second secondState firstResult.1)
        (mapAccum first firstResult.2 inputs.tail count))
    simp only [seq_eq_bind_map, bind_assoc, bind_map_left] at h
    exact h

/-- In a commutative lawful monad, the accumulating map of two steps side by side pairs the
accumulating maps of the two upon the parts of the inputs. -/
theorem mapAccum_parallel [CommApplicative m] {σ τ α β γ δ : Type u} (first : σ → α → m (γ × σ))
    (second : τ → β → m (δ × τ)) (firstState : σ) (secondState : τ) (inputs : Stream' (α × β))
    (count : ℕ) :
    mapAccum (fun (current : σ × τ) (input : α × β) ↦
        Applicative.map₂ (fun (firstResult : γ × σ) (secondResult : δ × τ) ↦
          ((firstResult.1, secondResult.1), firstResult.2, secondResult.2))
          (first current.1 input.1) (second current.2 input.2))
      (firstState, secondState) inputs count =
      Applicative.map₂ List.zip (mapAccum first firstState (inputs.map Prod.fst) count)
        (mapAccum second secondState (inputs.map Prod.snd) count) := by
  induction count generalizing firstState secondState inputs with
  | zero => simp [mapAccum, unfold, Applicative.map₂]
  | succ count ih =>
    simp only [Applicative.map₂_eq_bind] at ih ⊢
    simp only [mapAccum_succ, bind_assoc, bind_map_left, ih, map_bind, Functor.map_map,
      Stream'.head_map, Stream'.tail_map]
    congr 1
    funext firstResult
    -- The step of the second and the rest of the first run in either order, as the monad is
    -- commutative, which its law states of their pairs.
    have h := congrArg (· >>= fun (pair : (δ × τ) × List γ) ↦
        (fun rest ↦ (firstResult.1, pair.1.1) :: pair.2.zip rest) <$>
          mapAccum second pair.1.2 (inputs.tail.map Prod.snd) count)
      (CommApplicative.commutative_prod (second secondState inputs.head.2)
        (mapAccum first firstResult.2 (inputs.tail.map Prod.fst) count))
    simp only [seq_eq_bind_map, bind_assoc, bind_map_left] at h
    exact h

end MonadicStream

end Falkara.Simulation

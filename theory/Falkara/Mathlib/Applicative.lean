/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Citation.Counterpart
import Falkara.Linter
import Mathlib.Tactic.Attr.Core

/-!
# Applicative

The module defines the binary map of an applicative functor, the computation that runs two
computations one after another and gives the value that a function gives at their values, and
states that in a lawful monad it binds the first computation and maps the second.

## Implementation Notes

Mathlib states the binary map of the options, `Option.map₂`, and none of an applicative functor,
and neither do Batteries and the core of Lean, so the module states it in the namespace
{name}`Applicative`, as Mathlib would take it, by `<$>` and `<*>`, the {lit}`liftA2` of Haskell. In
the identity monad it is the application of the function to the two values.

The binary map states a computation whose second part reads nothing of the value of the first, as
two Mealy machines side by side take, while a bind states a computation whose second part reads
that value.
-/

@[expose] public section

universe u v

/-- The computation that runs two computations one after another and gives the value that a
function gives at their values. -/
@[counterpart none "a candidate for a contribution to Mathlib", nolint sourced]
def Applicative.map₂ {m : Type u → Type v} [Applicative m] {α β γ : Type u} (f : α → β → γ)
    (a : m α) (b : m β) : m γ :=
  f <$> a <*> b

/-- In a lawful monad, the binary map binds the first computation and maps the second. -/
theorem Applicative.map₂_eq_bind {m : Type u → Type v} [Monad m] [LawfulMonad m] {α β γ : Type u}
    (f : α → β → γ) (a : m α) (b : m β) :
    Applicative.map₂ f a b = a >>= fun x ↦ f x <$> b := by
  simp [Applicative.map₂, seq_eq_bind_map]

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.Control.Basic

/-!
# Applicative

The module defines the binary map of an applicative functor, the computation that runs two
computations one after another and gives the value that a function gives at their values, and
states that in a lawful monad it binds the first computation and maps the second, and that in a
commutative lawful monad two computations bind in either order.

## Implementation Notes

Mathlib states the binary map of the options, `Option.map₂`, and none of an applicative functor, so
the module states it in the namespace `Applicative`, as Mathlib would take it, by `<$>` and `<*>`.
In the identity monad it is the application of the function to the two values.

The binary map states a computation whose second part reads nothing of the value of the first, as
two Mealy machines side by side take, so that the translator writes it by the binary map of Effect,
while a bind states a computation whose second part reads that value.

A commutative monad is the class `CommApplicative` of Mathlib, whose law runs two computations in
either order to the same pairs, as Definition 5.2.9 of Jacobs states it by the double strength. The
identity monad is one, while the monad of the results that may fail is none, as two failures fail
with the first.
-/

@[expose] public section

universe u v

/-- The computation that runs two computations one after another and gives the value that a
function gives at their values. -/
def Applicative.map₂ {m : Type u → Type v} [Applicative m] {α β γ : Type u} (f : α → β → γ)
    (a : m α) (b : m β) : m γ :=
  f <$> a <*> b

/-- In a lawful monad, the binary map binds the first computation and maps the second. -/
theorem Applicative.map₂_eq_bind {m : Type u → Type v} [Monad m] [LawfulMonad m] {α β γ : Type u}
    (f : α → β → γ) (a : m α) (b : m β) :
    Applicative.map₂ f a b = a >>= fun x ↦ f x <$> b := by
  simp [Applicative.map₂, seq_eq_bind_map]

/-- In a commutative lawful monad, two computations bind in either order. -/
theorem bind_comm_of_commApplicative {m : Type u → Type u} [Monad m] [LawfulMonad m]
    [CommApplicative m] {α β γ : Type u} (a : m α) (b : m β) (f : α → β → m γ) :
    (a >>= fun x ↦ b >>= fun y ↦ f x y) = b >>= fun y ↦ a >>= fun x ↦ f x y := by
  have h := congrArg (· >>= fun (pair : α × β) ↦ f pair.1 pair.2)
    (CommApplicative.commutative_prod a b)
  simp only [seq_eq_bind_map, bind_assoc, bind_map_left] at h
  exact h

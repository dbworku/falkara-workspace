/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.CategoryTheory.Types.Basic

import Translation.Command

/-!
# Model

The module defines the model of Effect, the effect functor, the monad of the computations that read
requirements of a type {lit}`R` and either fail with a failure of a type {lit}`E` or give a value,
as the monad transformer {name}`ReaderT` of Lean over the monad of exceptions {name}`Except` states
it, and the action of the functor of the effects on a morphism, which a translator reads as the
body of its instance.

## Implementation Notes

The model states what the binding assumes that an effect of Effect does on what the translator
writes: it reads its requirements, and it fails or succeeds. The model leaves out what an effect of
Effect does beyond that, by decision rather than by oversight, as the comment of the effect functor
lists it, so the register of the assumptions, which the translator writes from the comment, lists it
as well. A computation of the model runs at once as a function of its requirements, whereas an
effect of Effect may also wait, as the laws of the monad hold alike.

The model lies in the binding rather than in the theory, as no definition and no theorem of the
theory names it: every function on the systems is stated for every lawful monad, and the translator
finds the model by its shape, a declaration whose value is {lit}`ReaderT R (Except E)`, rather
than by its name.

The action of the functor of the effects names its functor, the computations that read
requirements and may fail, as Lean infers no functor from the object of the functor of Mathlib, and
it lies beside the model rather than among the equations of {lit}`Translation.Instances`, as the
translation names no binding.
-/

public section

namespace Falkara.Simulation

open CategoryTheory

universe u

-- The documentation names its source in Verso, as the documentation of the theory does, so that
-- the translator reads it.
/-- The effect functor, the monad of the computations that read requirements of type {lit}`R` and
either fail with a failure of type {lit}`E` or give a value, which leaves out what an effect of
Effect does beyond that: fibers, interruption, concurrency, asynchrony, defects, scopes, schedules,
laziness, chunking, and the safety of the stack.

{name}`ReaderT` -/
abbrev EffectFunctor (E R : Type u) : Type u → Type u :=
  ReaderT R (Except E)

/-- The functor of the effects maps the value of a computation by a morphism. -/
theorem EffectFunctor.map_eq {E R X Y : Type u} (f : X ⟶ Y)
    (value : (ofTypeFunctor (EffectFunctor E R)).obj X) :
    ((ofTypeFunctor (EffectFunctor E R)).map f) value =
      @Functor.map (ReaderT R (Except E)) _ _ _ f value :=
  rfl

end Falkara.Simulation

translation_instance Falkara.Simulation.EffectFunctor Falkara.Simulation.EffectFunctor.map_eq

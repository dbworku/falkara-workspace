/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Binding.Effect.ExportTypeScript
import Binding.Effect.Model

/-!
# Effect Functor

The module gives the effect functor of {module}`Binding.Effect.Model` its name and its comments in
TypeScript, as a module of the package of the systems, which every kind of system in a monad takes
at the monad of Effect.

## Implementation Notes

The effect functor takes in TypeScript the type lambda whose type is {lit}`Effect.Effect` of
Effect, which takes the value, the failure, and the requirements in that order, as an effect of
Effect describes a computation that needs its requirements and either fails or succeeds.

The failure and the requirements take the type parameters {lit}`E` and {lit}`R` in TypeScript, as
Effect names them. They vary in TypeScript with the effect, as {lit}`Effect.Effect` declares them,
whereas the model reads its requirements.
-/

export_typescript Falkara.Simulation.EffectFunctor
  r"An effect functor, which maps every type to the effects that need the requirements and either
  fail with the failure or succeed with a value of the type."
  instance
    r"Gives the instance of an effect functor, which maps the value that an effect succeeds
    with."

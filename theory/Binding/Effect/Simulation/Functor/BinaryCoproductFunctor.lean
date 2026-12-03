/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Binding.Effect.ExportTypeScript
import Falkara.Simulation.Functor.BinaryCoproductFunctor

/-!
# Binary Coproduct Functor

The module gives the declarations of {module}`Falkara.Simulation.Functor.BinaryCoproductFunctor`
that the translator writes as TypeScript their names and their comments there.

## Implementation Notes

The functor takes in TypeScript the type lambda whose type is {lit}`Result.Result` of Effect, a
success of a value of the type or a failure of a value of the summand, as a coalgebra of the
functor either goes on with a value or ends with one of the summand. The summand takes the type
parameter {lit}`Summand`, as the factor of {lit}`binaryProductFunctor` takes {lit}`Factor`.
-/

export_typescript Falkara.Simulation.binaryCoproductFunctor
  r"A functor of binary coproducts, which maps every type to its binary coproduct with the
  summand."
  instance
    r"Gives the instance of a functor of binary coproducts, which maps the value of a success."

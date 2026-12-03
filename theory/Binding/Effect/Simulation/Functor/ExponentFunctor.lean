/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Binding.Effect.ExportTypeScript
import Falkara.Simulation.Functor.ExponentFunctor

/-!
# Exponent Functor

The module gives the declarations of {module}`Falkara.Simulation.Functor.ExponentFunctor` that the
translator writes as TypeScript their names and their comments there.

## Implementation Notes

The type that the exponent functor maps takes the type parameter {lit}`Exponent` in TypeScript, as
the type is the exponent of $`Y^k`. The exponent functor takes a documentation comment of its own in
TypeScript, which writes it as the type of the functor it gives at an exponent, a type whose comment
opens with an article and names the exponent as the type parameter does.
-/

export_typescript Falkara.Simulation.exponentFunctor
  r"An exponent functor, which maps every type to the functions from the exponent into the type."
  (k → "Exponent")
  instance
    r"Gives the instance of an exponent functor, which maps the result of a function."

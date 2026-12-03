/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Binding.Effect.ExportTypeScript
import Falkara.Simulation.Functor.BinaryProductFunctor

/-!
# Binary Product Functor

The module gives the declarations of {module}`Falkara.Simulation.Functor.BinaryProductFunctor` that
the translator writes as TypeScript their names and their comments there.

## Implementation Notes

The type that the curried functor maps takes the type parameter {lit}`Factor` in TypeScript, as
Jacobs builds a polynomial functor as a product of functors, whose factor the type is. The curried
functor takes a documentation comment of its own in TypeScript, which writes it as the type of the
functor it gives at a factor, a type whose comment opens with an article and names the factor as
the type parameter does.

The product takes in TypeScript the record {lit}`Product` with the fields {lit}`output` and
{lit}`next` in place of a tuple, as every coalgebra of the package gives through the product an
output and the next state, so that TypeScript tells the two apart even where they are of one type.
-/

export_typescript Falkara.Simulation.binaryProductFunctor
  r"A functor of binary products, which maps every type to its binary product with the factor."
  (X → "Factor")
  (Prod → "Product"
    r"A binary product of an output and the next state, which a coalgebra of the functor gives
    from every state.")
  (fst → "output"
    r"The output that the coalgebra gives from the state.")
  (snd → "next"
    r"The state that follows the state.")
  instance
    r"Gives the instance of a functor of binary products, which maps the next state of a
    product."

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Binding.Effect.ExportTypeScript
import Falkara.Simulation.Coalgebra

/-!
# Coalgebra

The module gives the declarations of {module}`Falkara.Simulation.Coalgebra` that the translator
writes as TypeScript their names and their comments there.
-/

export_typescript Falkara.Simulation.Coalgebra
  r"A system that gives from every state its next step, in the shape that its endofunctor sets."
  (F → "Endofunctor")
  (V → "State")
  (str → "structure"
    r"The function that gives the next step of the system from a state.")
  constructor
    r"Creates a system from the instance of its endofunctor and the function that gives its next
    step."
  primitiveConstructor
    r"Creates a system from its fields, as every other constructor and every combinator of the
    system does."
  guard
    r"Tells whether a value is a system of any kind."

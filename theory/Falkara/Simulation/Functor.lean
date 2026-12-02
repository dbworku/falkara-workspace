/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.CategoryTheory.Functor.Const

import Citation.Counterpart
import Falkara.References

/-!
# Functor

The module defines the functors, the identity functor, the composition of functors, and the curried
functor of constant functors.
-/

public section

namespace Falkara.Simulation

open Falkara.References

/-- A functor between categories, with its action on objects and its action on morphisms. -/
@[counterpart Mathlib.library CategoryTheory.Functor]
abbrev Functor := @CategoryTheory.Functor

/-- The identity functor of a category, which maps every object and every morphism to itself. -/
@[counterpart Mathlib.library CategoryTheory.Functor.id]
abbrev Functor.id := @CategoryTheory.Functor.id

/-- The composite of two functors, which applies the functor $`F` and then the functor $`G`. -/
@[counterpart Mathlib.library CategoryTheory.Functor.comp]
abbrev Functor.comp := @CategoryTheory.Functor.comp

/-- The curried functor of constant functors, which maps every type $`X` to the functor
$`Y \mapsto X`. -/
@[counterpart Mathlib.library CategoryTheory.Functor.const]
abbrev Functor.const := @CategoryTheory.Functor.const

end Falkara.Simulation

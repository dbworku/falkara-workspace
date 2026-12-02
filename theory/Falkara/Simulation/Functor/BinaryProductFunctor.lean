/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Products

import Citation.Counterpart
import Falkara.References

/-!
# Binary Product Functor

The module defines the curried functor of binary products.
-/

public section

namespace Falkara.Simulation

open Falkara.References

/-- The curried functor of binary products, which maps every type $`X` to the functor
$`Y \mapsto X \times Y`.

{name}`CategoryTheory.Limits.Types.binaryProductFunctor` -/
@[counterpart Mathlib.library CategoryTheory.Limits.Types.binaryProductFunctor]
abbrev binaryProductFunctor := @CategoryTheory.Limits.Types.binaryProductFunctor

end Falkara.Simulation

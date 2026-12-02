/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Control.Basic

import Citation.Counterpart
import Falkara.References

/-!
# Binary Coproduct Functor

The module defines the functor of binary coproducts with a summand, which maps every type $`Y` to
the binary coproduct $`B + Y`, as the functor of the type constructor {lit}`Sum B` gives it.

## Implementation Notes

Mathlib states the binary coproducts of types as colimits and gives no functor of them on types, so
the module takes the functor of the type constructor {lit}`Sum B`, whose objects are the coproducts
of Jacobs, a value of the summand or a value of the type.
-/

public section

namespace Falkara.Simulation

open Falkara.References

universe u

/-- The functor of binary coproducts with a summand $`B`, which maps every type $`Y` to the
binary coproduct $`B + Y`.

{name}`CategoryTheory.ofTypeFunctor` -/
@[counterpart Mathlib.library CategoryTheory.ofTypeFunctor]
abbrev binaryCoproductFunctor (Summand : Type u) : CategoryTheory.Functor (Type u) (Type u) :=
  CategoryTheory.ofTypeFunctor (Sum Summand)

end Falkara.Simulation

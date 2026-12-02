/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.CategoryTheory.Yoneda

/-!
# Exponent Functor

The module defines the exponent functor, which maps every type $`k` to the functor
$`Y \mapsto (k \to Y)`, the exponent $`Y^k`.
-/

public section

namespace Falkara.Simulation

/-- The exponent functor, which maps every type $`k` to the functor $`Y \mapsto (k \to Y)`.

{name}`CategoryTheory.coyoneda` -/
abbrev exponentFunctor := @CategoryTheory.coyoneda

end Falkara.Simulation

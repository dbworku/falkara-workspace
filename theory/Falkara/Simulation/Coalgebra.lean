/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.CategoryTheory.Endofunctor.Algebra

import Citation.Counterpart
import Falkara.References

/-!
# Coalgebra

The module defines the coalgebras of an endofunctor.
-/

public section

namespace Falkara.Simulation

open Falkara.References

/-- A coalgebra of an endofunctor, a carrier with a structure morphism into the object to which the
endofunctor maps the carrier.

{name}`CategoryTheory.Endofunctor.Coalgebra` -/
@[counterpart Mathlib.library CategoryTheory.Endofunctor.Coalgebra]
abbrev Coalgebra := @CategoryTheory.Endofunctor.Coalgebra

end Falkara.Simulation

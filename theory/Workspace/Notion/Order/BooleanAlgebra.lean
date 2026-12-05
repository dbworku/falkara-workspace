/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.Order.BooleanAlgebra.Defs

/-!
# Boolean Algebra

The module defines the Boolean algebra of the booleans.
-/

public section

namespace Workspace.Notion.Order

/-- The Boolean algebra of the booleans.

{name}`Bool.instBooleanAlgebra` -/
abbrev booleanAlgebraOfBooleans := @Bool.instBooleanAlgebra

end Workspace.Notion.Order

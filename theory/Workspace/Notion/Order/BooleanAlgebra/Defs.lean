/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.Order.BooleanAlgebra.Defs

/-!
# Definitions

The module defines the notions of {lit}`Mathlib.Order.BooleanAlgebra.Defs` that the boxes build on.
-/

public section

namespace Workspace.Notion

/-- The Boolean algebra of the booleans.

{name}`Bool.instBooleanAlgebra` -/
abbrev Bool.instanceBooleanAlgebra := @_root_.Bool.instBooleanAlgebra

end Workspace.Notion

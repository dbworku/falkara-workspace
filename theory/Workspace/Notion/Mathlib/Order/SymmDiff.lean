/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.Order.SymmDiff

/-!
# Symmetric Difference

The module defines the notions of {lit}`Mathlib.Order.SymmDiff` that the boxes build on.
-/

public section

namespace Workspace.Notion

/-- The symmetric difference of two elements, the elements of either but not of both.

{name}`symmDiff` -/
abbrev symmetricDifference := @_root_.symmDiff

/-- The Heyting bi-implication of two elements, the implication of each by the other.

{name}`bihimp` -/
abbrev biHeytingImplication := @_root_.bihimp

end Workspace.Notion

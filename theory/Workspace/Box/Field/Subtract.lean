/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Workspace.Notion.Init.Prelude

/-!
# Subtract

The module defines the box Subtract.
-/

public section

namespace Workspace.Box.Field

/-- The difference of two rational numbers, the subtraction of their field.

{name}`HSub.hSub` -/
abbrev subtract (first second : Rat) : Rat :=
  Workspace.Notion.HeterogeneousSubtraction.heterogeneousSubtraction first second

/-- Three subtracted from one is negative two. -/
theorem one_subtract_three_eq_neg_two : subtract 1 3 = -2 := by decide +kernel

end Workspace.Box.Field

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Workspace.Notion.Init.Prelude

/-!
# Divide

The module defines the box Divide.
-/

public section

namespace Workspace.Box.Field

/-- The quotient of two rational numbers, the division of their field, which is 0 where the divisor
is 0.

{name}`HDiv.hDiv` -/
abbrev divide (first second : Rat) : Rat :=
  Workspace.Notion.HeterogeneousDivision.heterogeneousDivision first second

/-- Six divided by three is two. -/
theorem six_divide_three_eq_two : divide 6 3 = 2 := by decide +kernel

/-- One divided by zero is zero. -/
theorem one_divide_zero_eq_zero : divide 1 0 = 0 := by decide +kernel

end Workspace.Box.Field

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Workspace.Notion.Init.Prelude

/-!
# At Most

The module defines the box At most.
-/

public section

namespace Workspace.Box.LinearOrder

/-- Whether the first rational number is at most the second.

{name}`LE.le` -/
abbrev atMost (first second : Rat) : Bool :=
  Workspace.Notion.Decidable.decide (Workspace.Notion.LessEqual.lessEqual first second)

/-- One is at most one. -/
theorem one_atMost_one : atMost 1 1 = true := by decide +kernel

/-- Two is not at most one. -/
theorem two_atMost_one : atMost 2 1 = false := by decide +kernel

end Workspace.Box.LinearOrder

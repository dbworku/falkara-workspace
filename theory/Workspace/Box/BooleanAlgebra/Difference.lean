/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.Order.BooleanAlgebra.Defs
public import Workspace.Notion.Init.Core

/-!
# Difference

The module defines the box Difference.
-/

public section

namespace Workspace.Box.BooleanAlgebra

/-- Whether the first boolean holds and the second does not, their difference.

{name}`SDiff.sdiff` -/
abbrev difference (first second : Bool) : Bool :=
  Workspace.Notion.SetDifference.setDifference first second

/-- False without a boolean is false.

{name}`bot_sdiff` -/
theorem false_difference (second : Bool) : difference false second = false := by
  cases second <;> rfl

/-- True without a boolean is the negation of the boolean.

{name}`top_sdiff'` -/
theorem true_difference (second : Bool) : difference true second = !second := by
  cases second <;> rfl

end Workspace.Box.BooleanAlgebra

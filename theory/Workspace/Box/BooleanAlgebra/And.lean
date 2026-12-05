/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Workspace.Notion.Init.Prelude

/-!
# And

The module defines the box And.
-/

public section

namespace Workspace.Box.BooleanAlgebra

/-- Whether both booleans hold, their conjunction.

{name}`Min.min` -/
abbrev and (first second : Bool) : Bool :=
  Workspace.Notion.Minimum.minimum first second

/-- False and a boolean is false.

{name}`Bool.false_and` -/
theorem false_and (second : Bool) : and false second = false := by
  cases second <;> rfl

/-- True and a boolean is the boolean.

{name}`Bool.true_and` -/
theorem true_and (second : Bool) : and true second = second := by
  cases second <;> rfl

end Workspace.Box.BooleanAlgebra

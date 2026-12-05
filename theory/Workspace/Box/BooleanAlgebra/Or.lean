/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Workspace.Notion.Init.Prelude

/-!
# Or

The module defines the box Or.
-/

public section

namespace Workspace.Box.BooleanAlgebra

/-- Whether either boolean holds, their disjunction.

{name}`Max.max` -/
abbrev or (first second : Bool) : Bool :=
  Workspace.Notion.Maximum.maximum first second

/-- False or a boolean is the boolean.

{name}`Bool.false_or` -/
theorem false_or (second : Bool) : or false second = second := by
  cases second <;> rfl

/-- True or a boolean is true.

{name}`Bool.true_or` -/
theorem true_or (second : Bool) : or true second = true := by
  cases second <;> rfl

end Workspace.Box.BooleanAlgebra

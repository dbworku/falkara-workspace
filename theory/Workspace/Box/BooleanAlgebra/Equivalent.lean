/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Workspace.Notion.Mathlib.Order.SymmDiff

/-!
# Equivalent

The module defines the box Equivalent.
-/

public section

namespace Workspace.Box.BooleanAlgebra

/-- Whether the booleans both hold or neither does, their equivalence.

{name}`bihimp` -/
abbrev equivalent (first second : Bool) : Bool :=
  Workspace.Notion.biHeytingImplication first second

/-- True is equivalent to a boolean exactly where the boolean holds.

{name}`true_iff` -/
theorem true_equivalent (second : Bool) : equivalent true second = second := by
  cases second <;> rfl

/-- False is equivalent to a boolean exactly where the boolean does not hold.

{name}`false_iff` -/
theorem false_equivalent (second : Bool) : equivalent false second = !second := by
  cases second <;> rfl

end Workspace.Box.BooleanAlgebra

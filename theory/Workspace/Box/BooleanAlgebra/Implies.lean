/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.Order.BooleanAlgebra.Defs
public import Workspace.Notion.Mathlib.Order.Notation

/-!
# Implies

The module defines the box Implies.
-/

public section

namespace Workspace.Box.BooleanAlgebra

/-- Whether the first boolean implies the second, their material implication.

{name}`HImp.himp` -/
abbrev implies (first second : Bool) : Bool :=
  Workspace.Notion.HeytingImplication.heytingImplication first second

/-- False implies every boolean.

{name}`false_implies` -/
theorem false_implies (second : Bool) : implies false second = true := by
  cases second <;> rfl

/-- True implies a boolean exactly where the boolean holds.

{name}`true_implies` -/
theorem true_implies (second : Bool) : implies true second = second := by
  cases second <;> rfl

end Workspace.Box.BooleanAlgebra

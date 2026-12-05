/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Workspace.Notion.Order.BooleanAlgebra.Defs
public import Workspace.Notion.Order.Notation

/-!
# Not

The module defines the box Not.
-/

public section

namespace Workspace.Box.BooleanAlgebra

/-- Whether a boolean does not hold, its negation.

{name}`Compl.compl` -/
abbrev not (value : Bool) : Bool :=
  @Workspace.Notion.Complement.complement Bool
    Workspace.Notion.Bool.instanceBooleanAlgebra.toCompl value

/-- Not of true is false.

{name}`Bool.not_true` -/
theorem not_true : not true = false := rfl

/-- Not of false is true.

{name}`Bool.not_false` -/
theorem not_false : not false = true := rfl

end Workspace.Box.BooleanAlgebra

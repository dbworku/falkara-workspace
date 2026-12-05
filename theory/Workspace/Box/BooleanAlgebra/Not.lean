/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Workspace.Notion.Order.BooleanAlgebra
public import Workspace.Notion.Order.Complement

/-!
# Not

The module defines the box Not.
-/

public section

namespace Workspace.Box.BooleanAlgebra

/-- Whether a boolean does not hold, its negation.

{name}`Compl.compl` -/
abbrev not (value : Bool) : Bool :=
  @Workspace.Notion.Order.complement Bool
    Workspace.Notion.Order.booleanAlgebraOfBooleans.toCompl value

end Workspace.Box.BooleanAlgebra

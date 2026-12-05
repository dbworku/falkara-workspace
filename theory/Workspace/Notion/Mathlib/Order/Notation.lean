/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.Order.Notation

/-!
# Notation

The module defines the notions of {lit}`Mathlib.Order.Notation` that the boxes build on.
-/

public section

namespace Workspace.Notion

/-- The complement of an element.

{name}`Compl.compl` -/
abbrev Complement.complement := @_root_.Compl.compl

/-- The Heyting implication of two elements.

{name}`HImp.himp` -/
abbrev HeytingImplication.heytingImplication := @_root_.HImp.himp

end Workspace.Notion

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.Init  -- shake: keep

/-!
# Core

The module defines the notions of {lit}`Init.Core` that the boxes build on.
-/

public section

namespace Workspace.Notion

/-- The set difference of two elements.

{name}`SDiff.sdiff` -/
abbrev SetDifference.setDifference := @_root_.SDiff.sdiff

end Workspace.Notion

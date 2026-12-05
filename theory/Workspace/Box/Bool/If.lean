/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Workspace.Notion.Init.Prelude

/-!
# If

The module defines the box If.
-/

public section

namespace Workspace.Box.Bool

/-- The first of two rational numbers where a condition holds, and the second where it does not.

{name}`cond` -/
abbrev «if» (condition : _root_.Bool) («then» otherwise : Rat) : Rat :=
  Workspace.Notion.conditional condition «then» otherwise

/-- If true gives the first rational number.

{name}`cond_true` -/
theorem if_true («then» otherwise : Rat) : «if» true «then» otherwise = «then» := rfl

/-- If false gives the second rational number.

{name}`cond_false` -/
theorem if_false («then» otherwise : Rat) : «if» false «then» otherwise = otherwise := rfl

end Workspace.Box.Bool

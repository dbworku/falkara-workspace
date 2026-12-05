/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.Init  -- shake: keep

/-!
# Prelude

The module defines the notions of {lit}`Init.Prelude` that the boxes build on.
-/

public section

namespace Workspace.Notion

/-- The sum of two values.

{name}`HAdd.hAdd` -/
abbrev HeterogeneousAddition.heterogeneousAddition := @_root_.HAdd.hAdd

/-- The difference of two values.

{name}`HSub.hSub` -/
abbrev HeterogeneousSubtraction.heterogeneousSubtraction := @_root_.HSub.hSub

/-- The product of two values.

{name}`HMul.hMul` -/
abbrev HeterogeneousMultiplication.heterogeneousMultiplication := @_root_.HMul.hMul

/-- The result of dividing one value by another.

{name}`HDiv.hDiv` -/
abbrev HeterogeneousDivision.heterogeneousDivision := @_root_.HDiv.hDiv

/-- The lesser of two values.

{name}`Min.min` -/
abbrev Minimum.minimum := @_root_.Min.min

/-- The greater of two values.

{name}`Max.max` -/
abbrev Maximum.maximum := @_root_.Max.max

/-- The less-than relation.

{name}`LT.lt` -/
abbrev LessThan.lessThan := @_root_.LT.lt

/-- The less-equal relation.

{name}`LE.le` -/
abbrev LessEqual.lessEqual := @_root_.LE.le

/-- The equality relation.

{name}`Eq` -/
abbrev Equality := @_root_.Eq

/-- The boolean of a decidable proposition, true where the proposition holds.

{name}`Decidable.decide` -/
abbrev Decidable.decide := @_root_.Decidable.decide

/-- The conditional function, the first of two values where a boolean holds and the second where it
does not.

{name}`cond` -/
abbrev conditional := @_root_.cond

end Workspace.Notion

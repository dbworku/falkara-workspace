/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Presentation.Colorimetry.Tristimulus

import Translation.Command

/-!
# Tristimulus

The module gives every function of {module}`Falkara.Presentation.Colorimetry.Tristimulus` that the
binding exports a vector: a closed declaration that applies the function to values, whose value the
kernel of Lean computes, against which a target checks the function that it writes from the
definition.

## Implementation Notes

The tristimulus values of a vector differ in every amount and in sign, so a target that swaps two
amounts, or the factor and an amount, fails its vector.
-/

@[expose] public section

namespace Falkara.Translation.Vectors.Presentation.Tristimulus

/-- The sum of two tristimulus values that differ in every amount. -/
def add : Falkara.Presentation.Tristimulus :=
  Falkara.Presentation.Tristimulus.add ⟨1, 2, 3⟩ ⟨4, -5, 6⟩

/-- The tristimulus values of three different amounts multiplied by a negative factor. -/
def scale : Falkara.Presentation.Tristimulus :=
  Falkara.Presentation.Tristimulus.scale ⟨1, -2, 3⟩ (-3)

end Falkara.Translation.Vectors.Presentation.Tristimulus

translation_vector Falkara.Presentation.Tristimulus.add
  Falkara.Translation.Vectors.Presentation.Tristimulus.add
translation_vector Falkara.Presentation.Tristimulus.scale
  Falkara.Translation.Vectors.Presentation.Tristimulus.scale

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Presentation.Colorimetry.Chromaticity

import Translation.Command

/-!
# Chromaticity

The module gives every function of {module}`Falkara.Presentation.Colorimetry.Chromaticity` that the
binding exports a vector: a closed declaration that applies the function to values, whose value the
kernel of Lean computes, against which a target checks the function that it writes from the
definition.

## Implementation Notes

The chromaticity of tristimulus values is an option, which a vector reads by its default, as the
vectors of the primitives read an option: tristimulus values whose coordinates are fractions in
lowest terms, so that a target that divides the wrong way round or by another sum fails its vector,
and tristimulus values that sum to 0, whose chromaticity is none, so that a target that gives it a
value fails its vector.
-/

@[expose] public section

namespace Falkara.Translation.Vectors.Presentation.Chromaticity

/-- The coordinate $`z` of a chromaticity whose coordinates differ. -/
def z : ℚ := Falkara.Presentation.Chromaticity.z ⟨2, -5⟩

/-- The chromaticity of tristimulus values of three different amounts. -/
def ofTristimulus : Falkara.Presentation.Chromaticity :=
  (Falkara.Presentation.Chromaticity.ofTristimulus ⟨1, 2, 3⟩).getD ⟨7, 7⟩

/-- The default of the chromaticity of tristimulus values that sum to 0, which is none. -/
def ofTristimulusZero : Falkara.Presentation.Chromaticity :=
  (Falkara.Presentation.Chromaticity.ofTristimulus ⟨1, -3, 2⟩).getD ⟨7, 7⟩

end Falkara.Translation.Vectors.Presentation.Chromaticity

translation_vector Falkara.Presentation.Chromaticity.z
  Falkara.Translation.Vectors.Presentation.Chromaticity.z
translation_vector Falkara.Presentation.Chromaticity.ofTristimulus
  Falkara.Translation.Vectors.Presentation.Chromaticity.ofTristimulus
translation_vector Falkara.Presentation.Chromaticity.ofTristimulus
  Falkara.Translation.Vectors.Presentation.Chromaticity.ofTristimulusZero

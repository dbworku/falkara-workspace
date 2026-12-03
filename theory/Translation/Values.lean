/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import all Falkara.Presentation.Colorimetry.Chromaticity
import all Falkara.Presentation.Colorimetry.Tristimulus
import Translation.Command

/-!
# Values

The module gives every value of the theory whose reduction takes the kernel of Lean long the
theorem that states it as a closed term, which a translator reads as the value in place of the
reduction of its declaration: the tristimulus values and the chromaticity coordinates of the white.

## Implementation Notes

The theorem of a value lies beside its declaration in the theory, as it states the value, and the
kernel of Lean checks it once, as the theory builds, while a translator reduces a value at every
run, a field at a time and sharing nothing between two fields.

The module imports the modules of the values with their proofs, as a module that imports a theorem
without its proof sees an axiom, which the command {lit}`translation_value` refuses.

The module lies apart from the theory, as the equations serve a translator alone, as the rules of
{lit}`Translation.Rules` and the equations of {lit}`Translation.Instances` do.
-/

translation_value Falkara.Presentation.Tristimulus.white Falkara.Presentation.Tristimulus.white_eq
translation_value Falkara.Presentation.Chromaticity.white
  Falkara.Presentation.Chromaticity.white_eq

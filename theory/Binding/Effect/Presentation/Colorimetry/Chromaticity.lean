/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Binding.Effect.ExportTypeScript
import Falkara.Presentation.Colorimetry.Chromaticity

/-!
# Chromaticity

The module gives the declarations of {module}`Falkara.Presentation.Colorimetry.Chromaticity` that
the translator writes as TypeScript their names and their comments there.
-/

export_typescript Falkara.Presentation.Chromaticity
  r"A property of a color stimulus that its chromaticity coordinates $x$ and $y$ define."
  (x
    r"The quotient of the tristimulus value $X$ and the sum $X + Y + Z$.")
  (y
    r"The quotient of the tristimulus value $Y$ and the sum $X + Y + Z$.")
  schema
    r"A schema that decodes a chromaticity from its coordinates $x$ and $y$."
  constructor
    r"Creates a chromaticity from its coordinates $x$ and $y$ without checking them."

export_typescript Falkara.Presentation.Chromaticity.z
  r"Gives the chromaticity coordinate $z$ of the chromaticity, $z = 1 - x - y$."

export_typescript Falkara.Presentation.Chromaticity.ofTristimulus
  r"Gives `none` where $X + Y + Z = 0$ and otherwise the chromaticity of the tristimulus values,
  $x = X / (X + Y + Z)$ and $y = Y / (X + Y + Z)$."

export_typescript Falkara.Presentation.Chromaticity.white
  r"The chromaticity coordinates of the white, the quotients of its tristimulus values $X$ and $Y$
  and their sum."

export_typescript Falkara.Presentation.Chromaticity.ofTristimulus_white
  r"The chromaticity of the tristimulus values of the white is the white."

export_typescript Falkara.Presentation.Chromaticity.ofTristimulus_scale
  r"The chromaticity of a factor $c \neq 0$ of units of a color stimulus is the chromaticity of
  the stimulus, as the chromaticity coordinates are quotients of the tristimulus values and their
  sum, $c\,X / (c\,X + c\,Y + c\,Z) = X / (X + Y + Z)$ and likewise for $y$."

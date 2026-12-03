/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Binding.Effect.ExportTypeScript
import Falkara.Presentation.Colorimetry.Tristimulus

/-!
# Tristimulus

The module gives the declarations of {module}`Falkara.Presentation.Colorimetry.Tristimulus` that
the translator writes as TypeScript their names and their comments there.
-/

export_typescript Falkara.Presentation.Tristimulus
  r"A triple of the amounts $X$, $Y$, and $Z$ that match the color of a color stimulus by the
  reference color stimuli $[X]$, $[Y]$, and $[Z]$ of the CIE 1931 standard colorimetric system."
  (X
    r"The amount of the reference color stimulus $[X]$.")
  (Y
    r"The amount of the reference color stimulus $[Y]$.")
  (Z
    r"The amount of the reference color stimulus $[Z]$.")
  schema
    r"A schema that decodes tristimulus values from their amounts $X$, $Y$, and $Z$."
  constructor
    r"Creates tristimulus values from their amounts $X$, $Y$, and $Z$ without checking them."

export_typescript Falkara.Presentation.Tristimulus.add
  r"Gives the tristimulus values of the additive mixture of two color stimuli as the sums of their
  amounts, $X_1 + X_2$, $Y_1 + Y_2$, and $Z_1 + Z_2$."

export_typescript Falkara.Presentation.Tristimulus.scale
  r"Gives the tristimulus values of a factor $c$ of units of a color stimulus as the products of
  the factor and its amounts, $cX$, $cY$, and $cZ$."

export_typescript Falkara.Presentation.Tristimulus.white
  r"The tristimulus values of the white, those of CIE standard illuminant D65 scaled so that their
  luminance factor $Y$ is 1, $X = \sum_{\lambda} S(\lambda)\,\bar{x}(\lambda) / \sum_{\lambda}
  S(\lambda)\,\bar{y}(\lambda)$, $Y = 1$, and $Z = \sum_{\lambda} S(\lambda)\,\bar{z}(\lambda) /
  \sum_{\lambda} S(\lambda)\,\bar{y}(\lambda)$."

export_typescript Falkara.Presentation.Tristimulus.add_comm
  r"The additive mixture of two color stimuli is the same in either order, $X_1 + X_2 = X_2 + X_1$
  and likewise for $Y$ and $Z$."

export_typescript Falkara.Presentation.Tristimulus.add_assoc
  r"The additive mixture of three color stimuli is the same in either grouping, $(X_1 + X_2) + X_3
  = X_1 + (X_2 + X_3)$ and likewise for $Y$ and $Z$."

export_typescript Falkara.Presentation.Tristimulus.scale_add
  r"A factor of units of the additive mixture of two color stimuli is the mixture of that factor
  of units of each, $c\,(X_1 + X_2) = c\,X_1 + c\,X_2$ and likewise for $Y$ and $Z$."

export_typescript Falkara.Presentation.Tristimulus.add_scale_neg_one
  r"The additive mixture of a color stimulus and $-1$ units of it has the tristimulus values of
  black, $X + (-1)\,X = 0$ and likewise for $Y$ and $Z$."

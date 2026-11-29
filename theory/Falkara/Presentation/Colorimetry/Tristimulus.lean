/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Presentation.Colorimetry.Illuminant
public import Falkara.Presentation.Colorimetry.Observer

import Falkara.Counterpart
import Falkara.References
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Ring.Rat

/-!
# Tristimulus

The module defines the tristimulus values of a color stimulus as the amounts $X$, $Y$, and $Z$ that
match the color of the stimulus by the reference color stimuli $[X]$, $[Y]$, and $[Z]$ of the CIE
1931 standard colorimetric system. The tristimulus values of a color stimulus function
$\varphi_\lambda(\lambda)$ are the sums of the products of the function and the color-matching
functions of the observer at wavelengths from 360 nm to 830 nm in steps of 1 nm. Tristimulus values
add and scale by a factor as the coordinates of a vector do, as a color equation represents a color
stimulus as a vector, so the tristimulus values of the additive mixture of two color stimulus
functions are the sums of their tristimulus values, as Grassmann's laws state. The white is the
color stimulus to which the tristimulus values of a color are normalized, those of CIE standard
illuminant D65 scaled so that their luminance factor $Y$ is 1, as that of an adapted white is.

## Implementation Notes

The tristimulus values are rational numbers of either sign, as a color equation writes a reference
color stimulus added to the side of the matched stimulus as a negative amount, and as the observer
and the illuminant hold exact rational numbers.

The sums rest on the abstract of ISO/CIE 11664-3, as the text of the standard is sold. The sums
take no factor of normalization, so the tristimulus values of a sum of color stimulus functions are
the sum of their tristimulus values.

The multiple of tristimulus values by a factor rests on the color equation, which takes an amount
as units of a reference color stimulus in a vector representation, as the vocabulary states no law
of proportionality, and the multiple of the tristimulus values of a color stimulus function rests
on the sums of the standard.

The sums pair every wavelength with the row of the observer in the same place, which a check of the
observer proves to be the row at that wavelength, as the kernel of Lean walks two lists zipped in
step, while it reaches a row by its index by walking every row before it.

Each tristimulus value is the sum of a list of products, one list for each color-matching function,
so the theorems of addition and of scaling follow from the theorems of Mathlib on the sum of a
list, `List.sum_map_add` and `List.sum_map_mul_left`.

The white follows the sums of ISO/CIE 11664-3 rather than Table 9.1 of CIE 015, which gives D65 as
$X = 95.04$, $Y = 100.00$, and $Z = 108.88$ with the chromaticity coordinates $x = 0.312\,71$ and
$y = 0.329\,03$, while the sums at 1 nm from 360 nm to 830 nm, rounded to the same places, give
$X = 95.05$, $Z = 108.88$, $x = 0.312\,73$, and $y = 0.329\,02$.

The tristimulus values of the white in lowest terms are a theorem that the kernel of Lean checks
once, as the theory builds, as the sums take the kernel seconds for every field.
-/

@[expose] public section

namespace Falkara.Presentation

/-- A triple of the amounts $X$, $Y$, and $Z$ that match the color of a color stimulus by the
reference color stimuli $[X]$, $[Y]$, and $[Z]$ of the CIE 1931 standard colorimetric system. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-045"
  (X := "17-23-038")
  (Y := "17-23-038")
  (Z := "17-23-038")
  typescript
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
      r"Creates tristimulus values from their amounts $X$, $Y$, and $Z$ without checking them."]
structure Tristimulus where
  /-- The amount of the reference color stimulus $[X]$. -/
  X : ℚ
  /-- The amount of the reference color stimulus $[Y]$. -/
  Y : ℚ
  /-- The amount of the reference color stimulus $[Z]$. -/
  Z : ℚ
  deriving DecidableEq

/-- Gives the tristimulus values of the additive mixture of two color stimuli as the sums of their
amounts, $X_1 + X_2$, $Y_1 + Y_2$, and $Z_1 + Z_2$. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-040"
  typescript
    r"Gives the tristimulus values of the additive mixture of two color stimuli as the sums of their
    amounts, $X_1 + X_2$, $Y_1 + Y_2$, and $Z_1 + Z_2$."]
def Tristimulus.add (first second : Tristimulus) : Tristimulus :=
  ⟨first.X + second.X, first.Y + second.Y, first.Z + second.Z⟩

/-- Gives the tristimulus values of a factor $c$ of units of a color stimulus as the products of the
factor and its amounts, $cX$, $cY$, and $cZ$. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-040"
  typescript
    r"Gives the tristimulus values of a factor $c$ of units of a color stimulus as the products of
    the factor and its amounts, $cX$, $cY$, and $cZ$."]
def Tristimulus.scale (tristimulus : Tristimulus) (factor : ℚ) : Tristimulus :=
  ⟨factor * tristimulus.X, factor * tristimulus.Y, factor * tristimulus.Z⟩

/-- Gives the tristimulus values of a color stimulus function $\varphi_\lambda(\lambda)$ as the sums
over the wavelengths $\lambda$ from 360 nm to 830 nm,
$X = \sum_{\lambda} \varphi_\lambda(\lambda)\,\bar{x}(\lambda)\,\Delta\lambda$,
$Y = \sum_{\lambda} \varphi_\lambda(\lambda)\,\bar{y}(\lambda)\,\Delta\lambda$, and
$Z = \sum_{\lambda} \varphi_\lambda(\lambda)\,\bar{z}(\lambda)\,\Delta\lambda$ with
$\Delta\lambda = 1\,\mathrm{nm}$. -/
@[counterpart CIE.tristimulusValues "Abstract"]
def Tristimulus.ofColorStimulusFunction (colorStimulusFunction : (wavelength : Wavelength) → ℚ) :
    Tristimulus :=
  let pairs := wavelengths.zip observer
  ⟨(pairs.map fun pair ↦ colorStimulusFunction pair.1 * pair.2.xBar).sum,
    (pairs.map fun pair ↦ colorStimulusFunction pair.1 * pair.2.yBar).sum,
    (pairs.map fun pair ↦ colorStimulusFunction pair.1 * pair.2.zBar).sum⟩

/-- The tristimulus values of the white, those of CIE standard illuminant D65 scaled so that their
luminance factor $Y$ is 1,
$X = \sum_{\lambda} S(\lambda)\,\bar{x}(\lambda) / \sum_{\lambda} S(\lambda)\,\bar{y}(\lambda)$,
$Y = 1$, and
$Z = \sum_{\lambda} S(\lambda)\,\bar{z}(\lambda) / \sum_{\lambda} S(\lambda)\,\bar{y}(\lambda)$. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-081"
  typescript
    r"The tristimulus values of the white, those of CIE standard illuminant D65 scaled so that their
    luminance factor $Y$ is 1, $X = \sum_{\lambda} S(\lambda)\,\bar{x}(\lambda) / \sum_{\lambda}
    S(\lambda)\,\bar{y}(\lambda)$, $Y = 1$, and $Z = \sum_{\lambda} S(\lambda)\,\bar{z}(\lambda) /
    \sum_{\lambda} S(\lambda)\,\bar{y}(\lambda)$."]
def Tristimulus.white : Tristimulus :=
  (Tristimulus.ofColorStimulusFunction relativeSpectralPowerAt).scale
    (Tristimulus.ofColorStimulusFunction relativeSpectralPowerAt).Y⁻¹

namespace Tristimulus

/-- The tristimulus values of the white in lowest terms. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-081"]
theorem white_eq : Tristimulus.white =
    ⟨71740714395483087745 / 75479154764200873016, 1,
      10272984088266781770 / 9434894345525109127⟩ := by
  decide +kernel

/-- The additive mixture of two color stimuli is the same in either order,
$X_1 + X_2 = X_2 + X_1$ and likewise for $Y$ and $Z$. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-040"
  typescript
    r"The additive mixture of two color stimuli is the same in either order, $X_1 + X_2 = X_2 + X_1$
    and likewise for $Y$ and $Z$."]
theorem add_comm (first second : Tristimulus) : first.add second = second.add first := by
  simp only [Tristimulus.add, Tristimulus.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The additive mixture of three color stimuli is the same in either grouping,
$(X_1 + X_2) + X_3 = X_1 + (X_2 + X_3)$ and likewise for $Y$ and $Z$. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-040"
  typescript
    r"The additive mixture of three color stimuli is the same in either grouping, $(X_1 + X_2) + X_3
    = X_1 + (X_2 + X_3)$ and likewise for $Y$ and $Z$."]
theorem add_assoc (first second third : Tristimulus) :
    (first.add second).add third = first.add (second.add third) := by
  simp only [Tristimulus.add, Tristimulus.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- A factor of units of the additive mixture of two color stimuli is the mixture of that factor of
units of each, $c\,(X_1 + X_2) = c\,X_1 + c\,X_2$ and likewise for $Y$ and $Z$. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-040"
  typescript
    r"A factor of units of the additive mixture of two color stimuli is the mixture of that factor
    of units of each, $c\,(X_1 + X_2) = c\,X_1 + c\,X_2$ and likewise for $Y$ and $Z$."]
theorem scale_add (first second : Tristimulus) (factor : ℚ) :
    (first.add second).scale factor = (first.scale factor).add (second.scale factor) := by
  simp only [Tristimulus.add, Tristimulus.scale, Tristimulus.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The additive mixture of a color stimulus and $-1$ units of it has the tristimulus values of
black, $X + (-1)\,X = 0$ and likewise for $Y$ and $Z$. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-040"
  typescript
    r"The additive mixture of a color stimulus and $-1$ units of it has the tristimulus values of
    black, $X + (-1)\,X = 0$ and likewise for $Y$ and $Z$."]
theorem add_scale_neg_one (tristimulus : Tristimulus) :
    tristimulus.add (tristimulus.scale (-1)) = ⟨0, 0, 0⟩ := by
  simp only [Tristimulus.add, Tristimulus.scale, Tristimulus.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-- The tristimulus values of the additive mixture of two color stimulus functions are the sums of
their tristimulus values, $X(\varphi_1 + \varphi_2) = X(\varphi_1) + X(\varphi_2)$ and likewise for
$Y$ and $Z$. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-033"]
theorem ofColorStimulusFunction_add (first second : (wavelength : Wavelength) → ℚ) :
    Tristimulus.ofColorStimulusFunction (fun wavelength ↦ first wavelength + second wavelength) =
      (Tristimulus.ofColorStimulusFunction first).add
        (Tristimulus.ofColorStimulusFunction second) := by
  simp only [Tristimulus.ofColorStimulusFunction, Tristimulus.add, add_mul, List.sum_map_add]

/-- The tristimulus values of a color stimulus function multiplied by a factor $c$ are the products
of the factor and its tristimulus values, $X(c\,\varphi) = c\,X(\varphi)$ and likewise for $Y$ and
$Z$. -/
@[counterpart CIE.tristimulusValues "Abstract"]
theorem ofColorStimulusFunction_scale
    (colorStimulusFunction : (wavelength : Wavelength) → ℚ) (factor : ℚ) :
    Tristimulus.ofColorStimulusFunction
        (fun wavelength ↦ factor * colorStimulusFunction wavelength) =
      (Tristimulus.ofColorStimulusFunction colorStimulusFunction).scale factor := by
  simp only [Tristimulus.ofColorStimulusFunction, Tristimulus.scale, mul_assoc,
    List.sum_map_mul_left]

end Tristimulus

end Falkara.Presentation

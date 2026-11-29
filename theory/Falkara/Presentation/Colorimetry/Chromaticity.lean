/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Presentation.Colorimetry.Tristimulus
public import Falkara.Presentation.Rational
public import Mathlib.Data.Option.NAry

import Falkara.Counterpart
import Falkara.References

/-!
# Chromaticity

The module defines the chromaticity of a color stimulus by the chromaticity coordinates $x$, $y$,
and $z$, the quotients of the tristimulus values $X$, $Y$, and $Z$ and their sum $X + Y + Z$. The
three coordinates sum to 1, so the coordinates $x$ and $y$ define the chromaticity.

## Implementation Notes

The chromaticity holds the coordinates $x$ and $y$ alone and gives $z$ as $1 - x - y$, so every
pair of rational numbers is a chromaticity, and the three coordinates of every chromaticity sum
to 1.

The chromaticity of tristimulus values that sum to 0 is `none`, as a quotient by 0 is undefined.
The quotient that gives none there is `Rat.div?`, and the chromaticity of both quotients is their
binary map, `Option.map₂`, so the chromaticity holds no condition, and a theorem states it as the
condition on the sum.

The chromaticity coordinates of the white in lowest terms are a theorem that the kernel of Lean
checks once, as the theory builds, as the tristimulus values of the white take the kernel seconds
for every field, and the white is the chromaticity of the tristimulus values of the white.
-/

@[expose] public section

namespace Falkara.Presentation

/-- A property of a color stimulus that its chromaticity coordinates $x$ and $y$ define. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-052"
  (x := "17-23-053")
  (y := "17-23-053")
  typescript
    r"A property of a color stimulus that its chromaticity coordinates $x$ and $y$ define."
    (x
      r"The quotient of the tristimulus value $X$ and the sum $X + Y + Z$.")
    (y
      r"The quotient of the tristimulus value $Y$ and the sum $X + Y + Z$.")
    schema
      r"A schema that decodes a chromaticity from its coordinates $x$ and $y$."
    constructor
      r"Creates a chromaticity from its coordinates $x$ and $y$ without checking them."]
structure Chromaticity where
  /-- The quotient of the tristimulus value $X$ and the sum $X + Y + Z$. -/
  x : ℚ
  /-- The quotient of the tristimulus value $Y$ and the sum $X + Y + Z$. -/
  y : ℚ
  deriving DecidableEq

/-- Gives the chromaticity coordinate $z$ of the chromaticity, $z = 1 - x - y$. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-053"
  typescript
    r"Gives the chromaticity coordinate $z$ of the chromaticity, $z = 1 - x - y$."]
def Chromaticity.z (chromaticity : Chromaticity) : ℚ :=
  1 - chromaticity.x - chromaticity.y

/-- Gives `none` where $X + Y + Z = 0$ and otherwise the chromaticity of the tristimulus values,
$x = X / (X + Y + Z)$ and $y = Y / (X + Y + Z)$. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-053"
  typescript
    r"Gives `none` where $X + Y + Z = 0$ and otherwise the chromaticity of the tristimulus values,
    $x = X / (X + Y + Z)$ and $y = Y / (X + Y + Z)$."]
def Chromaticity.ofTristimulus (tristimulus : Tristimulus) : Option Chromaticity :=
  Option.map₂ (fun x y ↦ ⟨x, y⟩)
    (Rat.div? tristimulus.X (tristimulus.X + tristimulus.Y + tristimulus.Z))
    (Rat.div? tristimulus.Y (tristimulus.X + tristimulus.Y + tristimulus.Z))

/-- The chromaticity coordinates of the white, the quotients of its tristimulus values $X$ and $Y$
and their sum. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-053"
  typescript
    r"The chromaticity coordinates of the white, the quotients of its tristimulus values $X$ and $Y$
    and their sum."]
def Chromaticity.white : Chromaticity :=
  ⟨Tristimulus.white.X / (Tristimulus.white.X + Tristimulus.white.Y + Tristimulus.white.Z),
    Tristimulus.white.Y / (Tristimulus.white.X + Tristimulus.white.Y + Tristimulus.white.Z)⟩

namespace Chromaticity

/-- The chromaticity of tristimulus values is none where they sum to 0, and otherwise the quotients
of $X$ and of $Y$ and the sum. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-053"]
theorem ofTristimulus_eq (tristimulus : Tristimulus) :
    Chromaticity.ofTristimulus tristimulus =
      if tristimulus.X + tristimulus.Y + tristimulus.Z = 0 then none
      else some ⟨tristimulus.X / (tristimulus.X + tristimulus.Y + tristimulus.Z),
        tristimulus.Y / (tristimulus.X + tristimulus.Y + tristimulus.Z)⟩ := by
  unfold Chromaticity.ofTristimulus Rat.div?
  split <;> rfl

/-- The chromaticity coordinates of the white in lowest terms. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-053"]
theorem white_eq : Chromaticity.white =
    ⟨71740714395483087745 / 229403741865818214921,
      75479154764200873016 / 229403741865818214921⟩ := by
  decide +kernel

/-- The chromaticity of the tristimulus values of the white is the white. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-053"
  typescript
    r"The chromaticity of the tristimulus values of the white is the white."]
theorem ofTristimulus_white :
    Chromaticity.ofTristimulus Tristimulus.white = some Chromaticity.white := by
  rw [Chromaticity.white_eq, Tristimulus.white_eq]
  decide +kernel

/-- The chromaticity of a factor $c \neq 0$ of units of a color stimulus is the chromaticity of the
stimulus, as the chromaticity coordinates are quotients of the tristimulus values and their sum,
$c\,X / (c\,X + c\,Y + c\,Z) = X / (X + Y + Z)$ and likewise for $y$. -/
@[counterpart CIE.internationalLightingVocabulary "17-23-053"
  typescript
    r"The chromaticity of a factor $c \neq 0$ of units of a color stimulus is the chromaticity of
    the stimulus, as the chromaticity coordinates are quotients of the tristimulus values and their
    sum, $c\,X / (c\,X + c\,Y + c\,Z) = X / (X + Y + Z)$ and likewise for $y$."]
theorem ofTristimulus_scale (tristimulus : Tristimulus) (factor : ℚ)
    (nonzero : factor ≠ 0) :
    Chromaticity.ofTristimulus (tristimulus.scale factor) =
      Chromaticity.ofTristimulus tristimulus := by
  rw [Chromaticity.ofTristimulus_eq, Chromaticity.ofTristimulus_eq]
  unfold Tristimulus.scale
  simp only
  split <;> split
  · rfl
  · grind
  · grind
  · simp only [Option.some.injEq, Chromaticity.mk.injEq]
    constructor <;> grind

end Chromaticity

end Falkara.Presentation

module

public import Falkara.Presentation.Colorimetry.Chromaticity

/-!
# Chromaticity

The module defines the checks of the chromaticity against the vocabulary of the CIE, CIE 015, and
CSS Color 4. The first check compares the coordinate $`z = 1 - x - y` of the chromaticity with the
quotient of the tristimulus value $`Z` and the sum $`X + Y + Z`. The second compares the
chromaticity coordinates of the white, rounded as Table 9.1 of CIE 015 rounds them, with the values
that the theory sets beside those of the table. The third compares the chromaticity coordinates of
the white, rounded to four decimal places, with the white point of D65 that CSS Color 4 gives.

## Implementation Notes

The check of the white is proved by {tactic}`decide +kernel`, as {tactic}`native_decide` proves
every statement by an axiom of its own, which asserts the result the compiler computes and lies
beyond {name}`propext`, {name}`Classical.choice`, and {name}`Quot.sound`.
-/

public section

namespace Falkara.Presentation

/-- The coordinate $`z` of the chromaticity of tristimulus values is the quotient of $`Z` and the
sum of the values, $`z = Z / (X + Y + Z)`.

[{cite "cie2020ilv"}[17-23-053]](https://cie.co.at/eilvterm/17-23-053) -/
theorem Chromaticity.z_eq_of_ofTristimulus_eq_some {tristimulus : Tristimulus}
    {chromaticity : Chromaticity}
    (ofTristimulus_eq_some : Chromaticity.ofTristimulus tristimulus = some chromaticity) :
    chromaticity.z = tristimulus.Z / (tristimulus.X + tristimulus.Y + tristimulus.Z) := by
  rw [Chromaticity.ofTristimulus_eq] at ofTristimulus_eq_some
  split at ofTristimulus_eq_some
  · contradiction
  · cases ofTristimulus_eq_some
    unfold Chromaticity.z
    grind

/-- The chromaticity coordinates of the white round to $`x = 0.312\,73` and $`y = 0.329\,02` at
five decimal places, where Table 9.1 of CIE 015 gives $`x = 0.312\,71` and $`y = 0.329\,03`.

[{cite "cie2018colorimetry"}[Table 9.1]](https://doi.org/10.25039/TR.015.2018) -/
theorem Chromaticity.ofTristimulus_white_rounded :
    (Chromaticity.ofTristimulus Tristimulus.white).map (fun chromaticity ↦
      ((chromaticity.x * 100000 + 1 / 2).floor, (chromaticity.y * 100000 + 1 / 2).floor)) =
      some (31273, 32902) := by
  decide +kernel

/-- The chromaticity coordinates of the white round to $`x = 0.3127` and $`y = 0.3290` at four
decimal places, the white point of D65 that CSS Color 4 gives.

[{cite "w3c2026css"}[d65]](https://www.w3.org/TR/2026/CRD-css-color-4-20261103/#d65) -/
theorem Chromaticity.white_rounded :
    ((Chromaticity.white.x * 10000 + 1 / 2).floor, (Chromaticity.white.y * 10000 + 1 / 2).floor) =
      (3127, 3290) := by
  rw [Chromaticity.white_eq]
  decide +kernel

end Falkara.Presentation

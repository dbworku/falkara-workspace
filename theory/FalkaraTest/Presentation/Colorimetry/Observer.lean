module

public import Falkara.Presentation.Colorimetry.Observer
public import Falkara.Presentation.Colorimetry.Wavelength

/-!
# Observer

The module defines the checks of the observer against the data table of the CIE 1931 standard
colorimetric observer. The checks compare the sum of the wavelengths $`\lambda`, the sum of the
values of each color-matching function $`\bar{x}`, $`\bar{y}`, and $`\bar{z}`, and the values at
one sample wavelength with the validation values of the data table, and the wavelengths with the
range and the step that the data table gives. A last check finds that pairing the wavelengths in
order with the rows of the observer, as {lit}`Tristimulus.ofColorStimulusFunction` pairs them,
pairs each wavelength with the row at that wavelength.

## Implementation Notes

The checks are proved by {tactic}`decide +kernel`, as {tactic}`decide` reaches the maximum
recursion depth of the elaborator on 471 rows and {tactic}`native_decide` proves every statement by
an axiom of its own, which asserts the result the compiler computes and lies beyond
{name}`propext`, {name}`Classical.choice`, and {name}`Quot.sound`.
-/

public section

namespace Falkara.Presentation

/-- The sum of the wavelengths and the sum of the values of each color-matching function equal the
validation values of the data table, $`\sum \lambda = 280\,245\,\mathrm{nm}`,
$`\sum \bar{x}(\lambda) = 106.865\,469\,489\,595`,
$`\sum \bar{y}(\lambda) = 106.856\,917\,101\,171\,9`, and
$`\sum \bar{z}(\lambda) = 106.892\,251\,278\,636`.

[{cite "cie2019colour"}[sumOfColumns]](https://doi.org/10.25039/CIE.DS.xvudnb9b) -/
theorem observer_sumOfColumns :
    observer.foldl (fun sum coefficients ↦ sum + coefficients.wavelength) 0 = 280245 ∧
      observer.foldl (fun sum coefficients ↦ sum + coefficients.xBar) 0 = 106.865469489595 ∧
      observer.foldl (fun sum coefficients ↦ sum + coefficients.yBar) 0 = 106.8569171011719 ∧
      observer.foldl (fun sum coefficients ↦ sum + coefficients.zBar) 0 = 106.892251278636 := by
  decide +kernel

/-- The values at the sample wavelength equal the validation values of the data table,
$`(\bar{x}, \bar{y}, \bar{z})(479\,\mathrm{nm}) = (0.104\,297\,9, 0.133\,452\,8, 0.856\,619\,3)`.

[{cite "cie2019colour"}[sampleRow]](https://doi.org/10.25039/CIE.DS.xvudnb9b) -/
theorem observer_sampleRow :
    observer[119]? = some ⟨479, 0.104297900000, 0.1334528000000, 0.856619300000⟩ := by
  decide +kernel

/-- The wavelengths of the observer run from 360 nm to 830 nm in steps of 1 nm,
$`\lambda_i = (360 + i)\,\mathrm{nm}` for $`i = 0, \ldots, 470`.

[{cite "cie2019colour"}[lambda]](https://doi.org/10.25039/CIE.DS.xvudnb9b) -/
theorem observer_wavelengths :
    observer.map (·.wavelength) = (List.range 471).map (360 + ·) := by
  decide +kernel

/-- The wavelengths $`w_i` from 360 nm to 830 nm and the rows of the observer are equal in
number, and pairing the wavelengths in order with the rows pairs each wavelength with the row at
that wavelength, $`w_i = \lambda_i` for $`i = 0, \ldots, 470`.

[{cite "cie2019colour"}[lambda]](https://doi.org/10.25039/CIE.DS.xvudnb9b) -/
theorem wavelengths_zip_observer :
    wavelengths.length = observer.length ∧
      (wavelengths.zip observer).all fun pair ↦ pair.2.wavelength = pair.1.val := by
  decide +kernel

end Falkara.Presentation

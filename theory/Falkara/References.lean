/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Citation.Citation

/-!
# References

The module defines every work that the theory cites, each as a declaration that the attribute
`counterpart` and the comments of the modules name.

## Implementation Notes

Every work lies in the namespace of its author, in upper camel case with an acronym as a group,
such as `CIE` or `Jacobs`, the first author where the work has several, and is named after the
words of its title that tell the work apart, in lower camel case, as a value of Lean is, such as
`CIE.colorMatchingFunctions`. The name is a name of Lean that the attribute `counterpart` resolves
rather than a citation key of a bibliography, so it follows the naming of Mathlib, and leaves the
year to the record of the work.
-/

public section

namespace Falkara.References

/-- The technical report of the CIE that gives its recommendations on colorimetry, with the
colorimetric data of the CIE illuminants. -/
def CIE.colorimetry : Citation.Work where
  author := "CIE"
  title := "CIE 015:2018 Colorimetry, 4th Edition"
  year := 2018
  publisher := some "International Commission on Illumination (CIE), Vienna, AT"
  doi := some "10.25039/TR.015.2018"

/-- The data table of the color-matching functions of the CIE 1931 standard colorimetric
observer. -/
def CIE.colorMatchingFunctions : Citation.Work where
  author := "CIE"
  title := "Colour-matching functions of CIE 1931 standard colorimetric observer"
  year := 2019
  publisher := some "International Commission on Illumination (CIE), Vienna, AT"
  doi := some "10.25039/CIE.DS.xvudnb9b"
  license := some "CC BY-SA 4.0"
  files := [
    { name := "CIE_xyz_1931_2deg.csv"
      url := "https://files.cie.co.at/Publications-datasets/CIE_xyz_1931_2deg.csv"
      sha256 := "fa663e3535a7e0763a745993a1f0a192eb0275ac46ad2d1befd7626841e713c1" },
    { name := "CIE_xyz_1931_2deg.csv_metadata.json"
      url := "https://files.cie.co.at/Publications-datasets/CIE_xyz_1931_2deg.csv_metadata.json"
      sha256 := "03abcaecf4e63d77045ef57c4514b52c8bb1a46dd18e1f93a50044a0f4f481c8" }]

/-- The data table of the relative spectral distribution of CIE standard illuminant D65. -/
def CIE.standardIlluminantD65 : Citation.Work where
  author := "CIE"
  title := "CIE standard illuminant D65"
  year := 2019
  publisher := some "International Commission on Illumination (CIE), Vienna, AT"
  doi := some "10.25039/CIE.DS.hjfjmt59"
  license := some "CC BY-SA 4.0"
  files := [
    { name := "CIE_std_illum_D65.csv"
      url := "https://files.cie.co.at/Publications-datasets/CIE_std_illum_D65.csv"
      sha256 := "e76f210bffff3d552ef7113025da5f325d5dfec200dd4b878b1a2f3a507032cb" },
    { name := "CIE_std_illum_D65.csv_metadata_v2.json"
      url := "https://files.cie.co.at/Publications-datasets/CIE_std_illum_D65.csv_metadata_v2.json"
      sha256 := "71994379b81c65db111f652e747a00b599b5456c2a8242e9a0d6f379f560a14e" }]

/-- The standard of the CIE and ISO that defines the calculation of tristimulus values from a
spectral distribution. -/
def CIE.tristimulusValues : Citation.Work where
  author := "CIE"
  title := "ISO/CIE 11664-3:2019(E) Colorimetry — Part 3: CIE tristimulus values"
  year := 2019
  publisher := some "International Commission on Illumination (CIE), Vienna, AT"
  doi := some "10.25039/DS11664-3.2019"

/-- The vocabulary of the CIE, which defines the terms of colorimetry, each under a number of its
own. -/
def CIE.internationalLightingVocabulary : Citation.Work where
  author := "CIE"
  title := "CIE S 017/E:2020 ILV: International Lighting Vocabulary, 2nd Edition"
  year := 2020
  publisher := some "International Commission on Illumination (CIE), Vienna, AT"
  doi := some "10.25039/S017.2020"
  itemAddress := some "https://cie.co.at/eilvterm/"

/-- The paper of Di Lavore, Gianola, Román, Sabadini, and Sobociński on the feedback categories,
whose stateful processes over the category of sets are the Mealy machines up to an isomorphism of
their state spaces, in the third version of its preprint. -/
def DiLavore.spanGraph : Citation.Work where
  author := "Elena Di Lavore, Alessandro Gianola, Mario Román, Nicoletta Sabadini, and Paweł \
    Sobociński"
  title := "Span(Graph): a Canonical Feedback Algebra of Open Transition Systems"
  year := 2022
  doi := some "10.48550/arXiv.2010.10069"

/-- The standard of the IEEE and The Open Group that defines the interface of a portable operating
system, with its filenames and pathnames. -/
def IEEE.portableOperatingSystemInterface : Citation.Work where
  author := "IEEE and The Open Group"
  title := "IEEE/Open Group Standard for Information Technology--Portable Operating System \
    Interface (POSIX™) Base Specifications, Issue 8"
  year := 2024
  doi := some "10.1109/IEEESTD.2024.10555529"

/-- The textbook of Jacobs on coalgebras, which names the kinds of state-based systems by the
functors whose coalgebras they are. -/
def Jacobs.introductionToCoalgebra : Citation.Work where
  author := "Bart Jacobs"
  title := "Introduction to Coalgebra: Towards Mathematics of States and Observation"
  year := 2017
  publisher := some "Cambridge University Press, Cambridge, GB"
  doi := some "10.1017/CBO9781316823187"

/-- The paper of Katis, Sabadini, and Walters on the categories with feedback, with the category of
the circuits of the arrows of a monoidal category, which compose in series and side by side and
feed back with delay through a state. -/
def Katis.feedbackTraceFixedPointSemantics : Citation.Work where
  author := "Piergiulio Katis, Nicoletta Sabadini, and Robert F. C. Walters"
  title := "Feedback, trace and fixed-point semantics"
  year := 2002
  publisher := some "EDP Sciences, Les Ulis, FR"
  doi := some "10.1051/ita:2002009"

/-- The library of mathematics of Lean, Mathlib, which the theory builds on, with a page of
documentation for every declaration, which the full name of the declaration finds. -/
def Mathlib.library : Citation.Work where
  author := "The mathlib Community"
  title := "The Lean Mathematical Library"
  year := 2020
  publisher := some "Association for Computing Machinery, New York, US"
  doi := some "10.1145/3372885.3373824"
  itemAddress := some "https://leanprover-community.github.io/mathlib4_docs/find/#doc/"

/-- The page of the documentation of Windows that gives the rules for the names of files, paths,
and namespaces. -/
def Microsoft.namingFiles : Citation.Work where
  author := "Microsoft"
  title := "Naming Files, Paths, and Namespaces"
  year := 2024
  itemAddress := some "https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#"

/-- The paper of Piróg and Gibbons on the coinductive resumption monad, whose resumptions are the
final coalgebras of the functors that either end with a result or go on in a functor. -/
def Pirog.coinductiveResumptionMonad : Citation.Work where
  author := "Maciej Piróg and Jeremy Gibbons"
  title := "The Coinductive Resumption Monad"
  year := 2014
  publisher := some "Elsevier, Amsterdam, NL"
  doi := some "10.1016/j.entcs.2014.10.015"

/-- The module of CSS that defines the colors of the web and their color spaces, with the white
point of D65 by its chromaticity coordinates. -/
def W3C.cssColor : Citation.Work where
  author := "W3C"
  title := "CSS Color Module Level 4, W3C Candidate Recommendation Draft, 3 November 2026"
  year := 2026
  publisher := some "World Wide Web Consortium (W3C)"
  itemAddress := some "https://www.w3.org/TR/2026/CRD-css-color-4-20261103/#"

end Falkara.References

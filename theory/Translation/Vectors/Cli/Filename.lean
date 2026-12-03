/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Cli.Filename

import Translation.Command

/-!
# Filename

The module gives every function of {module}`Falkara.Cli.Filename` that the binding exports a
vector: a closed declaration that applies the function to values, whose value the kernel of Lean
computes, against which a target checks the function that it writes from the definition.

## Implementation Notes

A vector maps a list of names or of characters by its function, so that one vector tells several
cases apart and a target compares no two literals, which TypeScript refuses where they differ, as
the vectors of the primitives of the strings do: names that meet every condition and names that
break one each, a character beyond the units of UTF-16 among them, which a target that splits a
string into its units fails.
-/

@[expose] public section

namespace Falkara.Translation.Vectors.Cli.Filename

/-- Whether a letter, a digit, a period, an underscore, a hyphen-minus, a space, a slash, and a
character beyond the units of UTF-16 are portable filename characters. -/
def isPortableFilenameCharacter : List Bool :=
  "z9._- /😀".toList.map fun character ↦ Falkara.Cli.isPortableFilenameCharacter character

/-- Whether a name of portable characters, the empty name, a name with a space, and a name with a
character beyond the units of UTF-16 are portable filenames. -/
def isPortableFilename : List Bool :=
  ["a-b_c.d", "", "a b", "a😀"].map fun name ↦ Falkara.Cli.isPortableFilename name

/-- Whether an option, a name with a hyphen-minus inside, and the empty name start with a
hyphen-minus. -/
def hasLeadingHyphenMinus : List Bool :=
  ["-rf", "a-b", ""].map fun name ↦ Falkara.Cli.hasLeadingHyphenMinus name

/-- Whether a name with a trailing period, a name with a period inside, and the empty name end with
a period. -/
def hasTrailingPeriod : List Bool :=
  ["a.", "a.b", ""].map fun name ↦ Falkara.Cli.hasTrailingPeriod name

/-- Whether a name of a device in mixed case followed by an extension, a name that opens with the
name of a device, and a name that holds it after a period are names that Windows reserves. -/
def isReservedName : List Bool :=
  ["Com1.txt", "CONSOLE", "a.NUL"].map fun name ↦ Falkara.Cli.isReservedName name

/-- Whether a name that meets every condition, an option, a name with a trailing period, a name of a
device, and a name with a character beyond the units of UTF-16 are filenames. -/
def isFilename : List Bool :=
  ["README.md", "-rf", "a.", "aux.c", "a😀"].map fun name ↦ Falkara.Cli.isFilename name

end Falkara.Translation.Vectors.Cli.Filename

translation_vector Falkara.Cli.isPortableFilenameCharacter
  Falkara.Translation.Vectors.Cli.Filename.isPortableFilenameCharacter
translation_vector Falkara.Cli.isPortableFilename
  Falkara.Translation.Vectors.Cli.Filename.isPortableFilename
translation_vector Falkara.Cli.hasLeadingHyphenMinus
  Falkara.Translation.Vectors.Cli.Filename.hasLeadingHyphenMinus
translation_vector Falkara.Cli.hasTrailingPeriod
  Falkara.Translation.Vectors.Cli.Filename.hasTrailingPeriod
translation_vector Falkara.Cli.isReservedName
  Falkara.Translation.Vectors.Cli.Filename.isReservedName
translation_vector Falkara.Cli.isFilename
  Falkara.Translation.Vectors.Cli.Filename.isFilename

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Binding.Effect.ExportTypeScript
import Falkara.Cli.Filename

/-!
# Filename

The module gives the declarations of {module}`Falkara.Cli.Filename` that the translator writes as
TypeScript their names and their comments there.

## Implementation Notes

The translator writes the condition of a filename as the filter of the schema of the filename, and
every condition from its definition by the rules of the strings, the characters, and the lists, as
every condition applies its functions to their arguments. The closed theorems of the conditions,
each decided by the kernel of Lean at a name that its source names, are the tests of the conditions
in TypeScript.
-/

export_typescript Falkara.Cli.maximumFilenameLength
  r"The greatest number of bytes in a filename that every system conforming to the X/Open System
  Interfaces accepts."

export_typescript Falkara.Cli.reservedNames
  r"The names that Windows reserves for devices, alone or followed by an extension."

export_typescript Falkara.Cli.portableFilenameCharacters
  r"The characters of the portable filename character set."

export_typescript Falkara.Cli.isPortableFilenameCharacter
  r"Tells whether a character is in the portable filename character set."

export_typescript Falkara.Cli.isPortableFilename
  r"Tells whether a name is a portable filename, 1 to 255 characters of the portable filename
  character set."

export_typescript Falkara.Cli.hasLeadingHyphenMinus
  r"Tells whether a name starts with a hyphen-minus, which a program takes as an option when the
  name is passed as an argument on the command line."

export_typescript Falkara.Cli.hasTrailingPeriod
  r"Tells whether a name ends with a period, which Windows drops from the name of a file or a
  directory."

export_typescript Falkara.Cli.isReservedName
  r"Tells whether a name is one that Windows reserves for a device, alone or followed by an
  extension, in either case."

export_typescript Falkara.Cli.isFilename
  r"Tells whether a name is a filename that names a file or a directory in the same way on every
  system, a portable filename that starts with no hyphen-minus, ends with no period, and is no
  name that Windows reserves."

export_typescript Falkara.Cli.Filename
  r"A filename that names a file or a directory in the same way on every system."
  schema
    r"A schema that decodes a filename from a string, failing where the string would name a file
    or a directory differently on some system."

export_typescript Falkara.Cli.isFilename_dot
  r"Dot is no filename."

export_typescript Falkara.Cli.isFilename_dotDot
  r"Dot-dot is no filename."

export_typescript Falkara.Cli.isReservedName_extension
  r"A name of a device followed by an extension is a name that Windows reserves."

export_typescript Falkara.Cli.isReservedName_extensions
  r"A name of a device followed by several extensions is a name that Windows reserves."

export_typescript Falkara.Cli.isReservedName_lowercase
  r"A name of a device in lowercase is a name that Windows reserves."

export_typescript Falkara.Cli.hasLeadingHyphenMinus_option
  r"A name that a program would take as an option starts with a hyphen-minus."

export_typescript Falkara.Cli.isFilename_portable
  r"A name of portable filename characters that meets every condition is a filename."

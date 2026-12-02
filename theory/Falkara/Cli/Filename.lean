/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.Data.Nat.Notation

import Citation.Counterpart
import Falkara.References

/-!
# Filename

The module defines a filename that names a file or a directory in the same way on every system as a
portable filename of at most 255 bytes that starts with no hyphen-minus, ends with no period, and
names no device that Windows reserves. A relative path made of such filenames never leaves the
directory it starts at, as such a filename is neither dot nor dot-dot.

## Implementation Notes

A filename is a subtype of a string by a condition that gives a boolean, as the kernel of Lean
computes the condition. The condition joins four conditions, each of which states the item of a
single work, so a theorem of a filename rests on the condition it needs alone.

The conditions read a name as a list of characters, as the kernel of Lean reduces a list and gets
stuck on the functions of a string that walk its bytes, such as {name}`String.all`. The portable
filename character set is the list of its characters, as the standard lists it.

A portable filename counts its length in characters, which equals its length in bytes, as every
portable filename character takes one byte in UTF-8.

A filename starts with no hyphen-minus, which the definition of a portable filename recommends in a
note alone, as a filename that the library writes is passed as an argument to programs on the
command line, which take it as an option, such as {lit}`-rf`.

A filename excludes dot and dot-dot by the period they end with, so the theorems that a filename is
neither follow from the condition as the kernel of Lean computes it at the two names.

A reserved name takes a name of a device followed by an extension, such as `NUL.txt`, as the name
of the device, and compares the name in uppercase, as Windows takes the name of a device in either
case.

Two filenames that differ in case alone name one file on Windows, which a single filename cannot
tell, so the plan of the files holds that condition.
-/

public section

namespace Falkara.Cli

open Falkara.References

/-- The greatest number of bytes in a filename that every system conforming to the X/Open System
Interfaces accepts.

{cite "ieee2024posix"}[\{\_XOPEN\_NAME\_MAX\}] -/
@[counterpart IEEE.portableOperatingSystemInterface "{_XOPEN_NAME_MAX}"]
def maximumFilenameLength : ℕ := 255

/-- The names that Windows reserves for devices, alone or followed by an extension.

[{cite "microsoft2024naming"}[naming-conventions]](https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions) -/
@[counterpart Microsoft.namingFiles "naming-conventions"]
def reservedNames : List String :=
  ["CON", "PRN", "AUX", "NUL",
    "COM1", "COM2", "COM3", "COM4", "COM5", "COM6", "COM7", "COM8", "COM9",
    "LPT1", "LPT2", "LPT3", "LPT4", "LPT5", "LPT6", "LPT7", "LPT8", "LPT9"]

/-- The portable filename character set, as the standard lists it: the letters from {lit}`A` to
{lit}`Z` and from {lit}`a` to {lit}`z`, the digits from {lit}`0` to {lit}`9`, {lit}`.`, {lit}`_`,
and {lit}`-`.

{cite "ieee2024posix"}[3.265] -/
@[counterpart IEEE.portableOperatingSystemInterface "3.265"]
def portableFilenameCharacters : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789._-".toList

/-- Tells whether a character is in the portable filename character set.

{cite "ieee2024posix"}[3.265] -/
@[counterpart IEEE.portableOperatingSystemInterface "3.265"]
def isPortableFilenameCharacter (character : Char) : Bool :=
  portableFilenameCharacters.contains character

/-- Tells whether a name is a portable filename, 1 to 255 characters of the portable filename
character set.

{cite "ieee2024posix"}[3.264] -/
@[counterpart IEEE.portableOperatingSystemInterface "3.264"]
def isPortableFilename (name : String) : Bool :=
  let characters := name.toList
  1 ≤ characters.length && characters.length ≤ maximumFilenameLength &&
    characters.all fun character ↦ isPortableFilenameCharacter character

/-- Tells whether a name starts with a hyphen-minus, which a program takes as an option when the
name is passed as an argument on the command line.

{cite "ieee2024posix"}[3.264] -/
@[counterpart IEEE.portableOperatingSystemInterface "3.264"]
def hasLeadingHyphenMinus (name : String) : Bool :=
  name.toList.head?.any fun character ↦ character == '-'

/-- Tells whether a name ends with a period, which Windows drops from the name of a file or a
directory.

[{cite "microsoft2024naming"}[naming-conventions]](https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions) -/
@[counterpart Microsoft.namingFiles "naming-conventions"]
def hasTrailingPeriod (name : String) : Bool :=
  name.toList.getLast?.any fun character ↦ character == '.'

/-- Tells whether a name is one that Windows reserves for a device, alone or followed by an
extension, in either case.

[{cite "microsoft2024naming"}[naming-conventions]](https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions) -/
@[counterpart Microsoft.namingFiles "naming-conventions"]
def isReservedName (name : String) : Bool :=
  reservedNames.contains
    (String.ofList ((name.toList.takeWhile fun character ↦ character != '.').map
      fun character ↦ character.toUpper))

/-- Tells whether a name is a filename that names a file or a directory in the same way on every
system, a portable filename that starts with no hyphen-minus, ends with no period, and is no name
that Windows reserves.

{cite "ieee2024posix"}[3.146] -/
@[counterpart IEEE.portableOperatingSystemInterface "3.146"]
def isFilename (name : String) : Bool :=
  isPortableFilename name && !hasLeadingHyphenMinus name && !hasTrailingPeriod name &&
    !isReservedName name

/-- A filename that names a file or a directory in the same way on every system.

{cite "ieee2024posix"}[3.146] -/
@[counterpart IEEE.portableOperatingSystemInterface "3.146"]
abbrev Filename := { name : String // isFilename name = true }

/-- A name $`n` is a filename exactly when it is a portable filename that starts with no
hyphen-minus, ends with no period, and is no name that Windows reserves,
$`\mathrm{isFilename}(n) \iff \mathrm{isPortableFilename}(n) \land
\neg\,\mathrm{hasLeadingHyphenMinus}(n) \land \neg\,\mathrm{hasTrailingPeriod}(n) \land
\neg\,\mathrm{isReservedName}(n)`.

{cite "ieee2024posix"}[3.146] -/
@[counterpart IEEE.portableOperatingSystemInterface "3.146"]
theorem isFilename_iff (name : String) :
    isFilename name = true ↔
      isPortableFilename name = true ∧ hasLeadingHyphenMinus name = false ∧
        hasTrailingPeriod name = false ∧ isReservedName name = false := by
  simp only [isFilename, Bool.and_eq_true, Bool.not_eq_true', and_assoc]

/-- Dot is no filename, as it ends with a period.

{cite "ieee2024posix"}[3.110] -/
@[counterpart IEEE.portableOperatingSystemInterface "3.110"]
theorem isFilename_dot : isFilename "." = false := by decide +kernel

/-- Dot-dot is no filename, as it ends with a period.

{cite "ieee2024posix"}[3.111] -/
@[counterpart IEEE.portableOperatingSystemInterface "3.111"]
theorem isFilename_dotDot : isFilename ".." = false := by decide +kernel

/-- A name of a device followed by an extension is a name that Windows reserves.

[{cite "microsoft2024naming"}[naming-conventions]](https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions) -/
@[counterpart Microsoft.namingFiles "naming-conventions"]
theorem isReservedName_extension : isReservedName "NUL.txt" = true := by decide +kernel

/-- A name of a device followed by several extensions is a name that Windows reserves.

[{cite "microsoft2024naming"}[naming-conventions]](https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions) -/
@[counterpart Microsoft.namingFiles "naming-conventions"]
theorem isReservedName_extensions : isReservedName "NUL.tar.gz" = true := by decide +kernel

/-- A name of a device in lowercase is a name that Windows reserves.

[{cite "microsoft2024naming"}[naming-conventions]](https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions) -/
@[counterpart Microsoft.namingFiles "naming-conventions"]
theorem isReservedName_lowercase : isReservedName "nul" = true := by decide +kernel

/-- A name that a program would take as an option starts with a hyphen-minus.

{cite "ieee2024posix"}[3.264] -/
@[counterpart IEEE.portableOperatingSystemInterface "3.264"]
theorem hasLeadingHyphenMinus_option : hasLeadingHyphenMinus "-rf" = true := by decide +kernel

/-- A name of portable filename characters that meets every condition is a filename.

{cite "ieee2024posix"}[3.146] -/
@[counterpart IEEE.portableOperatingSystemInterface "3.146"]
theorem isFilename_portable : isFilename "README.md" = true := by decide +kernel

namespace Filename

/-- A filename $`f` is a portable filename, $`\mathrm{isPortableFilename}(f)`.

{cite "ieee2024posix"}[3.264] -/
@[counterpart IEEE.portableOperatingSystemInterface "3.264"]
theorem isPortableFilename_val (filename : Filename) : isPortableFilename filename.val = true :=
  ((isFilename_iff filename.val).mp filename.property).1

/-- A filename $`f` never starts with a hyphen-minus, $`\neg\,\mathrm{hasLeadingHyphenMinus}(f)`.

{cite "ieee2024posix"}[3.264] -/
@[counterpart IEEE.portableOperatingSystemInterface "3.264"]
theorem hasLeadingHyphenMinus_val (filename : Filename) :
    hasLeadingHyphenMinus filename.val = false :=
  ((isFilename_iff filename.val).mp filename.property).2.1

/-- A filename $`f` never ends with a period, $`\neg\,\mathrm{hasTrailingPeriod}(f)`.

[{cite "microsoft2024naming"}[naming-conventions]](https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions) -/
@[counterpart Microsoft.namingFiles "naming-conventions"]
theorem hasTrailingPeriod_val (filename : Filename) : hasTrailingPeriod filename.val = false :=
  ((isFilename_iff filename.val).mp filename.property).2.2.1

/-- A filename $`f` is never a name that Windows reserves, $`\neg\,\mathrm{isReservedName}(f)`.

[{cite "microsoft2024naming"}[naming-conventions]](https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions) -/
@[counterpart Microsoft.namingFiles "naming-conventions"]
theorem isReservedName_val (filename : Filename) : isReservedName filename.val = false :=
  ((isFilename_iff filename.val).mp filename.property).2.2.2

/-- A filename $`f` is never dot, $`f \neq \mathtt{.}`.

{cite "ieee2024posix"}[3.110] -/
@[counterpart IEEE.portableOperatingSystemInterface "3.110"]
theorem val_ne_dot (filename : Filename) : filename.val ≠ "." := by
  intro equal
  have condition := filename.property
  rw [equal, isFilename_dot] at condition
  exact Bool.false_ne_true condition

/-- A filename $`f` is never dot-dot, $`f \neq \mathtt{..}`.

{cite "ieee2024posix"}[3.111] -/
@[counterpart IEEE.portableOperatingSystemInterface "3.111"]
theorem val_ne_dotDot (filename : Filename) : filename.val ≠ ".." := by
  intro equal
  have condition := filename.property
  rw [equal, isFilename_dotDot] at condition
  exact Bool.false_ne_true condition

end Filename

end Falkara.Cli

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Mathlib.Data.Nat.Notation

/-!
# Filename

The module defines a filename that names a file or a directory in the same way on every system as a
portable filename of at most 255 bytes that starts with no hyphen-minus, ends with no period, and
names no device that Windows reserves. A relative path made of such filenames never leaves the
directory it starts at, as such a filename is neither dot nor dot-dot.

## Implementation Notes

A filename is a subtype of a string by a condition that gives a boolean, as the kernel of Lean
computes the condition. The four conditions of a filename each state the item of a single work and
read the characters of a name on their own, while the condition of a filename reads them in one
pass, a left fold whose state holds what the four need: the count of the characters, whether every
one is a portable filename character, whether the first is a hyphen-minus, whether the last is a
period, whether a period has come, and the capitals of the characters before the first period.
The condition then checks the four on that state, and equals their conjunction, which the fold
gives on every list of characters as the state of the list, so a theorem of a filename rests on
the condition it needs alone.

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

/-- The greatest number of bytes in a filename that every system conforming to the X/Open System
Interfaces accepts.

{cite "ieee2024posix"}[\{\_XOPEN\_NAME\_MAX\}] -/
def maximumFilenameLength : ℕ := 255

/-- The names that Windows reserves for devices, alone or followed by an extension.

[{cite "microsoft2024naming"}[naming-conventions]](https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions) -/
def reservedNames : List String :=
  ["CON", "PRN", "AUX", "NUL",
    "COM1", "COM2", "COM3", "COM4", "COM5", "COM6", "COM7", "COM8", "COM9",
    "LPT1", "LPT2", "LPT3", "LPT4", "LPT5", "LPT6", "LPT7", "LPT8", "LPT9"]

/-- The portable filename character set, as the standard lists it: the letters from {lit}`A` to
{lit}`Z` and from {lit}`a` to {lit}`z`, the digits from {lit}`0` to {lit}`9`, {lit}`.`, {lit}`_`,
and {lit}`-`.

{cite "ieee2024posix"}[3.265] -/
def portableFilenameCharacters : List Char :=
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789._-".toList

/-- Tells whether a character is in the portable filename character set.

{cite "ieee2024posix"}[3.265] -/
def isPortableFilenameCharacter (character : Char) : Bool :=
  portableFilenameCharacters.contains character

/-- Tells whether a name is a portable filename, 1 to 255 characters of the portable filename
character set.

{cite "ieee2024posix"}[3.264] -/
def isPortableFilename (name : String) : Bool :=
  let characters := name.toList
  1 ≤ characters.length && characters.length ≤ maximumFilenameLength &&
    characters.all fun character ↦ isPortableFilenameCharacter character

/-- Tells whether a name starts with a hyphen-minus, which a program takes as an option when the
name is passed as an argument on the command line.

{cite "ieee2024posix"}[3.264] -/
def hasLeadingHyphenMinus (name : String) : Bool :=
  name.toList.head?.any fun character ↦ character == '-'

/-- Tells whether a name ends with a period, which Windows drops from the name of a file or a
directory.

[{cite "microsoft2024naming"}[naming-conventions]](https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions) -/
def hasTrailingPeriod (name : String) : Bool :=
  name.toList.getLast?.any fun character ↦ character == '.'

/-- Tells whether a name is one that Windows reserves for a device, alone or followed by an
extension, in either case.

[{cite "microsoft2024naming"}[naming-conventions]](https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions) -/
def isReservedName (name : String) : Bool :=
  let characters := name.toList
  reservedNames.contains
    (String.ofList ((characters.takeWhile fun character ↦ character != '.').map
      fun character ↦ character.toUpper))

/-- Tells whether a name is a filename that names a file or a directory in the same way on every
system, a portable filename that starts with no hyphen-minus, ends with no period, and is no name
that Windows reserves.

{cite "ieee2024posix"}[3.146] -/
def isFilename (name : String) : Bool :=
  let state := name.toList.foldl
    (fun (count, portable, leadingHyphenMinus, _trailingPeriod, extended, device) character ↦
      (count + 1, portable && isPortableFilenameCharacter character,
        leadingHyphenMinus || count = 0 && character == '-', character == '.',
        extended || character == '.',
        bif extended || character == '.' then device else device.push character.toUpper))
    (0, true, false, false, false, "")
  let (count, portable, leadingHyphenMinus, trailingPeriod, _, device) := state
  1 ≤ count && count ≤ maximumFilenameLength && portable && !leadingHyphenMinus &&
    !trailingPeriod && !reservedNames.contains device

/-- A filename that names a file or a directory in the same way on every system.

{cite "ieee2024posix"}[3.146] -/
abbrev Filename := { name : String // isFilename name = true }

/-- The prefix of a list $`l` followed by an element $`a` of whose elements a predicate $`p`
holds is the prefix of $`l` followed by that of $`a` where $`p` holds of every element of $`l`,
$`\mathrm{takeWhile}_p(l \mathbin{+\!\!+} [a]) = \mathrm{takeWhile}_p(l) \mathbin{+\!\!+}
(\text{if } \forall x \in l,\ p(x) \text{ then } \mathrm{takeWhile}_p([a]) \text{ else } [\,])`. -/
private theorem takeWhile_append_singleton {α : Type} (p : α → Bool) (list : List α) (a : α) :
    (list ++ [a]).takeWhile p = list.takeWhile p ++ if list.all p then [a].takeWhile p else [] := by
  induction list with
  | nil => simp
  | cons x rest _ => by_cases holds : p x <;> simp_all [List.takeWhile_cons]

/-- A left fold of a list $`l` by a step $`f` from the state $`s([\,])` of the empty list gives the
state $`s(l)` of the list where the step takes the state of every list and an element to the state
of the list followed by the element, $`\mathrm{foldl}_f(s([\,]), l) = s(l)`. -/
private theorem foldl_eq_of_step {σ α : Type} {step : σ → α → σ} {initial : σ}
    (state : List α → σ) (empty : state [] = initial)
    (stepped : ∀ list a, step (state list) a = state (list ++ [a])) (list : List α) :
    list.foldl step initial = state list := by
  suffices ∀ before, list.foldl step (state before) = state (before ++ list) by
    simpa [empty] using this []
  induction list with
  | nil => simp
  | cons _ _ next => intro before; simp [List.foldl_cons, stepped, next]

/-- Reading the characters of a name in one pass gives their count, whether every one is a
portable filename character, whether the first is a hyphen-minus, whether the last is a period,
whether one is a period, and the capitals of those before the first period. -/
private theorem foldl_characters (characters : List Char) :
    characters.foldl
      (fun (count, portable, leadingHyphenMinus, _trailingPeriod, extended, device) character ↦
        (count + 1, portable && isPortableFilenameCharacter character,
          leadingHyphenMinus || count = 0 && character == '-', character == '.',
          extended || character == '.',
          bif extended || character == '.' then device else device.push character.toUpper))
      (0, true, false, false, false, "") =
    (characters.length, characters.all (fun character ↦ isPortableFilenameCharacter character),
      characters.head?.any (fun character ↦ character == '-'),
      characters.getLast?.any (fun character ↦ character == '.'),
      characters.any (fun character ↦ character == '.'),
      String.ofList ((characters.takeWhile fun character ↦ character != '.').map
        fun character ↦ character.toUpper)) := by
  revert characters
  refine foldl_eq_of_step _ rfl fun list character ↦ ?_
  simp only [List.length_append, List.length_singleton, List.all_append, List.all_cons,
    List.all_nil, Bool.and_true, List.any_append, List.any_cons, List.any_nil, Bool.or_false,
    List.getLast?_append, List.getLast?_singleton, takeWhile_append_singleton]
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl (Prod.ext rfl ?_))))
  · cases list <;> simp
  · have extended : (list.any fun character ↦ character == '.') =
        !(list.all fun character ↦ character != '.') := by
      induction list with
      | nil => rfl
      | cons first rest next =>
        rw [List.any_cons, List.all_cons, next]; simp only [bne]; cases first == '.' <;> rfl
    rw [extended]
    cases list.all (fun character ↦ character != '.') <;> by_cases period : character = '.' <;>
      simp [period]

/-- A name $`n` is a filename exactly when it is a portable filename that starts with no
hyphen-minus, ends with no period, and is no name that Windows reserves,
$`\mathrm{isFilename}(n) \iff \mathrm{isPortableFilename}(n) \land
\neg\,\mathrm{hasLeadingHyphenMinus}(n) \land \neg\,\mathrm{hasTrailingPeriod}(n) \land
\neg\,\mathrm{isReservedName}(n)`.

{cite "ieee2024posix"}[3.146] -/
theorem isFilename_iff (name : String) :
    isFilename name = true ↔
      isPortableFilename name = true ∧ hasLeadingHyphenMinus name = false ∧
        hasTrailingPeriod name = false ∧ isReservedName name = false := by
  unfold isFilename
  rw [foldl_characters]
  simp only [isPortableFilename, hasLeadingHyphenMinus, hasTrailingPeriod, isReservedName,
    Bool.and_eq_true, Bool.not_eq_true', and_assoc]

/-- Dot is no filename, as it ends with a period.

{cite "ieee2024posix"}[3.110] -/
theorem isFilename_dot : isFilename "." = false := by decide +kernel

/-- Dot-dot is no filename, as it ends with a period.

{cite "ieee2024posix"}[3.111] -/
theorem isFilename_dotDot : isFilename ".." = false := by decide +kernel

/-- A name of a device followed by an extension is a name that Windows reserves.

[{cite "microsoft2024naming"}[naming-conventions]](https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions) -/
theorem isReservedName_extension : isReservedName "NUL.txt" = true := by decide +kernel

/-- A name of a device followed by several extensions is a name that Windows reserves.

[{cite "microsoft2024naming"}[naming-conventions]](https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions) -/
theorem isReservedName_extensions : isReservedName "NUL.tar.gz" = true := by decide +kernel

/-- A name of a device in lowercase is a name that Windows reserves.

[{cite "microsoft2024naming"}[naming-conventions]](https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions) -/
theorem isReservedName_lowercase : isReservedName "nul" = true := by decide +kernel

/-- A name that a program would take as an option starts with a hyphen-minus.

{cite "ieee2024posix"}[3.264] -/
theorem hasLeadingHyphenMinus_option : hasLeadingHyphenMinus "-rf" = true := by decide +kernel

/-- A name of portable filename characters that meets every condition is a filename.

{cite "ieee2024posix"}[3.146] -/
theorem isFilename_portable : isFilename "README.md" = true := by decide +kernel

namespace Filename

/-- A filename $`f` is a portable filename, $`\mathrm{isPortableFilename}(f)`.

{cite "ieee2024posix"}[3.264] -/
theorem isPortableFilename_val (filename : Filename) : isPortableFilename filename.val = true :=
  ((isFilename_iff filename.val).mp filename.property).1

/-- A filename $`f` never starts with a hyphen-minus, $`\neg\,\mathrm{hasLeadingHyphenMinus}(f)`.

{cite "ieee2024posix"}[3.264] -/
theorem hasLeadingHyphenMinus_val (filename : Filename) :
    hasLeadingHyphenMinus filename.val = false :=
  ((isFilename_iff filename.val).mp filename.property).2.1

/-- A filename $`f` never ends with a period, $`\neg\,\mathrm{hasTrailingPeriod}(f)`.

[{cite "microsoft2024naming"}[naming-conventions]](https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions) -/
theorem hasTrailingPeriod_val (filename : Filename) : hasTrailingPeriod filename.val = false :=
  ((isFilename_iff filename.val).mp filename.property).2.2.1

/-- A filename $`f` is never a name that Windows reserves, $`\neg\,\mathrm{isReservedName}(f)`.

[{cite "microsoft2024naming"}[naming-conventions]](https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions) -/
theorem isReservedName_val (filename : Filename) : isReservedName filename.val = false :=
  ((isFilename_iff filename.val).mp filename.property).2.2.2

/-- A filename $`f` is never dot, $`f \neq \mathtt{.}`.

{cite "ieee2024posix"}[3.110] -/
theorem val_ne_dot (filename : Filename) : filename.val ≠ "." := by
  intro equal
  have condition := filename.property
  rw [equal, isFilename_dot] at condition
  exact Bool.false_ne_true condition

/-- A filename $`f` is never dot-dot, $`f \neq \mathtt{..}`.

{cite "ieee2024posix"}[3.111] -/
theorem val_ne_dotDot (filename : Filename) : filename.val ≠ ".." := by
  intro equal
  have condition := filename.property
  rw [equal, isFilename_dotDot] at condition
  exact Bool.false_ne_true condition

end Filename

end Falkara.Cli

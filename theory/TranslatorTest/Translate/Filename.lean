module

meta import Translator.Target.Effect.Module
meta import Translator.Translate
import Binding.Effect.Cli.Filename
import Falkara.Linter.Bibliography -- shake: keep
import Translation.Rules

import all Falkara.Cli.Filename

/-!
# Filename

The module defines the check of the file that the translator writes for the module of filenames of
Falkara Cli, which writes its values and every condition from its definition, by the rules of the
strings, the characters, and the lists, and filters its refinement by the condition of the module
itself.
-/

/--
info: // Written by the translator from `Falkara.Cli.Filename`, so every change by hand is lost when the translator runs.
import { Array, Option, Schema } from 'effect';

/**
 * The greatest number of bytes in a filename that every system conforming to the X/Open System Interfaces accepts.
 *
 * @see https://doi.org/10.1109/IEEESTD.2024.10555529 {_XOPEN_NAME_MAX}
 */
export const maximumFilenameLength: number = 255;

/**
 * The names that Windows reserves for devices, alone or followed by an extension.
 *
 * @see https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions
 */
export const reservedNames: ReadonlyArray<string> = 'CON PRN AUX NUL COM1 COM2 COM3 COM4 COM5 COM6 COM7 COM8 COM9 LPT1 LPT2 LPT3 LPT4 LPT5 LPT6 LPT7 LPT8 LPT9'.split(' ');

/**
 * The characters of the portable filename character set.
 *
 * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.265
 */
export const portableFilenameCharacters: ReadonlyArray<string> = globalThis.Array.from('ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789._-');

/**
 * Tells whether a character is in the portable filename character set.
 *
 * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.265
 */
export const isPortableFilenameCharacter = (
character: string,
): boolean => portableFilenameCharacters.includes(character);

/**
 * Tells whether a name is a portable filename, 1 to 255 characters of the portable filename character set.
 *
 * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.264
 */
export const isPortableFilename = (
name: string,
): boolean => {
const characters = globalThis.Array.from(name);
return 1 <= characters.length && characters.length <= maximumFilenameLength && characters.every((character) => isPortableFilenameCharacter(character));
};

/**
 * Tells whether a name starts with a hyphen-minus, which a program takes as an option when the name is passed as an argument on the command line.
 *
 * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.264
 */
export const hasLeadingHyphenMinus = (
name: string,
): boolean => Option.exists(Array.head(globalThis.Array.from(name)), (character) => character === '-');

/**
 * Tells whether a name ends with a period, which Windows drops from the name of a file or a directory.
 *
 * @see https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions
 */
export const hasTrailingPeriod = (
name: string,
): boolean => Option.exists(Array.last(globalThis.Array.from(name)), (character) => character === '.');

/**
 * Tells whether a name is one that Windows reserves for a device, alone or followed by an extension, in either case.
 *
 * @see https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions
 */
export const isReservedName = (
name: string,
): boolean => reservedNames.includes((<A>(values: ReadonlyArray<A>, predicate: (value: A) => boolean) => values.every(predicate) ? values : values.slice(0, values.findIndex((value) => !predicate(value))))(globalThis.Array.from(name), (character) => character !== '.').map((character) => 'a' <= character && character <= 'z' ? character.toUpperCase() : character).join(''));

/**
 * Tells whether a name is a filename that names a file or a directory in the same way on every system, a portable filename that starts with no hyphen-minus, ends with no period, and is no name that Windows reserves.
 *
 * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.146
 */
export const isFilename = (
name: string,
): boolean => {
const state = globalThis.Array.from(name).reduce(([count, [portable, [leadingHyphenMinus, [_trailingPeriod, [extended, device]]]]]: readonly [number, readonly [boolean, readonly [boolean, readonly [boolean, readonly [boolean, string]]]]], character): readonly [number, readonly [boolean, readonly [boolean, readonly [boolean, readonly [boolean, string]]]]] => [count + 1, [portable && isPortableFilenameCharacter(character), [leadingHyphenMinus || count === 0 && character === '-', [character === '.', [extended || character === '.', extended || character === '.' ? device : device + ('a' <= character && character <= 'z' ? character.toUpperCase() : character)] as const] as const] as const] as const] as const, [0, [true, [false, [false, [false, ''] as const] as const] as const] as const] as const);
const count = state[0];
const portable = state[1][0];
const leadingHyphenMinus = state[1][1][0];
const trailingPeriod = state[1][1][1][0];
const device = state[1][1][1][1][1];
return 1 <= count && count <= maximumFilenameLength && portable && !leadingHyphenMinus && !trailingPeriod && !reservedNames.includes(device);
};

/**
 * A schema that decodes a filename from a string, failing where the string would name a file or a directory differently on some system.
 *
 * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.146
 */
export const Filename = Schema.String.pipe(Schema.check(Schema.makeFilter(isFilename)), Schema.brand('Filename'));

/**
 * A filename that names a file or a directory in the same way on every system.
 *
 * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.146
 */
export type Filename = typeof Filename.Type;
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  Translator.Lean.Source.recordAddresses
  IO.print (← Translator.fileOf `Falkara.Cli `Falkara.Cli `Falkara.Cli.Filename)

-- The filename functions call siblings and refer to exported constants. Selecting them for
-- certification must give the same signatures, bodies and order as preparing the complete module.
/-- info: true -/
#guard_msgs in
#eval show Lean.MetaM Bool from do
  let module := `Falkara.Cli.Filename
  let full ← Translator.implementedModuleOf `Falkara.Cli module
  let selected ← Translator.implementedModuleOf `Falkara.Cli module (· matches .function)
  let prepare := Translator.Effect.preparedModuleOf
    { theory := `Falkara.Cli, mainModule := module, channels := false }
  return !selected.declarations.isEmpty && (prepare selected).declarations ==
    (prepare full).declarations.filter (· matches .function ..)

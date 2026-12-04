// Written by the translator from `Falkara.Cli.Filename`, so every change by hand is lost when the translator runs.
import { describe, expect, it } from '@effect/vitest';
import { Array } from 'effect';

import * as Filename from '#src/Filename';

describe('Filename', () => {
  /**
   * Dot is no filename.
   *
   * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.110
   */
  it('isFilename_dot', () => {
    const actual = Filename.isFilename('.');
    const expected = false;
    expect(actual).toEqual(expected);
  });

  /**
   * Dot-dot is no filename.
   *
   * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.111
   */
  it('isFilename_dotDot', () => {
    const actual = Filename.isFilename('..');
    const expected = false;
    expect(actual).toEqual(expected);
  });

  /**
   * A name of a device followed by an extension is a name that Windows reserves.
   *
   * @see https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions
   */
  it('isReservedName_extension', () => {
    const actual = Filename.isReservedName('NUL.txt');
    const expected = true;
    expect(actual).toEqual(expected);
  });

  /**
   * A name of a device followed by several extensions is a name that Windows reserves.
   *
   * @see https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions
   */
  it('isReservedName_extensions', () => {
    const actual = Filename.isReservedName('NUL.tar.gz');
    const expected = true;
    expect(actual).toEqual(expected);
  });

  /**
   * A name of a device in lowercase is a name that Windows reserves.
   *
   * @see https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions
   */
  it('isReservedName_lowercase', () => {
    const actual = Filename.isReservedName('nul');
    const expected = true;
    expect(actual).toEqual(expected);
  });

  /**
   * A name that a program would take as an option starts with a hyphen-minus.
   *
   * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.264
   */
  it('hasLeadingHyphenMinus_option', () => {
    const actual = Filename.hasLeadingHyphenMinus('-rf');
    const expected = true;
    expect(actual).toEqual(expected);
  });

  /**
   * A name of portable filename characters that meets every condition is a filename.
   *
   * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.146
   */
  it('isFilename_portable', () => {
    const actual = Filename.isFilename('README.md');
    const expected = true;
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for whether a letter, a digit, a period, an underscore, a hyphen-minus, a space, a slash, and a character beyond the units of UTF-16 are portable filename characters. */
  it('isPortableFilenameCharacter', () => {
    const actual = Array.map(Array.fromIterable('z9._- /😀'), (character: string) =>
      Filename.isPortableFilenameCharacter(character),
    );
    const expected = [true, true, true, true, true, false, false, false];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for whether a name of portable characters, the empty name, a name with a space, and a name with a character beyond the units of UTF-16 are portable filenames. */
  it('isPortableFilename', () => {
    const actual = Array.map(['a-b_c.d', '', 'a b', 'a😀'], (name: string) =>
      Filename.isPortableFilename(name),
    );
    const expected = [true, false, false, false];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for whether an option, a name with a hyphen-minus inside, and the empty name start with a hyphen-minus. */
  it('hasLeadingHyphenMinus', () => {
    const actual = Array.map(['-rf', 'a-b', ''], (name: string) =>
      Filename.hasLeadingHyphenMinus(name),
    );
    const expected = [true, false, false];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for whether a name with a trailing period, a name with a period inside, and the empty name end with a period. */
  it('hasTrailingPeriod', () => {
    const actual = Array.map(['a.', 'a.b', ''], (name: string) => Filename.hasTrailingPeriod(name));
    const expected = [true, false, false];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for whether a name of a device in mixed case followed by an extension, a name that opens with the name of a device, and a name that holds it after a period are names that Windows reserves. */
  it('isReservedName', () => {
    const actual = Array.map(['Com1.txt', 'CONSOLE', 'a.NUL'], (name: string) =>
      Filename.isReservedName(name),
    );
    const expected = [true, false, false];
    expect(actual).toEqual(expected);
  });

  /** Checks the value that the kernel of Lean computes for whether a name that meets every condition, an option, a name with a trailing period, a name of a device, and a name with a character beyond the units of UTF-16 are filenames. */
  it('isFilename', () => {
    const actual = Array.map(['README.md', '-rf', 'a.', 'aux.c', 'a😀'], (name: string) =>
      Filename.isFilename(name),
    );
    const expected = [true, false, false, false, false];
    expect(actual).toEqual(expected);
  });
});

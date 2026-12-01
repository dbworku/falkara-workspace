// Written by the translator from `Falkara.Cli.Filename`, so every change by hand is lost when the translator runs.
import { describe, expect, it } from '@effect/vitest';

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
});

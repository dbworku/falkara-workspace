import { describe, expect, it } from '@effect/vitest';

describe('provenance', () => {
  it('opens every file of `src/Colorimetry` with the header of the translator, and no other file of the package', () => {
    // Every file of the package by its path and its text, but its dependencies and what Vite+ packs.
    const files = Object.entries(
      import.meta.glob(['./**/*', '!./dist/**'], { query: '?raw', import: 'default', eager: true }),
    );
    // The files that the translator writes, every file of `src/Colorimetry`, while every other module of the package is written by hand.
    const written = files
      .filter(([path]) => path.startsWith('./src/Colorimetry/'))
      .map(([path]) => path);

    expect(written).not.toEqual([]);
    // The files whose first line is a header of the translator, a comment of TypeScript or of Markdown that opens with `Written by the translator from`, as the translator tells a file that it wrote from a file by hand.
    expect(
      files
        .filter(([, text]) => /^(?:\/\/|<!--) Written by the translator from/.test(text))
        .map(([path]) => path),
    ).toEqual(written);
  });
});

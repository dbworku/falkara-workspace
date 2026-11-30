import { describe, expect, it } from '@effect/vitest';

describe('provenance', () => {
  it('opens the tests of the vectors and the register of the assumptions with the header of the translator, and no other file of the package', () => {
    // Every file of the package by its path and its text, but its dependencies.
    const files = Object.entries(
      import.meta.glob('./**/*', { query: '?raw', import: 'default', eager: true }),
    );
    // The files that the translator writes, the tests of the vectors and the register of the assumptions.
    const written = files
      .filter(([path]) => path === './ASSUMPTIONS.md' || path === './Translation.test.ts')
      .map(([path]) => path);

    expect(written).toHaveLength(2);
    // The files whose first line is a header of the translator, a comment of TypeScript or of Markdown that opens with `Written by the translator from`, as the translator tells a file that it wrote from a file by hand.
    expect(
      files
        .filter(([, text]) => /^(?:\/\/|<!--) Written by the translator from/.test(text))
        .map(([path]) => path),
    ).toEqual(written);
  });
});

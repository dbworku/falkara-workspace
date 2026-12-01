import { describe, expect, it } from '@effect/vitest';

describe('provenance', () => {
  it('opens the palette with the header of the palette program, every other file of `src` that ends in `.theory.ts` and every program of a sample design and its test with the header of the design program, and no other file of the editor with a header of a program of the theory', () => {
    // Every file of the editor by its path and its text, but its dependencies and what Vite+ builds.
    const files = Object.entries(
      import.meta.glob(['./**/*', '!./dist/**'], { query: '?raw', import: 'default', eager: true }),
    );
    // The files that a program of the theory writes, each by its path and the program: the palette, which the palette program writes, and the schemas of `src` and the programs of the sample designs with their tests, which the design program writes.
    const written = files.flatMap(([path]) =>
      path === './src/Palette.theory.ts'
        ? [[path, 'palette program']]
        : /^\.\/src\/\w+\.theory\.ts$|^\.\/designs\/\w+\.(?:design|wiring)(?:\.test)?\.ts$/.test(
              path,
            )
          ? [[path, 'design program']]
          : [],
    );

    expect(written).not.toEqual([]);
    // The files whose first line is a header of a program of the theory, a comment of TypeScript or of Markdown that opens with `Written by`, the program, and `from`, each by its path and the program, as a program of the theory tells a file that it wrote from a file by hand.
    expect(
      files.flatMap(([path, text]) =>
        Array.from(
          /^(?:\/\/|<!--) Written by the (translator|palette program|design program) from/.exec(
            text,
          ) ?? [],
        )
          .slice(1)
          .map((program) => [path, program]),
      ),
    ).toEqual(written);
  });
});

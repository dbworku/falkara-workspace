import { describe, expect, it } from '@effect/vitest';

import jsrJson from '#jsr.json' with { type: 'json' };
import packageJson from '#package.json' with { type: 'json' };
import * as Entrypoint from '#src/Entrypoint';

// The subpaths of the modules of the package: every subpath but its manifest, which npm gives the packages that read the version of this one, as the command line does to write it into a package it makes from a design; JSR has no manifest.
const moduleSubpaths = Object.keys(packageJson.exports).filter(
  (subpath) => subpath !== './package.json',
);

describe('exports', () => {
  it('point each module at the files Vite+ packs from it, in `package.json` and in `jsr.json` alike, and give the manifest as it is', () => {
    // The root of the package is the module `Entrypoint`, and every other subpath the module of its path.
    const modules = moduleSubpaths.map(
      (subpath) => [subpath, subpath === '.' ? 'Entrypoint' : subpath.slice(2)] as const,
    );

    expect(packageJson.exports).toEqual({
      ...Object.fromEntries(
        modules.map(([subpath, module]) => [
          subpath,
          { types: `./dist/${module}.d.mts`, default: `./dist/${module}.mjs` },
        ]),
      ),
      './package.json': './package.json',
    });
    expect(jsrJson.exports).toEqual(
      Object.fromEntries(modules.map(([subpath, module]) => [subpath, `./dist/${module}.mjs`])),
    );
  });

  it('give at the root every other module as a namespace named after the module', () => {
    expect(Object.keys(Entrypoint).sort()).toEqual(
      moduleSubpaths
        .filter((subpath) => subpath !== '.')
        .map((subpath) => subpath.replace(/^.*\//, ''))
        .sort(),
    );
  });
});

describe('brand', () => {
  it('names a system after the name of the package, which the translator does not know', () => {
    expect(
      Entrypoint.Coalgebra.isCoalgebra({ [`~${packageJson.name}/Coalgebra`]: undefined }),
    ).toBe(true);
  });
});

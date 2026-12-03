import { defineConfig, mergeConfig } from 'vite-plus';

// The configuration that every project of Falkara Workspace starts from, read from its source, as the repository checks itself before it packs the library.
import { workspace } from './libraries/workspace/src/Vite';

export default defineConfig(
  mergeConfig(workspace, {
    fmt: {
      // The vendored schemas are kept byte-identical to what they were published as, so re-vendoring one stays a clean diff. The skills are formatted once, under `.agents`, which `.claude` links to.
      ignorePatterns: ['scripts/schemas/**', '.claude/**'],
    },
    lint: {
      // The skills are checked once, under `.agents`, which `.claude` links to.
      ignorePatterns: ['.claude/**'],
      overrides: [
        {
          // The scripts are `vp pack` build hooks and their tooling: they run synchronously inside Vite Plus's build pipeline, not inside an Effect runtime, so Node's own modules and console are their native vocabulary rather than a detour around Effect's.
          files: ['scripts/**'],
          rules: {
            'effecttsgo/global-console': 'off',
            'effecttsgo/node-builtin-import': 'off',
          },
        },
      ],
    },
    test: {
      projects: [
        'applications/*',
        'libraries/*',
        // Tooling, and the repository's own configuration: not a workspace member, so it needs a project of its own.
        { test: { name: 'scripts', root: './scripts', include: ['**/*.test.ts'] } },
      ],
    },
  }),
);

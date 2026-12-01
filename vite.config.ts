import { recommended } from '@effect/tsgo/oxlint-presets';
import { defineConfig } from 'vite-plus';

export default defineConfig({
  fmt: {
    // The vendored schemas are kept byte-identical to what they were published as, so re-vendoring one stays a clean diff. The skills are formatted once, under `.agents`, which `.claude` links to.
    ignorePatterns: ['scripts/schemas/**', '.claude/**'],
    singleQuote: true,
    // Imports ordered by oxfmt, so no file keeps an order of its own.
    sortImports: true,
  },
  lint: {
    // The skills are checked once, under `.agents`, which `.claude` links to.
    ignorePatterns: ['.claude/**'],
    extends: [recommended],
    rules: {
      'eslint/no-fallthrough': 'error',
      'eslint/no-unreachable': 'error',
      'eslint/no-unused-labels': 'error',
      'eslint/no-unused-vars': 'error',
      'typescript/consistent-return': 'error',
      'typescript/consistent-type-assertions': ['error', { assertionStyle: 'never' }],
      'typescript/no-explicit-any': 'error',
      'typescript/no-non-null-assertion': 'error',
    },
    options: {
      typeAware: true,
      typeCheck: true,
    },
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
  staged: {
    '*': 'vp check --fix',
  },
  test: {
    projects: [
      'applications/*',
      'libraries/*',
      // Tooling, and the repository's own configuration: not a workspace member, so it needs a project of its own.
      { test: { name: 'scripts', root: './scripts', include: ['**/*.test.ts'] } },
    ],
  },
});

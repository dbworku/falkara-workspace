import { recommended } from '@effect/tsgo/oxlint-presets';
import type { UserConfig } from 'vite-plus';

/**
 * The configuration of Vite+ that every project of Falkara Workspace starts from: how oxfmt formats
 * the project, which rules of oxlint hold beside the recommended rules of Effect, and what runs on
 * every staged file.
 *
 * A project merges its own configuration into it with `mergeConfig` of Vite+, so that the project
 * takes every change of these settings with a new version of the package.
 *
 * @example
 * ```ts
 * import { workspace } from '@falkara/workspace/vite';
 * import { defineConfig, mergeConfig } from 'vite-plus';
 *
 * export default defineConfig(mergeConfig(workspace, { fmt: { ignorePatterns: ['vendor/**'] } }));
 * ```
 */
export const workspace: UserConfig = {
  fmt: {
    singleQuote: true,
    sortImports: true,
  },
  lint: {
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
  },
  staged: {
    '*': 'vp check --fix',
  },
};

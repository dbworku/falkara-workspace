import { defineConfig } from 'vite-plus';

export default defineConfig({
  fmt: {
    singleQuote: true,
  },
  staged: {
    '*': 'vp check --fix',
  },
  lint: {
    jsPlugins: [{ name: 'vite-plus', specifier: 'vite-plus/oxlint-plugin' }],
    categories: { correctness: 'error', suspicious: 'error', perf: 'error' },
    rules: {
      'vite-plus/prefer-vite-plus-imports': 'error',
      'typescript/no-explicit-any': 'error',
      'typescript/consistent-type-assertions': ['error', { assertionStyle: 'never' }],
      'typescript/no-non-null-assertion': 'error',
      'eslint/no-fallthrough': 'error',
      'eslint/no-unreachable': 'error',
      'eslint/no-unused-labels': 'error',
      'eslint/no-unused-vars': 'error',
      'typescript/consistent-return': 'error',
    },
    options: { typeAware: true, typeCheck: true },
  },
});

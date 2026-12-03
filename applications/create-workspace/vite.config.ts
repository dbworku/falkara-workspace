import { defineConfig } from 'vite-plus';

import { legal } from '../../scripts/pack';

export default defineConfig({
  pack: {
    entry: './src/Entrypoint.ts',
    // The scaffolder reads its templates as files at run time, from beside the bundle.
    copy: [{ from: '../../libraries/cli-workspace/src/templates', to: 'dist' }],
    hooks: { 'build:done': legal },
  },
  test: {
    // The templates copied beside the bundle hold the tests of a new project, which run where the project is scaffolded and installed, and which Vitest leaves out here.
    exclude: ['dist/**', 'node_modules/**'],
  },
});

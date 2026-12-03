import { defineConfig } from 'vite-plus';

export default defineConfig({
  pack: {
    entry: 'src/Entrypoint.ts',
    // The scaffolder of Workspace reads its templates as files at run time, from beside the bundle.
    copy: [{ from: '../cli-workspace/src/templates', to: 'dist' }],
  },
  test: {
    // The templates copied beside the bundle hold the tests of a new project, which run where the project is scaffolded and installed, and which Vitest leaves out here.
    exclude: ['dist/**', 'node_modules/**'],
    // Type tests checked by TypeScript beside the tests Vitest runs.
    typecheck: { enabled: true, include: ['src/**/*.test.ts'] },
  },
});

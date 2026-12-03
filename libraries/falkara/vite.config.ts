import { defineConfig } from 'vite-plus';

export default defineConfig({
  pack: {
    entry: 'src/Entrypoint.ts',
    // The command `export` instantiates the kernel of Lean from the build of the checker and its image, read as files at run time from beside the bundle, so the checker is built first, by `lake build Export checker` in `theory` and `make -C applications/checker/wasm`.
    copy: [
      { from: '../../applications/checker/build/checker.mjs', to: 'dist/checker' },
      { from: '../../applications/checker/build/checker.wasm', to: 'dist/checker' },
      { from: '../../applications/checker/assets/Simulation.export', to: 'dist/checker' },
      // The command `edit` serves the editor and its checker for workerd, which `applications/checker/scripts/SelfHosted.ts` writes after the editor is built.
      { from: '../../applications/checker/build/self-hosted', to: 'dist' },
      // The command `workspace create` reads its templates as files at run time, from beside the bundle.
      { from: '../cli-workspace/src/templates', to: 'dist' },
    ],
  },
  test: {
    // The templates copied beside the bundle hold the tests of a new project, which run where the project is scaffolded and installed, and which Vitest leaves out here.
    exclude: ['dist/**', 'node_modules/**'],
    // Type tests checked by TypeScript beside the tests Vitest runs.
    typecheck: { enabled: true, include: ['src/**/*.test.ts'] },
  },
});

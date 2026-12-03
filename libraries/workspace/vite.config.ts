import { defineConfig } from 'vite-plus';

export default defineConfig({
  pack: {
    // The modules of the library, each packed by Vite+ as an entry with its declarations.
    entry: ['src/**/*.ts', '!src/**/*.test.ts'],
    // The declarations of the modules emitted by the config of the source, as `tsconfig.json` only references the config of each environment.
    tsconfig: 'tsconfig.app.json',
    // Every module ships as a file of its own, so that a project loads only the configuration it imports.
    unbundle: true,
  },
  test: {
    // Type tests checked by TypeScript beside the tests Vitest runs.
    typecheck: { enabled: true, include: ['**/*.test.ts'], tsconfig: 'tsconfig.test.json' },
  },
});

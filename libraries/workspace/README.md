# Falkara Workspace

Falkara Workspace holds the configuration that every project of [Falkara Workspace](https://workspace.falkara.com) starts from. A project merges its own settings into it, so the project takes every change of the toolchain with a new version of this package instead of an edit by hand.

## Vite+

`@falkara/workspace/vite` gives the configuration of [Vite+](https://viteplus.dev/): how oxfmt formats the project, which rules of oxlint hold beside the recommended rules of [Effect](https://effect.website/), and what runs on every staged file.

```ts
import { workspace } from '@falkara/workspace/vite';
import { defineConfig, mergeConfig } from 'vite-plus';

export default defineConfig(mergeConfig(workspace, { fmt: { ignorePatterns: ['vendor/**'] } }));
```

## TypeScript

`@falkara/workspace/tsconfig` gives the options of TypeScript that are the same in every project: its strictness, the rules left to oxlint, and the language service of Effect. A project extends it and adds what describes where its code runs.

```jsonc
{
  "extends": "@falkara/workspace/tsconfig",
  "compilerOptions": {
    "lib": ["es2024"], // Built-in API checked against Node.js 22.
    "module": "preserve", // Imports resolved by Rolldown instead.
  },
  "include": ["src/**/*.ts"],
}
```

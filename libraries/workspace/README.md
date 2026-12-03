# Falkara Workspace

Falkara Workspace holds the configuration that every project of [Falkara Workspace](https://workspace.falkara.com) starts from. A project merges its own settings into it, so the project takes every change of the toolchain with a new version of this package instead of an edit by hand.

## Vite+

`@falkara/workspace/vite` gives the configuration of [Vite+](https://viteplus.dev/): how oxfmt formats the project, which rules of oxlint hold beside the recommended rules of [Effect](https://effect.website/), and what runs on every staged file.

```ts
import { workspace } from '@falkara/workspace/vite';
import { defineConfig, mergeConfig } from 'vite-plus';

export default defineConfig(mergeConfig(workspace, { fmt: { ignorePatterns: ['vendor/**'] } }));
```

import { workspace } from '@falkara/workspace/vite';
import { defineConfig, mergeConfig } from 'vite-plus';

// The configuration of Falkara Workspace, which a new version of `@falkara/workspace` changes, with the settings of this project merged into it.
export default defineConfig(mergeConfig(workspace, {}));

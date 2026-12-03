import type { Files } from '@falkara/cli-core';
import { Effect, FileSystem, Path } from 'effect';

import * as Package from '#src/Package';

/**
 * What a new workspace is made of.
 *
 * Read from real files under `templates/` rather than written as strings, so
 * `vp check` lints, formats and type-checks a template like any other source.
 * Each binary's pack config copies `templates/` next to its bundle, where the
 * same relative URL finds it as it does beside this module. The
 * `package.json` alone is written by `Package`, as its fields differ by the
 * kind of the project.
 */
export type Workspace = Package.Project;

// Placeholders are written as `{{key}}`, which stays valid in Markdown and inside JSON strings, so a template file still passes the check that reads it.
const fill = (contents: string, workspace: Workspace): string =>
  contents.replaceAll('{{name}}', workspace.name);

/**
 * The files a fresh workspace starts life with, read from the `blank`
 * template.
 *
 * Every file is `fail` on conflict, the default, so scaffolding into a
 * directory that already holds one stops rather than quietly replacing it, and
 * `-f` is how someone says they meant it.
 *
 * @param workspace What the run settled on for the new project.
 */
export const forWorkspace = Effect.fnUntraced(function* (workspace: Workspace) {
  const fileSystem = yield* FileSystem.FileSystem;
  const path = yield* Path.Path;

  // A template that cannot be found or read is a fault in how the binary was built, and nothing the person running it can act on.
  return yield* Effect.orDie(
    Effect.gen(function* () {
      const root = yield* path.fromFileUrl(new URL('templates/blank/', import.meta.url));
      const entries = yield* fileSystem.glob('**', { root, dot: true });

      const files: Array<Files.File> = [];
      for (const entry of entries) {
        const absolute = path.join(root, entry);
        const info = yield* fileSystem.stat(absolute);
        if (info.type !== 'File') {
          continue;
        }
        files.push({
          path: entry,
          contents: fill(yield* fileSystem.readFileString(absolute), workspace),
        });
      }
      files.push({ path: 'package.json', contents: Package.manifestOf(workspace) });
      return files;
    }),
  );
});

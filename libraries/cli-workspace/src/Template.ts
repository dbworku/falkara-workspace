import type { Files } from '@falkara/cli-core';
import { Effect, FileSystem, Path, PathFilter } from 'effect';

import * as Package from '#src/Package';

/**
 * What a new workspace is made of.
 *
 * Read from real files under `templates/` rather than written as strings, so
 * `vp check` lints, formats and type-checks a template like any other source,
 * and Vitest runs its tests. Each binary's pack config copies `templates/`
 * next to its bundle, where the same relative URL finds it as it does beside
 * this module. The `package.json` alone is written by `Package`, as its fields
 * differ by the kind of the project.
 */
export type Workspace = Package.Project;

// Placeholders are written as `{{key}}`, which stays valid in Markdown and inside JSON strings, so a template file still passes the check that reads it.
const fill = (contents: string, workspace: Workspace): string =>
  contents.replaceAll('{{name}}', workspace.name);

// A file whose name npm would leave out of a published package, kept under another name in the template and written under its own, as `.gitignore` is.
const renamed: Readonly<Record<string, string>> = { gitignore: '.gitignore' };

/**
 * The files a fresh workspace starts life with: those of the `common`
 * template, those of the template of its kind, and its `package.json`.
 *
 * Every file is `fail` on conflict, the default, so scaffolding into a
 * directory that already holds one stops rather than quietly replacing it, and
 * `-f` is how someone says they meant it.
 *
 * @param workspace What the run settled on for the new project.
 */
export const forWorkspace = (workspace: Workspace) => filesOf(workspace, true, {});

/**
 * The files a package made from a design starts with: those of a fresh workspace of its kind but the starter code under `src/`, whose place the program of the design takes, and a `package.json` that depends on what the program imports, `Package.designDependencies`.
 *
 * @param workspace The name and the kind of the package, as the design says them.
 */
export const forDesign = (workspace: Workspace) =>
  filesOf(workspace, false, Package.designDependencies);

// The files of the templates of a workspace, with or without their starter code under `src/`, and its `package.json` with the dependencies its code requires.
const filesOf = Effect.fnUntraced(function* (
  workspace: Workspace,
  source: boolean,
  requires: Readonly<Record<string, string>>,
) {
  const fileSystem = yield* FileSystem.FileSystem;
  const path = yield* Path.Path;

  // A template that cannot be found or read is a fault in how the binary was built, and nothing the person running it can act on.
  return yield* Effect.orDie(
    Effect.gen(function* () {
      const files: Array<Files.File> = [];
      for (const template of ['common', workspace.kind]) {
        const root = yield* path.fromFileUrl(new URL(`templates/${template}/`, import.meta.url));
        // Every file of the template, those whose names start with a dot included.
        const entries = yield* fileSystem.glob(PathFilter.select('**', { dot: true }), { root });
        for (const entry of entries) {
          const absolute = path.join(root, entry);
          const info = yield* fileSystem.stat(absolute);
          if (info.type !== 'File' || (!source && entry.startsWith('src/'))) {
            continue;
          }
          files.push({
            path: renamed[entry] ?? entry,
            contents: fill(yield* fileSystem.readFileString(absolute), workspace),
          });
        }
      }
      files.push({ path: 'package.json', contents: Package.manifestOf(workspace, requires) });
      return files;
    }),
  );
});

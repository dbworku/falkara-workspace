import {
  getCompatibility,
  getToolingCompatibility,
} from '@alchemy.run/cloudflare/Workers/Compatibility';
import {
  WorkerBundle,
  workerBundleOptions,
} from '@alchemy.run/cloudflare/Workers/Sources/Rolldown';
import { NodeRuntime, NodeServices } from '@effect/platform-node';
import { Effect, FileSystem, Path } from 'effect';

/** The compatibility date of the Worker as the stack declares it, which the editor runs it at. */
const date = '2026-10-26';

/**
 * Writes the editor that runs on one machine into `applications/checker/build/self-hosted`, as `npx workerd serve wrangler.json` serves it with the open-source runtime of Cloudflare: the Worker of the checker bundled as Alchemy bundles it for a deploy, with its Durable Object, its glue, its module of WebAssembly, and the image of the theory under the extension `.bin`, which workerd reads as a module of data; the document of the editor and its assets as `vp build` writes them; and the configuration of workerd, which serves the checker under `/design/` and every other path from the files of the editor, as the stack on Cloudflare does. A proof of concept until Alchemy runs a stack on workerd itself. The checker and the editor have to be built first.
 */
const program = Effect.gen(function* () {
  const fileSystem = yield* FileSystem.FileSystem;
  const path = yield* Path.Path;
  const bundler = yield* WorkerBundle;
  const root = yield* path.fromFileUrl(new URL('..', import.meta.url));
  const directory = path.join(root, 'build', 'self-hosted');
  const main = path.join(root, 'src', 'Worker.ts');
  const checker = path.join(directory, 'checker');
  yield* fileSystem.remove(directory, { recursive: true, force: true });
  const props = {
    main,
    isExternal: true,
    compatibility: { date },
    rules: [{ type: 'Data' as const, globs: ['**/*.export'] }],
    build: { output: { dir: checker, cleanDir: true } },
  };
  const compatibility = getCompatibility(props);
  const bundle = yield* bundler.build(
    workerBundleOptions({
      id: 'Checker',
      props,
      compatibility: getToolingCompatibility(compatibility, main),
      stack: { name: 'FalkaraWorkspace', stage: 'self-hosted' },
    }),
  );
  const files = bundle.files.map((file) => file.path);
  const entry = files.find((file) => file.endsWith('.js') || file.endsWith('.mjs'));
  const data = files.find((file) => file.endsWith('.export'));
  if (entry === undefined || data === undefined)
    return yield* Effect.die('The bundle of the checker holds no module or no image.');
  // The image under the extension that workerd reads a module of data by, and the import of it in the module of the Worker.
  const renamed = data.replace(/\.export$/, '.bin');
  yield* fileSystem.rename(path.join(checker, data), path.join(checker, renamed));
  const module = yield* fileSystem.readFileString(path.join(checker, entry));
  yield* fileSystem.writeFileString(
    path.join(checker, entry),
    module.replaceAll(`"./${data}"`, `"./${renamed}"`).replaceAll(`'./${data}'`, `'./${renamed}'`),
  );
  // The document of the editor and its assets, as `vp build` writes them.
  yield* fileSystem.copy(path.join(root, '..', 'editor', 'dist'), path.join(directory, 'editor'));
  yield* fileSystem.writeFileString(
    path.join(directory, 'wrangler.json'),
    JSON.stringify(
      {
        name: 'falkara-workspace',
        main: `checker/${entry}`,
        no_bundle: true,
        compatibility_date: compatibility.date,
        compatibility_flags: compatibility.flags,
        durable_objects: { bindings: [{ name: 'Checker', class_name: 'Checker' }] },
        migrations: [{ tag: 'v1', new_sqlite_classes: ['Checker'] }],
        assets: {
          directory: 'editor',
          html_handling: 'auto-trailing-slash',
          not_found_handling: 'none',
          run_worker_first: ['/design/*'],
        },
      },
      null,
      2,
    ),
  );
  return yield* Effect.log(
    `Wrote ${directory}`,
    bundle.files.map((file) => file.path),
  );
});

NodeRuntime.runMain(program.pipe(Effect.provide(NodeServices.layer)));

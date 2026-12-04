import { Console, Context, Effect, FileSystem, Path } from 'effect';
import { Flag } from 'effect/cli';
import { ChildProcess } from 'effect/process';

/** The version of workerd, the open-source runtime of Cloudflare, that serves the editor, the first that serves a Worker by its `wrangler.json` with Durable Objects and static assets. */
export const workerdVersion = '1.20261202.1';

/**
 * Where the editor that runs on one machine lies: the directory that `applications/checker/scripts/SelfHosted.ts` writes, with the Worker of the checker, the files of the editor, and the `wrangler.json` that workerd serves them by, which a binary ships beside its bundle.
 */
export class SelfHosted extends Context.Service<SelfHosted, { readonly directory: URL }>()(
  '@falkara/cli-workspace/Edit/SelfHosted',
) {}

const port = Flag.Int('port').pipe(
  Flag.withAlias('p'),
  Flag.withDescription('The port of localhost the editor is served on.'),
  Flag.withDefault(8787),
);

/**
 * Every flag that the command accepts.
 *
 * Exported for the binaries that put a name to them, as the name a command answers to differs by binary.
 */
export const flags = { port };

/** What the invocation said. */
export interface Inputs {
  readonly port: number;
}

/**
 * Serves the editor and its checker on this machine with workerd, which `npx` fetches at the version the command names, the checker under `/design/` and every other path from the files of the editor, as Cloudflare serves them, until the process is stopped. The state of the Durable Object of the checker lies in a directory of the system of its own, removed when the command ends, as the checker keeps nothing. A proof of concept, until Alchemy runs the stack on workerd itself.
 *
 * @param inputs What the invocation said.
 */
export const handler = Effect.fnUntraced(function* (inputs: Inputs) {
  const fileSystem = yield* FileSystem.FileSystem;
  const path = yield* Path.Path;
  const { directory } = yield* SelfHosted;
  const root = yield* path.fromFileUrl(directory);
  const state = yield* fileSystem.makeTempDirectoryScoped({ prefix: 'falkara-edit-' });
  yield* Console.log(
    `Serving the editor on http://localhost:${inputs.port} with workerd ${workerdVersion}. Stop it with Ctrl-C.`,
  );
  const workerd = yield* ChildProcess.make(
    'npx',
    [
      '--yes',
      `workerd@${workerdVersion}`,
      'serve',
      path.join(root, 'wrangler.json'),
      '--experimental',
      '--socket-addr',
      `http=localhost:${inputs.port}`,
      '--data-dir',
      state,
    ],
    { stdout: 'inherit', stderr: 'inherit' },
  );
  return yield* workerd.exitCode;
}, Effect.scoped);

/** What the command says it is for, wherever it is mounted. */
export const description =
  'Serve the editor and the kernel of Lean that checks it on this machine, with workerd.';

import { NodeRuntime, NodeServices } from '@effect/platform-node';
import { Array, Data, Effect, FileSystem, Option, Path } from 'effect';
import { ChildProcess, ChildProcessSpawner } from 'effect/process';

/** A step of the test failed, as its command exits otherwise than with 0. */
class StepFailed extends Data.TaggedError('StepFailed')<{
  readonly step: string;
  readonly exitCode: number;
}> {}

/** A step of the test gave another output than the one the test expects. */
class UnexpectedOutput extends Data.TaggedError('UnexpectedOutput')<{
  readonly step: string;
  readonly expected: string;
  readonly output: string;
}> {}

/** The kinds of project that `--kind` takes, each scaffolded once. */
const kinds = ['library', 'application', 'private'] as const;

/**
 * Scaffolds a Workspace project of every kind with the packed binary of `create-falkara`, installs it with
 * `@falkara/workspace` as npm would publish it, and fails where the project fails its own check, its
 * own tests, or its own build, or where an application, once built, prints another greeting than
 * the template gives. Every project lies in a temporary directory that the test removes, and every
 * run keeps its decision on telemetry there too. `create-falkara` and the library have to be packed
 * first.
 */
const program = Effect.gen(function* () {
  const fileSystem = yield* FileSystem.FileSystem;
  const path = yield* Path.Path;
  const spawner = yield* ChildProcessSpawner.ChildProcessSpawner;
  const root = yield* path.fromFileUrl(new URL('../../../', import.meta.url));
  const binary = path.join(root, 'libraries', 'create-falkara', 'dist', 'Entrypoint.mjs');
  const directory = yield* fileSystem.makeTempDirectoryScoped({ prefix: 'create-falkara-' });
  // The scaffolder runs as in continuous integration, with no terminal to ask in, and keeps its decision on telemetry beside the projects rather than in the configuration of the person running the test.
  const env = { CI: '1', XDG_CONFIG_HOME: path.join(directory, 'config') };

  // Runs a command of a step in a directory with its output shown, failing where the command fails.
  const run = (step: string, command: string, args: ReadonlyArray<string>, cwd: string) =>
    Effect.scoped(
      Effect.gen(function* () {
        const process = yield* ChildProcess.make(command, args, {
          cwd,
          env,
          extendEnv: true,
          stdout: 'inherit',
          stderr: 'inherit',
        });
        return yield* process.exitCode.pipe(
          Effect.filterOrFail(
            (exitCode) => exitCode === 0,
            (exitCode) => new StepFailed({ step, exitCode }),
          ),
        );
      }),
    );

  // The library as npm would publish it, whose file npm names as the last line it prints.
  const packed = yield* spawner.lines(
    ChildProcess.make('npm', ['pack', '--pack-destination', directory], {
      cwd: path.join(root, 'libraries', 'workspace'),
    }),
  );
  const tarball = path.join(
    directory,
    Option.getOrElse(Array.last(packed), () => ''),
  );

  yield* Effect.forEach(
    kinds,
    (kind) =>
      Effect.gen(function* () {
        const project = path.join(directory, kind);
        yield* run(
          `scaffold ${kind}`,
          'node',
          [
            binary,
            'workspace',
            '--name',
            `demo-${kind}`,
            '--directory',
            kind,
            '--kind',
            kind,
            '--no-install',
          ],
          directory,
        );
        // The version of the library that the project names is published only when the library is released, so the project takes the packed library in its place.
        yield* run(
          `take the packed library in ${kind}`,
          'npm',
          ['pkg', 'set', `devDependencies.@falkara/workspace=file:${tarball}`],
          project,
        );
        yield* run(`install ${kind}`, 'npm', ['install', '--no-audit', '--no-fund'], project);
        yield* run(`check ${kind}`, 'npx', ['vp', 'check'], project);
        yield* run(`test ${kind}`, 'npx', ['vp', 'test'], project);
        // A private project is never published, so it has nothing to build.
        if (kind !== 'private') {
          yield* run(`pack ${kind}`, 'npx', ['vp', 'pack'], project);
        }
        if (kind === 'application') {
          const output = yield* spawner.string(
            ChildProcess.make('node', [path.join(project, 'dist', 'Entrypoint.mjs')], {
              cwd: project,
            }),
          );
          if (output.trim() !== 'Hello, world!') {
            return yield* new UnexpectedOutput({
              step: 'run application',
              expected: 'Hello, world!',
              output,
            });
          }
        }
        return yield* Effect.log(`${kind} scaffolded and checked`);
      }),
    { discard: true },
  );
});

NodeRuntime.runMain(program.pipe(Effect.scoped, Effect.provide(NodeServices.layer)));

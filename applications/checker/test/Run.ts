import { createRequire } from 'node:module';

import {
  getCompatibility,
  getToolingCompatibility,
} from '@alchemy.run/cloudflare/Workers/Compatibility';
import {
  WorkerBundle,
  workerBundleOptions,
} from '@alchemy.run/cloudflare/Workers/Sources/Rolldown';
import { NodeRuntime, NodeServices } from '@effect/platform-node';
import { Data, Effect, FileSystem, Path, Schema } from 'effect';
import { ChildProcess } from 'effect/process';

/** The test of the Worker failed, as `workerd test` exits otherwise than with 0. */
class TestFailed extends Data.TaggedError('TestFailed')<{ readonly exitCode: number }> {}

/** The compatibility date of the Worker as the stack declares it, which the test runs it at. */
const date = '2026-10-26';

/** The id of the module that stands in for the image in a Worker whose image is corrupted. */
const corruptedImage = '\0falkara:corrupted-image';

/**
 * Bundles the Worker of the checker as Alchemy bundles it for a deploy, with its own bundler and the props the stack declares, together with the Workers of the test, has `workerd test` run them once with the Durable Object of each, and fails where a check fails.
 *
 * The Workers are the checker as it is deployed; the checker with an image whose value of `Falkara.Simulation.MealyMachine.scale` has one byte changed, and the checker with an image whose proof of `Falkara.Simulation.MealyMachine._proof_1` has one byte changed; the checker with an image whose value of `Falkara.Simulation.MealyMachine.parallel` is that of `Falkara.Simulation.MealyMachine.series`, and the checker with an image whose proof of `Nat.add_comm` is that of `Nat.add_assoc`, two images that stay well-formed and are wrong, as the donor of each is written before the declaration that takes its value and the export names no expression before it is written; each bundled with its image module replaced by the image that `Corrupted.ts` derives from the image of the checker; and `Test.ts`, the test that calls the five. Everything is written into `applications/checker/build/test`, and the checker has to be built into `applications/checker/build` first.
 */
const program = Effect.gen(function* () {
  const fileSystem = yield* FileSystem.FileSystem;
  const path = yield* Path.Path;
  const bundler = yield* WorkerBundle;
  const root = yield* path.fromFileUrl(new URL('..', import.meta.url));
  const directory = path.join(root, 'build', 'test');
  const workers = yield* Effect.forEach(
    [
      { name: 'checker', main: path.join(root, 'src', 'Worker.ts'), corruption: undefined },
      {
        name: 'corruptedValue',
        main: path.join(root, 'src', 'Worker.ts'),
        corruption: `corrupted(image, ${JSON.stringify('Falkara.Simulation.MealyMachine.scale')})`,
      },
      {
        name: 'corruptedProof',
        main: path.join(root, 'src', 'Worker.ts'),
        corruption: `corrupted(image, ${JSON.stringify('Falkara.Simulation.MealyMachine._proof_1')})`,
      },
      {
        name: 'swappedValue',
        main: path.join(root, 'src', 'Worker.ts'),
        corruption: `swapped(image, ${JSON.stringify('Falkara.Simulation.MealyMachine.parallel')}, ${JSON.stringify('Falkara.Simulation.MealyMachine.series')})`,
      },
      {
        name: 'swappedProof',
        main: path.join(root, 'src', 'Worker.ts'),
        corruption: `swapped(image, ${JSON.stringify('Nat.add_comm')}, ${JSON.stringify('Nat.add_assoc')})`,
      },
      { name: 'test', main: path.join(root, 'test', 'Test.ts'), corruption: undefined },
    ],
    ({ name, main, corruption }) =>
      Effect.gen(function* () {
        // The props of the Worker as the stack declares them, which Alchemy marks external, as they come without an implementation in Effect.
        const props = {
          main,
          isExternal: true,
          compatibility: { date },
          rules: [{ type: 'Data' as const, globs: ['**/*.export'] }],
          build: {
            input: {
              plugins:
                corruption === undefined
                  ? []
                  : [
                      {
                        name: 'falkara:corrupted-image',
                        resolveId: (source: string, importer: string | undefined) =>
                          source.endsWith('/Simulation.export') && importer !== corruptedImage
                            ? corruptedImage
                            : null,
                        load: (id: string) =>
                          id === corruptedImage
                            ? [
                                `import image from ${JSON.stringify(path.join(root, 'assets', 'Simulation.export'))};`,
                                `import { corrupted, swapped } from ${JSON.stringify(path.join(root, 'test', 'Corrupted.ts'))};`,
                                `import { Option } from 'effect';`,
                                // An image that holds no declaration of the name is replaced by an empty one, which the kernel refuses without naming the declaration, so the test fails.
                                `export default Option.getOrElse(${corruption}, () => new ArrayBuffer(0));`,
                              ].join('\n')
                            : null,
                      },
                    ],
            },
            output: { dir: path.join(directory, name), cleanDir: true },
          },
        };
        const compatibility = getCompatibility(props);
        const bundle = yield* bundler.build(
          workerBundleOptions({
            id: name,
            props,
            compatibility: getToolingCompatibility(compatibility, main),
            stack: { name: 'FalkaraWorkspace', stage: 'test' },
          }),
        );
        return {
          name,
          compatibility,
          // Every module of the bundle by its kind in workerd, as Cloudflare takes it on upload; the source maps stay out.
          modules: bundle.files
            .map((file) => file.path)
            .filter((file) => !file.endsWith('.map'))
            .map((file) =>
              file.endsWith('.wasm')
                ? `(name = "${file}", wasm = embed "${name}/${file}")`
                : file.endsWith('.export')
                  ? `(name = "${file}", data = embed "${name}/${file}")`
                  : `(name = "${file}", esModule = embed "${name}/${file}")`,
            ),
        };
      }),
  );
  // The configuration of workerd: every Worker as Cloudflare runs it, the checkers with their Durable Object in memory, and the test bound to the three checkers.
  const config = path.join(directory, 'config.capnp');
  yield* fileSystem.writeFileString(
    config,
    [
      'using Workerd = import "/workerd/workerd.capnp";',
      '',
      'const config :Workerd.Config = (',
      `  services = [${workers.map(({ name }) => `(name = "${name}", worker = .${name})`).join(', ')}],`,
      ');',
      ...workers.map(({ name, compatibility, modules }) =>
        [
          '',
          `const ${name} :Workerd.Worker = (`,
          `  modules = [${modules.join(', ')}],`,
          `  compatibilityDate = "${compatibility.date}",`,
          `  compatibilityFlags = [${compatibility.flags.map((flag) => `"${flag}"`).join(', ')}],`,
          ...(name === 'test'
            ? [
                `  bindings = [${workers
                  .filter((worker) => worker.name !== 'test')
                  .map((worker) => `(name = "${worker.name}", service = "${worker.name}")`)
                  .join(', ')}],`,
              ]
            : [
                '  bindings = [(name = "Checker", durableObjectNamespace = "Checker")],',
                `  durableObjectNamespaces = [(className = "Checker", uniqueKey = "${name}-Checker", enableSql = true)],`,
                '  durableObjectStorage = (inMemory = void),',
              ]),
          ');',
        ].join('\n'),
      ),
      '',
    ].join('\n'),
  );
  // The binary of workerd that Alchemy's runtime for Cloudflare depends on, found as Node.js resolves it from there, as the workspace depends on no workerd of its own.
  const { default: workerd } = yield* Schema.decodeUnknownEffect(
    Schema.Struct({ default: Schema.String }),
  )(
    createRequire(
      createRequire(import.meta.resolve('@alchemy.run/cloudflare')).resolve(
        '@alchemy.run/cloudflare-runtime/package.json',
      ),
    )('workerd'),
  );
  return yield* Effect.scoped(
    Effect.gen(function* () {
      const test = yield* ChildProcess.make(workerd, ['test', '--experimental', config], {
        stdout: 'inherit',
        stderr: 'inherit',
      });
      return yield* test.exitCode.pipe(
        Effect.filterOrFail(
          (exitCode) => exitCode === 0,
          (exitCode) => new TestFailed({ exitCode }),
        ),
      );
    }),
  );
});

NodeRuntime.runMain(program.pipe(Effect.provide(NodeServices.layer)));

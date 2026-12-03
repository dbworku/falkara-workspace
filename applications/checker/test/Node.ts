import { NodeRuntime, NodeServices } from '@effect/platform-node';
import { type Glue, Kernel } from '@falkara/kernel';
import { Clock, Data, Effect, FileSystem, Path, Schema } from 'effect';

/** A check of the test that does not hold, with what was expected and what came. */
class Failed extends Data.TaggedError('Failed')<{ readonly message: string }> {}

/** A schema of what the test compares of the diagnostics of a design: whether Lean accepts it, every refusal, and the run that the kernel of Lean computed, which the kernel and the program `design` give alike. */
const Answer = Schema.Struct({
  accepted: Schema.Boolean,
  refusals: Schema.Array(
    Schema.Struct({ kind: Schema.String, box: Schema.optionalKey(Schema.String) }),
  ),
  run: Schema.optionalKey(Schema.Json),
});

/** Whether two answers agree on acceptance, refusals and run, whatever the order of the keys of their objects. */
const sameRun = Schema.toEquivalence(Answer);

/** The diagrams of signals of the editor that the kernel checks, each beside the diagnostics that the program `design` wrote of it. */
const samples = ['Accumulator', 'Twice', 'Threshold'];

/**
 * Has the kernel of Lean, built for WebAssembly, check every sample diagram of signals of the editor in Node.js, as a command line would run it, from the glue, the module and the image that the build of the checker writes, and fails where its diagnostics differ from those of the program `design` in acceptance, refusals, or run. It logs how long the kernel takes to check the image and every design. The checker has to be built into `applications/checker/build` first.
 */
const program = Effect.gen(function* () {
  const fileSystem = yield* FileSystem.FileSystem;
  const path = yield* Path.Path;
  const root = yield* path.fromFileUrl(new URL('../../../', import.meta.url));
  const checker = path.join(root, 'applications', 'checker');
  // The glue of Emscripten, read as the module of JavaScript it is.
  const { default: glue } = yield* Effect.promise(
    (): Promise<{ readonly default: Glue }> => import(path.join(checker, 'build', 'checker.mjs')),
  );
  // The module of WebAssembly, compiled as Node.js compiles one.
  const module = yield* Kernel.compile(
    yield* fileSystem.readFile(path.join(checker, 'build', 'checker.wasm')),
  );
  const image = yield* fileSystem.readFile(path.join(checker, 'assets', 'Simulation.export'));
  const started = yield* Clock.currentTimeMillis;
  const kernel = yield* Kernel.make({ glue, module, image });
  yield* Effect.log(
    `image ${kernel.image} checked in ${(yield* Clock.currentTimeMillis) - started} ms`,
  );
  return yield* Effect.forEach(
    samples,
    (name) =>
      Effect.gen(function* () {
        const designs = path.join(root, 'applications', 'editor', 'designs');
        const design = yield* fileSystem.readFile(path.join(designs, `${name}.wiring.json`));
        const before = yield* Clock.currentTimeMillis;
        const answer = yield* Schema.decodeUnknownEffect(Answer)(yield* kernel.check(name, design));
        const checked = (yield* Clock.currentTimeMillis) - before;
        const written = yield* Schema.decodeEffect(Schema.fromJsonString(Answer))(
          yield* fileSystem.readFileString(path.join(designs, `${name}.wiring.diagnostics.json`)),
        );
        if (!answer.accepted || !sameRun(answer, written))
          return yield* new Failed({
            message: `Expected ${name} accepted with the run the program design gives, and the kernel answers ${JSON.stringify(answer)}`,
          });
        return yield* Effect.log(`${name} checked in ${checked} ms`);
      }),
    { discard: true },
  );
});

NodeRuntime.runMain(program.pipe(Effect.provide(NodeServices.layer)));

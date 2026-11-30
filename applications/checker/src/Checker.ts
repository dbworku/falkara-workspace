import { Context, Duration, Effect, Layer, Queue, Schema, Semaphore } from 'effect';

import image from '../assets/Simulation.export';
import create from '../build/checker.mjs';
import module from '../build/checker.wasm';
import { CheckerUnavailable, ImageRejected } from './Api';

/** A schema of what `init` prints where the kernel of Lean accepts the image: the number of its constants and its identity, the hash of its bytes, which the palette of the editor gives too. */
const Loaded = Schema.fromJsonString(
  Schema.Struct({
    /** The number of constants the kernel of Lean replayed. */
    constants: Schema.Int,
    /** The identity of the image, the hash of its bytes in hexadecimal. */
    image: Schema.String,
  }),
);

/** A schema of what `init` prints where the kernel of Lean refuses the image: the reason. */
const Refused = Schema.fromJsonString(
  Schema.Struct({
    /** Why the kernel of Lean refuses the image. */
    refused: Schema.String,
  }),
);

/** A schema of what `check` prints: the diagnostics of the design, which the Worker answers as they are. */
const Diagnostics = Schema.fromJsonString(Schema.Json);

/** The path in the file system of Emscripten the image is written to for `init`, and removed from once the checker holds it. */
const imagePath = '/Simulation.export';

/**
 * Instantiates the checker, writes the image into its file system, and has the kernel of Lean check the image, by `init`; then the checker holds the environment the image gives across calls of its `main`, as Emscripten keeps the instance alive between them, and checks every design against it, by `check`.
 *
 * Every call of `main` runs under one permit, as the file it reads and the lines it prints belong to it alone, and fails with `CheckerUnavailable` where the instance crashes.
 */
const instantiate = Effect.gen(function* () {
  const output = yield* Queue.unbounded<string>();
  const errors = yield* Queue.unbounded<string>();
  const checker = yield* Effect.tryPromise({
    try: () =>
      create({
        print: (line) => void Queue.offerUnsafe(output, line),
        printErr: (line) => void Queue.offerUnsafe(errors, line),
        // Workers compile no WebAssembly at run time, so the glue takes the module that Cloudflare compiled with the script.
        instantiateWasm: (imports, receive) => {
          const instance = new WebAssembly.Instance(module, imports);
          receive(instance, module);
          return instance.exports;
        },
      }),
    catch: (cause) =>
      new CheckerUnavailable({ reason: `The checker could not be instantiated: ${String(cause)}` }),
  });
  const permit = yield* Semaphore.make(1);
  // Writes a file for `main` to read, calls `main` with the arguments, and removes the file, giving the code `main` exits with and the lines it printed.
  const run = (path: string, bytes: Uint8Array, args: ReadonlyArray<string>) =>
    permit.withPermits(1)(
      Effect.acquireUseRelease(
        Effect.try({
          try: () => checker.FS.writeFile(path, bytes),
          catch: (cause) =>
            new CheckerUnavailable({
              reason: `The checker could not write ${path}: ${String(cause)}`,
            }),
        }),
        () =>
          Effect.try({
            try: () => checker.callMain(args),
            catch: (cause) =>
              new CheckerUnavailable({ reason: `The checker crashed: ${String(cause)}` }),
          }).pipe(
            Effect.flatMap((code) =>
              Effect.all({
                code: Effect.succeed(code),
                output: Queue.clear(output),
                errors: Queue.clear(errors),
              }),
            ),
          ),
        () => Effect.ignore(Effect.try(() => checker.FS.unlink(path))),
      ),
    );
  const init = yield* run(imagePath, new Uint8Array(image), ['init', imagePath]);
  const loaded = yield* init.code === 0
    ? Schema.decodeEffect(Loaded)(init.output.join('\n')).pipe(
        Effect.mapError(
          (error) =>
            new CheckerUnavailable({
              reason: `The checker loaded the image with an answer of no form: ${error.message}`,
            }),
        ),
      )
    : init.code === 1
      ? Schema.decodeEffect(Refused)(init.output.join('\n')).pipe(
          Effect.mapError(
            (error) =>
              new CheckerUnavailable({
                reason: `The checker refused the image with an answer of no form: ${error.message}`,
              }),
          ),
          Effect.flatMap(({ refused }) => Effect.fail(new ImageRejected({ reason: refused }))),
        )
      : Effect.fail(
          new CheckerUnavailable({
            reason: `The checker exited with ${init.code} as it loaded the image: ${[...init.output, ...init.errors].join('\n')}`,
          }),
        );
  return {
    image: loaded.image,
    check: (name: string, design: Uint8Array): Effect.Effect<Schema.Json, CheckerUnavailable> =>
      run(`/${name}.wiring.json`, design, ['check', `/${name}.wiring.json`]).pipe(
        Effect.flatMap(({ code, output, errors }) =>
          code === 0
            ? Schema.decodeEffect(Diagnostics)(output.join('\n')).pipe(
                Effect.mapError(
                  (error) =>
                    new CheckerUnavailable({
                      reason: `The checker checked the design with an answer of no form: ${error.message}`,
                    }),
                ),
              )
            : Effect.fail(
                new CheckerUnavailable({
                  reason: `The checker exited with ${code} as it checked the design: ${[...output, ...errors].join('\n')}`,
                }),
              ),
        ),
      ),
  };
});

/** The checker of designs: the kernel of Lean, built for WebAssembly, holding the environment of the image of the theory that the Worker ships with. */
export class Checker extends Context.Service<
  Checker,
  {
    /** The identity of the image the checker holds, which the palette of the editor gives too. */
    readonly image: Effect.Effect<string, ImageRejected | CheckerUnavailable>;
    /** The diagnostics of a design file, which the checker reads under the name of the design. */
    readonly check: (
      name: string,
      design: Uint8Array,
    ) => Effect.Effect<Schema.Json, ImageRejected | CheckerUnavailable>;
  }
>()('@falkara/checker/Checker') {
  /**
   * The checker, instantiated by the first request that needs it, never before, and then held: the kernel of Lean checks the image once per instance, which every later check runs against.
   *
   * A refused image stays refused, as the image ships with the script. An instance that crashed or answered otherwise than its protocol says is in a state nobody knows, so it is dropped and the next request instantiates the checker anew.
   */
  static readonly layer = Layer.effect(
    Checker,
    Effect.gen(function* () {
      const [instance, invalidate] = yield* Effect.cachedInvalidateWithTTL(
        instantiate,
        Duration.infinity,
      );
      return Checker.of({
        image: instance.pipe(
          Effect.map(({ image }) => image),
          Effect.tapErrorTag('CheckerUnavailable', () => invalidate),
        ),
        check: (name, design) =>
          instance.pipe(
            Effect.flatMap(({ check }) => check(name, design)),
            Effect.tapErrorTag('CheckerUnavailable', () => invalidate),
          ),
      });
    }),
  );
}

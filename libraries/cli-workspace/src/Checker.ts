import { CheckerUnavailable, type Glue, Kernel } from '@falkara/kernel';
import { Effect, FileSystem, Layer, Path } from 'effect';

/**
 * Where the build of the checker lies: the glue of Emscripten, `checker.mjs`, the module of WebAssembly, `checker.wasm`, and the image of the theory, `Simulation.export`, which a binary ships beside its bundle and a test takes from `applications/checker`.
 */
export interface Files {
  readonly glue: URL;
  readonly module: URL;
  readonly image: URL;
}

/**
 * The kernel of Lean of a build of the checker, instantiated once, as a command line runs it: the glue imported, the module compiled as Node.js compiles WebAssembly, and the image checked by the kernel.
 *
 * @param files Where the build of the checker lies.
 */
export const layer = (files: Files) =>
  Layer.effect(
    Kernel,
    Effect.gen(function* () {
      const fileSystem = yield* FileSystem.FileSystem;
      const path = yield* Path.Path;
      const read = (url: URL) =>
        path.fromFileUrl(url).pipe(
          Effect.flatMap(fileSystem.readFile),
          Effect.mapError(
            (error) =>
              new CheckerUnavailable({
                reason: `The checker could not read ${url.href}: ${error.message}`,
              }),
          ),
        );
      // The glue of Emscripten, read as the module of JavaScript it is.
      const { default: glue } = yield* Effect.tryPromise({
        try: (): Promise<{ readonly default: Glue }> => import(files.glue.href),
        catch: (cause) =>
          new CheckerUnavailable({
            reason: `The checker could not import ${files.glue.href}: ${String(cause)}`,
          }),
      });
      const module = yield* Kernel.compile(yield* read(files.module));
      return yield* Kernel.make({ glue, module, image: yield* read(files.image) });
    }),
  );

import { Kernel, type Program } from '@falkara/kernel';
import { Context, Duration, Effect, Layer, type Schema } from 'effect';

import image from '../assets/Simulation.export';
import glue from '../build/checker.mjs';
import module from '../build/checker.wasm';
import type { CheckerUnavailable, ImageRejected, ProgramRefused } from './Api';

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
    /** The program of a diagram of signals and its test, which the checker reads under the name of the diagram, or the diagnostics that say why it gives none. */
    readonly program: (
      name: string,
      design: Uint8Array,
    ) => Effect.Effect<Program, ProgramRefused | ImageRejected | CheckerUnavailable>;
  }
>()('@falkara/checker/Checker') {
  /**
   * The checker, instantiated by the first request that needs it, never before, and then held: the kernel of Lean checks the image once per instance, which every later check runs against. The Worker gives the kernel the module that Cloudflare compiled with the script and the image it ships with.
   *
   * A refused image stays refused, as the image ships with the script. An instance that crashed or answered otherwise than its protocol says is in a state nobody knows, so it is dropped and the next request instantiates the checker anew.
   */
  static readonly layer = Layer.effect(
    Checker,
    Effect.gen(function* () {
      const [instance, invalidate] = yield* Effect.cachedInvalidateWithTTL(
        Kernel.make({ glue, module, image }),
        Duration.infinity,
      );
      return Checker.of({
        image: instance.pipe(
          Effect.map(({ image: identity }) => identity),
          Effect.tapErrorTag('CheckerUnavailable', () => invalidate),
        ),
        check: (name, design) =>
          instance.pipe(
            Effect.flatMap(({ check }) => check(name, design)),
            Effect.tapErrorTag('CheckerUnavailable', () => invalidate),
          ),
        program: (name, design) =>
          instance.pipe(
            Effect.flatMap(({ program }) => program(name, design)),
            Effect.tapErrorTag('CheckerUnavailable', () => invalidate),
          ),
      });
    }),
  );
}

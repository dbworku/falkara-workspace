import { Context, Effect, Queue, Schema, Semaphore } from 'effect';

/**
 * The kernel of Lean refused the image of the theory, for a reason, so that the kernel checks no design until the image changes. A server answers it with 503.
 */
export class ImageRejected extends Schema.TaggedError<
  ImageRejected,
  { readonly brand: unique symbol }
>()(
  'ImageRejected',
  {
    /** What the kernel says of the refusal, for a person to read. */
    reason: Schema.String,
  },
  { httpApiStatus: 503 },
) {}

/**
 * The kernel could not be instantiated, crashed, or answered otherwise than its protocol says, for a reason, so that an instance that holds it is dropped. A server answers it with 503.
 */
export class CheckerUnavailable extends Schema.TaggedError<
  CheckerUnavailable,
  { readonly brand: unique symbol }
>()(
  'CheckerUnavailable',
  {
    /** What went wrong, for a person to read. */
    reason: Schema.String,
  },
  { httpApiStatus: 503 },
) {}

/**
 * The kernel of Lean gives no program of a diagram of signals, as it refuses the diagram or the diagram has a part whose program only the program `design` gives, with the diagnostics that say why. A server answers it with 422.
 */
export class ProgramRefused extends Schema.TaggedError<
  ProgramRefused,
  { readonly brand: unique symbol }
>()(
  'ProgramRefused',
  {
    /** The diagnostics of the diagram, with the refusals that say why it gives no program. */
    diagnostics: Schema.Json,
  },
  { httpApiStatus: 422 },
) {}

/**
 * The program of Effect of a diagram of signals and its test, the texts that the program `design` writes to `<Name>.wiring.ts` and `<Name>.wiring.test.ts`, before they are formatted.
 */
export interface Program {
  /** The program, which binds the term of every box to an exported constant. */
  readonly program: string;
  /** The test of the program, which checks the inputs and the outputs against the values that the kernel of Lean computes. */
  readonly test: string;
}

/**
 * The instance of the kernel that the glue of Emscripten gives, as far as the kernel uses it: `main`, which `INVOKE_RUN=0` leaves to `callMain` and which returns the code it exits with, and the file system it reads from.
 */
export interface Instance {
  readonly callMain: (args: ReadonlyArray<string>) => number;
  readonly FS: {
    readonly writeFile: (path: string, data: Uint8Array) => void;
    readonly unlink: (path: string) => void;
  };
}

/**
 * The glue of Emscripten that the build of the kernel writes beside it, `checker.mjs`, which instantiates the kernel with the lines it prints and the module of WebAssembly it is given.
 */
export type Glue = (options: {
  readonly print: (line: string) => void;
  readonly printErr: (line: string) => void;
  readonly instantiateWasm: (
    imports: WebAssembly.Imports,
    receive: (instance: WebAssembly.Instance, module: WebAssembly.Module) => void,
  ) => WebAssembly.Exports;
}) => Promise<Instance>;

/**
 * What a host gives the kernel to run: its glue, its module of WebAssembly, compiled as the host compiles one, and the image of the theory it checks every design against.
 */
export interface Build {
  readonly glue: Glue;
  readonly module: WebAssembly.Module;
  readonly image: ArrayBuffer | Uint8Array;
}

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

/** A schema of what `check` prints: the diagnostics of the design, which are given as they are. */
const Diagnostics = Schema.fromJsonString(Schema.Json);

/** A schema of what `program` prints where the diagram gives a program: the program and its test. */
const Printed = Schema.fromJsonString(
  Schema.Struct({
    /** The program of the diagram. */
    program: Schema.String,
    /** The test of the program. */
    test: Schema.String,
  }),
);

/** The path in the file system of Emscripten the image is written to for `init`, and removed from once the kernel holds it. */
const imagePath = '/Simulation.export';

/**
 * The kernel of Lean, built for WebAssembly, holding the environment of the image of the theory: the identity of the image, and the diagnostics of a design file, which it reads under the name of the design.
 */
export class Kernel extends Context.Service<
  Kernel,
  {
    /** The identity of the image the kernel holds, which the palette of the editor gives too. */
    readonly image: string;
    /** The diagnostics of a design file, which the kernel reads under the name of the design. */
    readonly check: (
      name: string,
      design: Uint8Array,
    ) => Effect.Effect<Schema.Json, CheckerUnavailable>;
    /** The program of a diagram of signals and its test, which the kernel reads under the name of the diagram, or the diagnostics that say why it gives none. */
    readonly program: (
      name: string,
      design: Uint8Array,
    ) => Effect.Effect<Program, ProgramRefused | CheckerUnavailable>;
  }
>()('@falkara/kernel/Kernel') {
  /**
   * Compiles the module of WebAssembly of the kernel from its bytes, as a host that compiles WebAssembly at run time does, such as Node.js, while a Worker takes the module that Cloudflare compiled with the script.
   *
   * @param bytes The bytes of `checker.wasm`.
   */
  static readonly compile = (bytes: Uint8Array) =>
    Effect.tryPromise({
      // Copied into a buffer of its own, as WebAssembly compiles no bytes that a shared buffer holds.
      try: () => WebAssembly.compile(new Uint8Array(bytes)),
      catch: (cause) =>
        new CheckerUnavailable({ reason: `The checker could not be compiled: ${String(cause)}` }),
    });

  /**
   * Instantiates the kernel by its glue, writes the image into its file system, and has the kernel check the image, by `init`; then the instance holds the environment the image gives across calls of its `main`, as Emscripten keeps the instance alive between them, and checks every design against it, by `check`. The host decides how long an instance lives and whether it is shared, as a Worker holds one per object and a command line one per run.
   *
   * Every call of `main` runs under one permit, as the file it reads and the lines it prints belong to it alone, and fails with `CheckerUnavailable` where the instance crashes.
   *
   * @param build The glue, the module, and the image that the host gives.
   */
  static readonly make = Effect.fnUntraced(function* (build: Build) {
    const output = yield* Queue.unbounded<string>();
    const errors = yield* Queue.unbounded<string>();
    const instance = yield* Effect.tryPromise({
      try: () =>
        build.glue({
          print: (line) => void Queue.offerUnsafe(output, line),
          printErr: (line) => void Queue.offerUnsafe(errors, line),
          // The glue takes the module that the host compiled, as a Worker compiles no WebAssembly at run time.
          instantiateWasm: (imports, receive) => {
            const instantiated = new WebAssembly.Instance(build.module, imports);
            receive(instantiated, build.module);
            return instantiated.exports;
          },
        }),
      catch: (cause) =>
        new CheckerUnavailable({
          reason: `The checker could not be instantiated: ${String(cause)}`,
        }),
    });
    const permit = yield* Semaphore.make(1);
    // Writes a file for `main` to read, calls `main` with the arguments, and removes the file, giving the code `main` exits with and the lines it printed.
    const run = (path: string, bytes: Uint8Array, args: ReadonlyArray<string>) =>
      permit.withPermits(1)(
        Effect.acquireUseRelease(
          Effect.try({
            try: () => instance.FS.writeFile(path, bytes),
            catch: (cause) =>
              new CheckerUnavailable({
                reason: `The checker could not write ${path}: ${String(cause)}`,
              }),
          }),
          () =>
            Effect.try({
              try: () => instance.callMain(args),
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
          () => Effect.ignore(Effect.try(() => instance.FS.unlink(path))),
        ),
      );
    const init = yield* run(imagePath, new Uint8Array(build.image), ['init', imagePath]);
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
    // Runs a command of the kernel on a diagram, giving what it printed where it exits with 0.
    const answer = (command: 'check' | 'program', name: string, design: Uint8Array) =>
      run(`/${name}.wiring.json`, design, [command, `/${name}.wiring.json`]).pipe(
        Effect.flatMap(({ code, output, errors }) =>
          code === 0
            ? Effect.succeed(output.join('\n'))
            : Effect.fail(
                new CheckerUnavailable({
                  reason: `The checker exited with ${code} as it ran \`${command}\` on the design: ${[...output, ...errors].join('\n')}`,
                }),
              ),
        ),
      );
    // Decodes what the kernel printed, which fails as an answer of no form.
    const decoded =
      <A>(schema: Schema.Codec<A, string>, command: string) =>
      (text: string) =>
        Schema.decodeEffect(schema)(text).pipe(
          Effect.mapError(
            (error) =>
              new CheckerUnavailable({
                reason: `The checker answered \`${command}\` with an answer of no form: ${error.message}`,
              }),
          ),
        );
    return Kernel.of({
      image: loaded.image,
      check: (name, design) =>
        answer('check', name, design).pipe(Effect.flatMap(decoded(Diagnostics, 'check'))),
      program: (name, design) =>
        answer('program', name, design).pipe(
          Effect.flatMap((text) =>
            Schema.decodeEffect(Printed)(text).pipe(
              // An answer that is no program is the diagnostics that say why the diagram gives none.
              Effect.catchTag('SchemaError', () =>
                decoded(
                  Diagnostics,
                  'program',
                )(text).pipe(
                  Effect.flatMap((diagnostics) => Effect.fail(new ProgramRefused({ diagnostics }))),
                ),
              ),
            ),
          ),
        ),
    });
  });
}

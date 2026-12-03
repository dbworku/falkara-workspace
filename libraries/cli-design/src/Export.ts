import { Kernel } from '@falkara/kernel';
import { Console, Effect, FileSystem, Option, Path, Runtime, Schema } from 'effect';
import { Argument, Flag } from 'effect/cli';

/** The extension of the file of a diagram of signals, after the name of the diagram. */
const extension = '.wiring.json';

/**
 * The file is no diagram of signals, as its name does not end in `.wiring.json`. A design whose boxes hold texts of Lean, `<Name>.design.json`, takes the program `design` of the theory, which elaborates the texts with Lean.
 */
export class NotADiagram extends Schema.TaggedError<
  NotADiagram,
  { readonly brand: unique symbol }
>()('NotADiagram', {
  /** The file that was given. */
  file: Schema.String,
}) {
  /** Reported by the handler, which says what went wrong. */
  override readonly [Runtime.errorReported] = false;

  override get message() {
    return `${this.file} is no diagram of signals: its name does not end in ${extension}. A design whose boxes hold texts of Lean is exported by \`lake exe design\` in the theory.`;
  }
}

/**
 * The kernel of Lean gives the diagram no program, for the reasons of its refusals, each of a box where it names one.
 */
export class ExportRefused extends Schema.TaggedError<
  ExportRefused,
  { readonly brand: unique symbol }
>()('ExportRefused', {
  /** The name of the diagram. */
  design: Schema.String,
  /** Why the kernel gives no program, each with the box it concerns where it names one. */
  refusals: Schema.Array(Schema.String),
}) {
  /** Reported by the handler, which says what went wrong. */
  override readonly [Runtime.errorReported] = false;

  override get message() {
    return [
      `${this.design} gives no program:`,
      ...this.refusals.map((refusal) => `  ${refusal}`),
    ].join('\n');
  }
}

/** A schema of the refusals of the diagnostics that the kernel gives with a refusal of a program, as far as the command reports them. */
const Refusals = Schema.Struct({
  refusals: Schema.Array(
    Schema.Struct({ box: Schema.optionalKey(Schema.String), message: Schema.String }),
  ),
});

const design = Argument.File('design', { mustExist: true }).pipe(
  Argument.withDescription(`The diagram of signals to export, a file <Name>${extension}.`),
);

const directory = Flag.Directory('directory').pipe(
  Flag.withAlias('d'),
  Flag.withDescription(
    'Where to write the program and its test; beside the diagram where left out.',
  ),
  Flag.optional,
);

/**
 * Every argument and flag that the command accepts.
 *
 * Exported for the binaries that put a name to them, as the name a command answers to differs by binary.
 */
export const flags = { design, directory };

/** What the invocation said. */
export interface Inputs {
  readonly design: string;
  readonly directory: Option.Option<string>;
}

/**
 * Has the kernel of Lean check a diagram of signals and give its program of Effect and the test of the program, and writes them beside the diagram, or into the directory given, as `<Name>.wiring.ts` and `<Name>.wiring.test.ts`, the files that the program `design` of the theory writes, over whatever the paths hold. Says which files it wrote, or why the diagram gives no program.
 *
 * @param inputs What the invocation said.
 */
export const handler = Effect.fnUntraced(
  function* (inputs: Inputs) {
    const fileSystem = yield* FileSystem.FileSystem;
    const path = yield* Path.Path;
    const kernel = yield* Kernel;
    const file = path.basename(inputs.design);
    if (!file.endsWith(extension) || file.length === extension.length)
      return yield* new NotADiagram({ file: inputs.design });
    const name = file.slice(0, -extension.length);
    const { program, test } = yield* kernel
      .program(name, yield* fileSystem.readFile(inputs.design))
      .pipe(
        Effect.catchTag('ProgramRefused', ({ diagnostics }) =>
          Schema.decodeUnknownEffect(Refusals)(diagnostics).pipe(
            Effect.orDie,
            Effect.flatMap(({ refusals }) =>
              Effect.fail(
                new ExportRefused({
                  design: name,
                  refusals: refusals.map(({ box, message }) =>
                    box === undefined ? message : `${box}: ${message}`,
                  ),
                }),
              ),
            ),
          ),
        ),
      );
    const directory = Option.getOrElse(inputs.directory, () => path.dirname(inputs.design));
    const written = [
      [path.join(directory, `${name}.wiring.ts`), program],
      [path.join(directory, `${name}.wiring.test.ts`), test],
    ] as const;
    yield* Effect.forEach(written, ([target, text]) => fileSystem.writeFileString(target, text), {
      discard: true,
    });
    return yield* Console.log(written.map(([target]) => `Wrote ${target}`).join('\n'));
  },
  Effect.tapError((error) =>
    // The errors the command reports itself, which the runtime then leaves unlogged.
    error instanceof NotADiagram || error instanceof ExportRefused
      ? Console.error(error.message)
      : Effect.void,
  ),
);

/** What the command says it is for, wherever it is mounted. */
export const description =
  'Export a diagram of signals as its program of Effect and the test of the program, checked by the kernel of Lean.';

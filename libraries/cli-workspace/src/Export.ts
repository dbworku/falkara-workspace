import { Kernel } from '@falkara/kernel';
import { Console, Effect, FileSystem, Option, Path, Runtime, Schema } from 'effect';
import { Argument, Flag } from 'effect/cli';

import * as Package from '#src/Package';
import * as Template from '#src/Template';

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

/**
 * The design ships as an application, a command that npm installs, which the export does not make yet, as the program of a diagram is a stream for every box, which never ends, and no command yet says what to do with them.
 */
export class ApplicationUnsupported extends Schema.TaggedError<
  ApplicationUnsupported,
  { readonly brand: unique symbol }
>()('ApplicationUnsupported', {
  /** The name of the diagram. */
  design: Schema.String,
}) {
  /** Reported by the handler, which says what went wrong. */
  override readonly [Runtime.errorReported] = false;

  override get message() {
    return `${this.design} ships as an application, which the export does not make yet; a design ships as a library or a private package.`;
  }
}

/** A schema of the package a design file says its program ships as, if it says one, as far as the command reads the file; the kernel has checked the file whole before. */
const Declared = Schema.fromJsonString(
  Schema.Struct({
    package: Schema.optionalKey(
      Schema.Struct({ name: Schema.String, kind: Schema.Literals(Package.kinds) }),
    ),
  }),
);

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
    'Where to write the program and its test, or the package of a diagram that names one; beside the diagram where left out, the package in a directory named after it.',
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

// The name of the directory of a package, its name without the scope, as npm names the directory it installs it in.
const unscoped = (name: string): string => name.replace(/^@[^/]+\//, '');

// The module of a package made from a design, its root: everything the program of the design exports.
const entrypointOf = (name: string): string =>
  `// Written by \`falkara workspace export\` from the design \`${name}\`, so every change by hand is lost when the design is exported again.\nexport * from './${name}.wiring';\n`;

/**
 * Has the kernel of Lean check a diagram of signals and give its program of Effect and the test of the program, and writes them, over whatever the paths hold, as `<Name>.wiring.ts` and `<Name>.wiring.test.ts`, the files that the program `design` of the theory writes. Where the diagram names no package, they lie beside it, or in the directory given. Where it names one, `package` of the design file, they are the source of that package, in a directory named after it beside the diagram, or in the directory given: its `src/` holds the program, its test and the root of the package, `Entrypoint.ts`, which exports the program, written anew on every export; and the files a fresh workspace of its kind starts with, its `package.json` depending on Falkara Simulation, written only where the directory holds none, so that what the person changed in them stays. Says which files it wrote, or why the diagram gives no program.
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
    const bytes = yield* fileSystem.readFile(inputs.design);
    const declared = yield* Schema.decodeEffect(Declared)(new TextDecoder().decode(bytes)).pipe(
      Effect.orDie,
    );
    if (declared.package?.kind === 'application')
      return yield* new ApplicationUnsupported({ design: name });
    const { program, test } = yield* kernel.program(name, bytes).pipe(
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
    const shipped = declared.package;
    const directory = Option.getOrElse(inputs.directory, () =>
      shipped === undefined
        ? path.dirname(inputs.design)
        : path.join(path.dirname(inputs.design), unscoped(shipped.name)),
    );
    const source = shipped === undefined ? directory : path.join(directory, 'src');
    // The program, its test and, for a package, its root, written anew on every export.
    const generated: ReadonlyArray<readonly [string, string]> = [
      [path.join(source, `${name}.wiring.ts`), program],
      [path.join(source, `${name}.wiring.test.ts`), test],
      ...(shipped === undefined
        ? []
        : [[path.join(source, 'Entrypoint.ts'), entrypointOf(name)] as const]),
    ];
    // The files a fresh package of its kind starts with, which only a directory that holds none of them takes.
    const started =
      shipped === undefined
        ? []
        : yield* Effect.filter(
            (yield* Template.forDesign(shipped)).map(
              ({ path: relative, contents }) => [path.join(directory, relative), contents] as const,
            ),
            ([target]) => Effect.map(fileSystem.exists(target), (exists) => !exists),
          );
    const written = [...started, ...generated];
    yield* Effect.forEach(
      written,
      ([target, text]) =>
        fileSystem
          .makeDirectory(path.dirname(target), { recursive: true })
          .pipe(Effect.andThen(fileSystem.writeFileString(target, text))),
      { discard: true },
    );
    return yield* Console.log(written.map(([target]) => `Wrote ${target}`).join('\n'));
  },
  Effect.tapError((error) =>
    // The errors the command reports itself, which the runtime then leaves unlogged.
    error instanceof NotADiagram ||
    error instanceof ExportRefused ||
    error instanceof ApplicationUnsupported
      ? Console.error(error.message)
      : Effect.void,
  ),
);

/** What the command says it is for, wherever it is mounted. */
export const description =
  'Export a diagram of signals as its program of Effect and the test of the program, checked by the kernel of Lean, or as the package it names.';

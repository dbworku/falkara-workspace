import { NodeServices } from '@effect/platform-node';
import { describe, expect, it } from '@effect/vitest';
import { Kernel, ProgramRefused } from '@falkara/kernel';
import { Effect, Exit, FileSystem, Layer, Option, Path } from 'effect';
import { TestConsole } from 'effect/testing';

import * as Export from '#src/Export';

/** A kernel that gives every diagram a program and a test that name the diagram and its bytes, or refuses every diagram where it is given diagnostics. */
const kernel = (refusal?: unknown) =>
  Layer.succeed(Kernel)(
    Kernel.of({
      image: 'image',
      check: () => Effect.succeed({}),
      program: (name, design) =>
        refusal === undefined
          ? Effect.succeed({
              program: `program ${name} ${new TextDecoder().decode(design)}`,
              test: `test ${name}`,
            })
          : Effect.fail(new ProgramRefused({ diagnostics: refusal })),
    }),
  );

/** Writes a diagram into a directory of its own, giving its path and the directory; the diagram holds the text given, an empty design file where none is given. */
const diagram = (file: string, text = '{}') =>
  Effect.gen(function* () {
    const fileSystem = yield* FileSystem.FileSystem;
    const path = yield* Path.Path;
    const directory = yield* fileSystem.makeTempDirectoryScoped();
    const design = path.join(directory, file);
    yield* fileSystem.writeFileString(design, text);
    return { design, directory };
  });

/** A design file that names the package its program ships as. */
const shipping = (kind: string) =>
  JSON.stringify({ boxes: [], wires: [], package: { name: '@acme/accumulator', kind } });

describe('package', () => {
  it.effect(
    'writes the package a diagram names into a directory named after it: its program, its test and its root under `src/`, and the files of a fresh library depending on Falkara Simulation',
    () =>
      Effect.gen(function* () {
        const fileSystem = yield* FileSystem.FileSystem;
        const path = yield* Path.Path;
        const { design, directory } = yield* diagram(
          'Accumulator.wiring.json',
          shipping('library'),
        );
        yield* Export.handler({ design, directory: Option.none() });
        const root = path.join(directory, 'accumulator');

        expect(
          yield* fileSystem.readFileString(path.join(root, 'src', 'Accumulator.wiring.ts')),
        ).toContain('program Accumulator');
        expect(
          yield* fileSystem.readFileString(path.join(root, 'src', 'Accumulator.wiring.test.ts')),
        ).toBe('test Accumulator');
        expect(yield* fileSystem.readFileString(path.join(root, 'src', 'Entrypoint.ts'))).toContain(
          "export * from './Accumulator.wiring';",
        );
        // The starter code of the template has no place beside the program.
        expect((yield* fileSystem.readDirectory(path.join(root, 'src'))).sort()).toStrictEqual([
          'Accumulator.wiring.test.ts',
          'Accumulator.wiring.ts',
          'Entrypoint.ts',
        ]);
        expect(yield* fileSystem.exists(path.join(root, 'vite.config.ts'))).toBe(true);
        const manifest = JSON.parse(
          yield* fileSystem.readFileString(path.join(root, 'package.json')),
        );
        expect(manifest.name).toBe('@acme/accumulator');
        expect(manifest.exports['.'].default).toBe('./dist/Entrypoint.mjs');
        expect(Object.keys(manifest.dependencies)).toStrictEqual(['@falkara/simulation']);
      }).pipe(Effect.scoped, Effect.provide([kernel(), NodeServices.layer])),
  );

  it.effect(
    'writes the program anew on every export and keeps the files of the package the person changed',
    () =>
      Effect.gen(function* () {
        const fileSystem = yield* FileSystem.FileSystem;
        const path = yield* Path.Path;
        const { design } = yield* diagram('Accumulator.wiring.json', shipping('private'));
        const root = yield* fileSystem.makeTempDirectoryScoped();
        yield* Export.handler({ design, directory: Option.some(root) });
        expect(
          JSON.parse(yield* fileSystem.readFileString(path.join(root, 'package.json'))).private,
        ).toBe(true);

        yield* fileSystem.writeFileString(path.join(root, 'package.json'), '{"name":"kept"}');
        yield* fileSystem.writeFileString(path.join(root, 'src', 'Accumulator.wiring.ts'), 'old');
        yield* Export.handler({ design, directory: Option.some(root) });

        expect(yield* fileSystem.readFileString(path.join(root, 'package.json'))).toBe(
          '{"name":"kept"}',
        );
        expect(
          yield* fileSystem.readFileString(path.join(root, 'src', 'Accumulator.wiring.ts')),
        ).toContain('program Accumulator');
      }).pipe(Effect.scoped, Effect.provide([kernel(), NodeServices.layer])),
  );

  it.effect('refuses a diagram that ships as an application, and writes nothing', () =>
    Effect.gen(function* () {
      const fileSystem = yield* FileSystem.FileSystem;
      const { design, directory } = yield* diagram(
        'Accumulator.wiring.json',
        shipping('application'),
      );
      const exit = yield* Effect.exit(Export.handler({ design, directory: Option.none() }));

      expect(Exit.isFailure(exit)).toBe(true);
      expect(yield* fileSystem.readDirectory(directory)).toStrictEqual(['Accumulator.wiring.json']);
      expect((yield* TestConsole.errorLines).join('\n')).toContain('ships as an application');
    }).pipe(Effect.scoped, Effect.provide([kernel(), NodeServices.layer])),
  );
});

describe('handler', () => {
  it.effect('writes the program and its test beside the diagram, named after it', () =>
    Effect.gen(function* () {
      const fileSystem = yield* FileSystem.FileSystem;
      const path = yield* Path.Path;
      const { design, directory } = yield* diagram('Accumulator.wiring.json');
      yield* Export.handler({ design, directory: Option.none() });

      expect(yield* fileSystem.readFileString(path.join(directory, 'Accumulator.wiring.ts'))).toBe(
        'program Accumulator {}',
      );
      expect(
        yield* fileSystem.readFileString(path.join(directory, 'Accumulator.wiring.test.ts')),
      ).toBe('test Accumulator');
      expect((yield* TestConsole.logLines).join('\n')).toContain('Accumulator.wiring.ts');
    }).pipe(Effect.scoped, Effect.provide([kernel(), NodeServices.layer])),
  );

  it.effect('writes into the directory given', () =>
    Effect.gen(function* () {
      const fileSystem = yield* FileSystem.FileSystem;
      const path = yield* Path.Path;
      const { design } = yield* diagram('Accumulator.wiring.json');
      const directory = yield* fileSystem.makeTempDirectoryScoped();
      yield* Export.handler({ design, directory: Option.some(directory) });

      expect(yield* fileSystem.exists(path.join(directory, 'Accumulator.wiring.ts'))).toBe(true);
    }).pipe(Effect.scoped, Effect.provide([kernel(), NodeServices.layer])),
  );

  it.effect('refuses a file that is no diagram of signals, and writes nothing', () =>
    Effect.gen(function* () {
      const fileSystem = yield* FileSystem.FileSystem;
      const { design, directory } = yield* diagram('Twice.design.json');
      const exit = yield* Effect.exit(Export.handler({ design, directory: Option.none() }));

      expect(Exit.isFailure(exit)).toBe(true);
      expect(yield* fileSystem.readDirectory(directory)).toStrictEqual(['Twice.design.json']);
      expect((yield* TestConsole.errorLines).join('\n')).toContain('lake exe design');
    }).pipe(Effect.scoped, Effect.provide([kernel(), NodeServices.layer])),
  );

  it.effect('reports every refusal of the kernel by its box, and writes nothing', () =>
    Effect.gen(function* () {
      const fileSystem = yield* FileSystem.FileSystem;
      const { design, directory } = yield* diagram('Third.wiring.json');
      const exit = yield* Effect.exit(Export.handler({ design, directory: Option.none() }));

      expect(Exit.isFailure(exit)).toBe(true);
      expect(yield* fileSystem.readDirectory(directory)).toStrictEqual(['Third.wiring.json']);
      expect((yield* TestConsole.errorLines).join('\n')).toBe(
        'Third gives no program:\n  box-2: The rational number `1/3` is no integer.',
      );
    }).pipe(
      Effect.scoped,
      Effect.provide([
        kernel({
          design: 'Third',
          accepted: false,
          refusals: [
            {
              kind: 'untranslatable',
              box: 'box-2',
              message: 'The rational number `1/3` is no integer.',
            },
          ],
        }),
        NodeServices.layer,
      ]),
    ),
  );
});

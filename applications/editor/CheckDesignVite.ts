import { NodeHttpServer, NodeServices } from '@effect/platform-node';
import {
  Data,
  Effect,
  Exit,
  FileSystem,
  Layer,
  Option,
  Path,
  Rational,
  Schema,
  Scope,
  Stream,
} from 'effect';
import { HttpServerRequest, HttpServerResponse } from 'effect/http';
import { ChildProcess } from 'effect/process';
import type { Plugin } from 'vite-plus';

import * as Capabilities from './src/Capabilities';
import * as Design from './src/Design';
import * as Diagnostics from './src/Diagnostics';
import * as Palette from './src/Palette';

/** The name the development server gives a design it checks where the request names none it takes, as the program `design` names the files it reads and writes after the design. */
const designName = 'Editor';

/** How many of the first elements of every stream of the program of a design a run gives, twice the five the program `design` checks the program against, so that a run shows the program beyond what its test checks. */
const outputCount = 10;

/** The program of a design could not be loaded or failed as it ran, for a reason. */
class ProgramError extends Data.TaggedError('ProgramError')<{ readonly message: string }> {}

/** Writes a value of the program of a design as Lean writes a value of its type: a rational number as an integer or a fraction, a string between quotes, a pair as a product, and a record by its fields, so that the outputs read as the kernel of Lean prints its values. */
const textOf = (value: unknown): string =>
  Rational.isRational(value)
    ? value.denominator === 1n
      ? `${value.numerator}`
      : `${value.numerator}/${value.denominator}`
    : typeof value === 'string'
      ? JSON.stringify(value)
      : globalThis.Array.isArray(value)
        ? `(${value.map(textOf).join(', ')})`
        : typeof value === 'object' && value !== null
          ? `{ ${Object.entries(value)
              .map(([name, field]) => `${name} := ${textOf(field)}`)
              .join(', ')} }`
          : String(value);

/** Tells whether a value the program of a design exports is a stream, whose first elements a run takes. The program `design` writes every program at the identity monad, so its streams fail with nothing and need no service. */
const isStream = (value: unknown): value is Stream.Stream<unknown> => Stream.isStream(value);

/** What a request asks of a design: its diagnostics, its diagnostics and a run of its program, or its program and the test of the program. */
type Mode = 'check' | 'run' | 'program';

/**
 * Answers a request of the editor at a root, the directory of the editor, to check a design, to run it, or to give its program: writes the design file the request posts into a directory of its own, `<Name>.wiring.json` for a diagram of signals and `<Name>.design.json` for a design of machines, under the name `?name=` gives or `Editor`, has `lake exe design Simulation <design file> <directory>` check it from the `theory` directory of the repository, two levels above the root, and answers with the diagnostics the program writes there, `<Name>.wiring.diagnostics.json` or `<Name>.design.diagnostics.json`, as JSON. The directory is removed once the answer is made.
 *
 * A request of the program answers as the checker of production does: where Lean accepts the design, with the program and its test that the program `design` wrote, `<Name>.wiring.ts` and `<Name>.wiring.test.ts`, or `<Name>.design.ts` and `<Name>.design.test.ts`, the test none where the design has no stream, and the path `<Name>.wiring` or `<Name>.design` that the test imports the program by; where Lean refuses it, with the status 422 and the diagnostics.
 *
 * A check and a run answer as `Diagnostics.Answer`, a run with the first elements of every stream that the program of a design Lean accepts gives as well: it loads the program of the design that the program `design` wrote, `<Name>.wiring.ts` or `<Name>.design.ts`, into the server, which Node.js runs as it is, its types stripped, and takes the elements of every box whose binding is a stream. The directory of a run lies in the editor, which depends on `@falkara/simulation` and Effect, so that the program imports both by their names as the editor does, and as the tests that the program `design` writes beside the sample designs in `designs/` do. Node.js keeps every program it loaded until the server stops.
 *
 * The program `design` writes the diagnostics and exits with 0 whatever Lean refuses, as a refusal is a value of the diagnostics. Every other end is answered with the status 500 and the reason as text: a program `design` that exits otherwise, with what it wrote, a file that cannot be written or read, or a program of the design that cannot be loaded or fails. A request other than a post is answered with the status 405, and a post of anything but JSON with the status 415, as a page of another site posts JSON to the server only with the consent of the server, which Vite gives only to its own origins, while a check elaborates the texts of the design in Lean, which can run code.
 */
const answer = (root: string, mode: Mode) =>
  Effect.gen(function* () {
    const run = mode === 'run';
    const request = yield* HttpServerRequest.HttpServerRequest;
    if (request.method !== 'POST')
      return HttpServerResponse.text('Expected a post of a design file.', {
        status: 405,
        headers: { allow: 'POST' },
      });
    if (!(request.headers['content-type'] ?? '').startsWith('application/json'))
      return HttpServerResponse.text('Expected a design file as application/json.', {
        status: 415,
      });
    const fileSystem = yield* FileSystem.FileSystem;
    const path = yield* Path.Path;
    // The directory the design file and what the program `design` writes lie in, removed with the scope of the request: one of the system for a check, one in the editor for a run.
    const directory = yield* fileSystem.makeTempDirectoryScoped(
      run ? { directory: root, prefix: '.design-' } : { prefix: 'falkara-design-' },
    );
    const text = yield* request.text;
    // The name of the design, which the request gives as `?name=` where it is a name the checker of production takes too, a letter and then letters, digits and underscores, 64 at most.
    const name = Option.getOrElse(
      Option.filter(
        Option.flatMap(Option.fromNullishOr(URL.parse(request.url, 'http://localhost')), (url) =>
          Option.fromNullishOr(url.searchParams.get('name')),
        ),
        (given) => /^[A-Za-z][A-Za-z0-9_]{0,63}$/.test(given),
      ),
      () => designName,
    );
    // The kind of the design file, as the program `design` reads it by its extension: a diagram of signals, which holds a box of the plumbing, or a design of machines, as the development server elaborates the texts of Lean; a text that holds no design is left to the program to refuse.
    const kind = Exit.match(Design.fromJson(text), {
      onFailure: () => 'design',
      onSuccess: (decoded) => (Palette.isSignals(true, decoded.boxes) ? 'wiring' : 'design'),
    });
    // The design file, named as the program `design` reads a design.
    const design = path.join(directory, `${name}.${kind}.json`);
    yield* fileSystem.writeFileString(design, text);
    // The program `design` as it runs, from the theory, where Lake finds it.
    const checker = yield* ChildProcess.make(
      'lake',
      ['exe', 'design', 'Simulation', design, directory],
      { cwd: path.resolve(root, '..', '..', 'theory') },
    );
    // What the program `design` wrote to its output and its errors, read as it runs, and the code it exited with.
    const [output, exitCode] = yield* Effect.all(
      [checker.all.pipe(Stream.decodeText(), Stream.mkString), checker.exitCode],
      { concurrency: 'unbounded' },
    );
    if (exitCode !== 0)
      return HttpServerResponse.text(
        `Expected the program design to exit with 0, and it exited with ${exitCode}:\n${output}`,
        { status: 500 },
      );
    const diagnostics = yield* fileSystem.readFileString(
      path.join(directory, `${name}.${kind}.diagnostics.json`),
    );
    const decoded = yield* Schema.decodeEffect(Diagnostics.DiagnosticsJson)(diagnostics);
    // The program of the design and its test as the program `design` wrote them, as the checker of production gives them, or the diagnostics with 422 where Lean refuses the design, which has none.
    if (mode === 'program') {
      const module = `${name}.${kind}`;
      if (!decoded.accepted)
        return HttpServerResponse.text(
          JSON.stringify({ _tag: 'ProgramRefused', diagnostics: JSON.parse(diagnostics) }),
          { status: 422, contentType: 'application/json' },
        );
      const test = path.join(directory, `${module}.test.ts`);
      return HttpServerResponse.text(
        JSON.stringify({
          module,
          program: yield* fileSystem.readFileString(path.join(directory, `${module}.ts`)),
          test: (yield* fileSystem.exists(test)) ? yield* fileSystem.readFileString(test) : null,
        }),
        { contentType: 'application/json' },
      );
    }
    // The program of the design that the program `design` wrote, loaded where the design is run and Lean accepts it, as a design Lean refuses has none.
    const program =
      run && decoded.accepted
        ? yield* path.toFileUrl(path.join(directory, `${name}.${kind}.ts`)).pipe(
            Effect.flatMap((url) =>
              Effect.tryPromise({
                try: (): Promise<Record<string, unknown>> => import(/* @vite-ignore */ url.href),
                catch: (cause) =>
                  new ProgramError({
                    message: `The program of the design could not be loaded: ${String(cause)}`,
                  }),
              }),
            ),
          )
        : {};
    // The first elements of every box whose binding is a stream, by the id of the box, where the design is run.
    const outputs = run
      ? Object.fromEntries(
          yield* Effect.forEach(Object.entries(decoded.terms), ([box, term]) => {
            const value = program[term.binding];
            return isStream(value)
              ? Stream.runCollect(Stream.take(value, outputCount)).pipe(
                  Effect.map((elements) => [[box, elements.map(textOf)] as const]),
                )
              : Effect.succeed([]);
          }).pipe(Effect.map((entries) => entries.flat())),
        )
      : null;
    return HttpServerResponse.text(
      yield* Schema.encodeEffect(Diagnostics.AnswerJson)({ diagnostics: decoded, outputs }),
      { contentType: 'application/json' },
    );
  }).pipe(
    Effect.scoped,
    Effect.catch((error) =>
      Effect.succeed(HttpServerResponse.text(error.message, { status: 500 })),
    ),
  );

/**
 * Creates the plugin of the development server that serves `/design/capabilities`, where the editor asks what the server offers, `/design/check`, where the editor posts its design for the program `design` to check, `/design/run`, where it posts its design to be checked and run, and `/design/program`, where it posts its design for its program, as `answer` answers them. It runs in development alone, as the build serves nothing and the editor is deployed as a document of its own. The services of Node.js it reads files and runs the program `design` with live as long as the server, which closes them as it closes.
 */
export const plugin = (): Plugin => ({
  name: 'falkara-editor-check-design',
  // The development server alone, not the server Vitest runs the tests on, which serves no editor.
  apply: (_, { command, mode }) => command === 'serve' && mode !== 'test',
  configureServer: (server) =>
    Effect.runPromise(
      Effect.gen(function* () {
        // The scope the services of Node.js and every request run in, closed with the server.
        const scope = yield* Scope.make();
        // The services of Node.js every request runs with.
        const services = yield* Layer.buildWithScope(NodeServices.layer, scope);
        // The handlers of Node.js that run `answer` upon every request to their paths, the one to check, the one to run, and the one to give the program.
        for (const [route, mode] of [
          ['/design/check', 'check'],
          ['/design/run', 'run'],
          ['/design/program', 'program'],
        ] as const)
          server.middlewares.use(
            route,
            yield* NodeHttpServer.makeHandler(answer(server.config.root, mode), { scope }).pipe(
              Effect.provideContext(services),
            ),
          );
        // What the development server offers, which the editor asks as it starts: it checks and runs a design and gives its program, elaborates the texts of Lean, and holds the image the palette was written from, as the program `design` checks against the theory itself.
        server.middlewares.use(
          '/design/capabilities',
          yield* NodeHttpServer.makeHandler(
            Schema.encodeEffect(Schema.fromJsonString(Capabilities.Offer))({
              check: true,
              run: true,
              program: true,
              expert: true,
              image: Palette.image,
            }).pipe(
              Effect.map((json) =>
                HttpServerResponse.text(json, { contentType: 'application/json' }),
              ),
              Effect.catch((error) =>
                Effect.succeed(HttpServerResponse.text(error.message, { status: 500 })),
              ),
            ),
            { scope },
          ).pipe(Effect.provideContext(services)),
        );
        // The context the plugin is set up in, which the scope is closed in once the server closes.
        const context = yield* Effect.context<never>();
        server.httpServer?.once('close', () =>
          Effect.runForkWith(context)(Scope.close(scope, Exit.void)),
        );
      }),
    ),
});

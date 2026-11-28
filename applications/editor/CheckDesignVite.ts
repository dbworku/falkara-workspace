import { NodeHttpServer, NodeServices } from '@effect/platform-node';
import { Effect, Exit, FileSystem, Layer, Path, Scope, Stream } from 'effect';
import { HttpServerRequest, HttpServerResponse } from 'effect/http';
import { ChildProcess } from 'effect/process';
import type { Plugin } from 'vite-plus';

/** The name the development server gives every design it checks, as the translator names the files it reads and writes after the design. */
const designName = 'Editor';

/**
 * Answers a request of the editor at a root, the directory of the editor, to check a design: writes the design file the request posts into a directory of its own, has `lake exe translator design Simulation <design file> <directory>` check it from the `theory` directory of the repository, two levels above the root, and answers with the diagnostics the translator writes there, `<Name>.design.diagnostics.json`, as JSON. The directory is removed once the answer is made.
 *
 * The translator writes the diagnostics and exits with 0 whatever Lean refuses, as a refusal is a value of the diagnostics. Every other end is answered with the status 500 and the reason as text: a translator that exits otherwise, with what it wrote, or a file that cannot be written or read. A request other than a post is answered with the status 405.
 */
const check = (root: string) =>
  Effect.gen(function* () {
    const request = yield* HttpServerRequest.HttpServerRequest;
    if (request.method !== 'POST')
      return HttpServerResponse.text('Expected a post of a design file.', {
        status: 405,
        headers: { allow: 'POST' },
      });
    const fileSystem = yield* FileSystem.FileSystem;
    const path = yield* Path.Path;
    // The directory the design file and what the translator writes lie in, removed with the scope of the request.
    const directory = yield* fileSystem.makeTempDirectoryScoped({ prefix: 'falkara-design-' });
    // The design file, named as the translator reads a design.
    const design = path.join(directory, `${designName}.design.json`);
    yield* fileSystem.writeFileString(design, yield* request.text);
    // The translator as it runs, from the theory, where Lake finds it.
    const translator = yield* ChildProcess.make(
      'lake',
      ['exe', 'translator', 'design', 'Simulation', design, directory],
      { cwd: path.resolve(root, '..', '..', 'theory') },
    );
    // What the translator wrote to its output and its errors, read as it runs, and the code it exited with.
    const [output, exitCode] = yield* Effect.all(
      [translator.all.pipe(Stream.decodeText(), Stream.mkString), translator.exitCode],
      { concurrency: 'unbounded' },
    );
    return exitCode === 0
      ? HttpServerResponse.text(
          yield* fileSystem.readFileString(
            path.join(directory, `${designName}.design.diagnostics.json`),
          ),
          { contentType: 'application/json' },
        )
      : HttpServerResponse.text(
          `Expected the translator to exit with 0, and it exited with ${exitCode}:\n${output}`,
          { status: 500 },
        );
  }).pipe(
    Effect.scoped,
    Effect.catch((error) =>
      Effect.succeed(HttpServerResponse.text(error.message, { status: 500 })),
    ),
  );

/**
 * Creates the plugin of the development server that serves `/design/check`, where the editor posts its design for the translator to check, as `check` answers it. It runs in development alone, as the build serves nothing and the editor is deployed as a document of its own. The services of Node.js it reads files and runs the translator with live as long as the server, which closes them as it closes.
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
        // The handler of Node.js that runs `check` upon every request to the path.
        const handler = yield* NodeHttpServer.makeHandler(check(server.config.root), {
          scope,
        }).pipe(Effect.provideContext(yield* Layer.buildWithScope(NodeServices.layer, scope)));
        server.middlewares.use('/design/check', handler);
        // The context the plugin is set up in, which the scope is closed in once the server closes.
        const context = yield* Effect.context<never>();
        server.httpServer?.once('close', () =>
          Effect.runForkWith(context)(Scope.close(scope, Exit.void)),
        );
      }),
    ),
});

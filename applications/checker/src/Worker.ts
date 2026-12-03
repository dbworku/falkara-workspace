import { ByteSize, Effect, Layer } from 'effect';
import { HttpIncomingMessage, HttpRouter, HttpServer } from 'effect/http';
import { HttpApiBuilder } from 'effect/http-api';

import { Api } from './Api';
import { Checker as Kernel } from './Checker';

/** The handlers of the paths of the checker: the capabilities with the identity of the image the checker holds, the diagnostics of a design for a check and for a run alike, as the diagnostics give the run, and the program of a diagram of signals with its test, at the path `<Name>.wiring` that the test imports it by. */
const Handlers = HttpApiBuilder.group(
  Api,
  'design',
  Effect.fn(function* (handlers) {
    const kernel = yield* Kernel;
    return handlers
      .handle('capabilities', () =>
        kernel.image.pipe(
          Effect.map(
            (image) => ({ check: true, run: true, program: true, expert: false, image }) as const,
          ),
        ),
      )
      .handle('check', ({ query, payload }) => kernel.check(query.name, payload))
      .handle('run', ({ query, payload }) => kernel.check(query.name, payload))
      .handle('program', ({ query, payload }) =>
        kernel
          .program(query.name, payload)
          .pipe(Effect.map((program) => ({ module: `${query.name}.wiring`, ...program }))),
      );
  }),
);

/** The application a Durable Object serves: the API of the checker with its handlers and the checker, and a body of 64 KiB at most, as a design file is a few KiB, which Effect answers with 413 beyond. */
const Application = Layer.mergeAll(
  HttpApiBuilder.layer(Api).pipe(
    Layer.provide(Handlers),
    Layer.provide(Kernel.layer),
    Layer.provide(HttpServer.layerServices),
  ),
  Layer.succeed(HttpIncomingMessage.MaxBodySize)(ByteSize.kibibytes(64)),
);

/** The Durable Object that holds the checker: the application, built by the first request to the object, which instantiates the checker in turn, and kept with the object, so that the kernel of Lean checks the image once per object. */
export class Checker {
  readonly fetch = HttpRouter.toWebHandler(Application).handler;
}

/** The binding of the Worker to the namespace of its Durable Object, as far as the Worker uses it. */
interface Env {
  readonly Checker: {
    readonly getByName: (name: string) => {
      readonly fetch: (request: Request) => Promise<Response>;
    };
  };
}

/**
 * The Worker, served under `/design/` beside the editor: every request goes to the one Durable Object named `checker`, which holds the checker warm between requests.
 *
 * A body of another type than JSON, which the checker answers with 415 before it reads a byte, goes to the object without its body, the body cancelled here, as workerd fails a Worker whose request is still being read once its response has been sent; the object answers by the type that the headers still name.
 */
export default {
  fetch: (request: Request, env: Env) =>
    request.body === null ||
    (request.headers.get('content-type') ?? '').startsWith('application/json')
      ? env.Checker.getByName('checker').fetch(request)
      : request.body
          .cancel()
          .then(() => env.Checker.getByName('checker').fetch(new Request(request, { body: null }))),
};

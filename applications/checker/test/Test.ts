import { Clock, Data, Effect, Schema } from 'effect';
import { FetchHttpClient, HttpClient, HttpClientRequest } from 'effect/http';
import { HttpApiClient } from 'effect/http-api';

import accumulatorDiagnostics from '../../../libraries/simulation/examples/Design/Accumulator.wiring.diagnostics.json';
import twiceDiagnostics from '../../../libraries/simulation/examples/Design/Twice.wiring.diagnostics.json';
import accumulator from '../../editor/designs/Accumulator.wiring.json';
import twice from '../../editor/designs/Twice.wiring.json';
import { image } from '../../editor/src/Palette.theory';
import { Api } from '../src/Api';

/** A service binding of workerd, as far as the test calls it. */
interface Fetcher {
  readonly fetch: typeof globalThis.fetch;
}

/** The Workers under test, bound by the configuration of workerd: the checker as it is deployed, the checker with an image whose value of a definition, or whose proof of a theorem, has one byte changed, and the checker with an image whose value of a definition, or whose proof of a theorem, is that of another, well-formed and of another type. */
interface Env {
  readonly checker: Fetcher;
  readonly corruptedValue: Fetcher;
  readonly corruptedProof: Fetcher;
  readonly swappedValue: Fetcher;
  readonly swappedProof: Fetcher;
}

/** A check of the test that does not hold, with what was expected and what came. */
class Failed extends Data.TaggedError('Failed')<{ readonly message: string }> {}

/** A schema of what the test compares of the diagnostics of a design: whether Lean accepts it, every refusal, and the run that the kernel of Lean computed, which the checker and the translator give alike. */
const Answer = Schema.Struct({
  design: Schema.String,
  accepted: Schema.Boolean,
  refusals: Schema.Array(
    Schema.Struct({ kind: Schema.String, box: Schema.optionalKey(Schema.String) }),
  ),
  run: Schema.optionalKey(Schema.Json),
});

/** Whether two answers agree on acceptance, refusals and run, whatever the order of the keys of their objects. */
const sameRun = Schema.toEquivalence(
  Answer.mapFields(({ accepted, refusals, run }) => ({ accepted, refusals, run })),
);

/** The text of a design file, as the editor posts it. */
const fileOf = (design: unknown) => new TextEncoder().encode(JSON.stringify(design));

/** Twice with the factor of `box-8`, a `MealyMachine.scale` that takes a `Rat`, given as a pair of them, which Lean refuses. */
const pairFactor = {
  ...twice,
  boxes: twice.boxes.map((box) =>
    box.id === 'box-8'
      ? {
          ...box,
          values: {
            factor: {
              first: { numerator: '2', denominator: '1' },
              second: { numerator: '2', denominator: '1' },
            },
          },
        }
      : box,
  ),
};

/** Twice with the factor of `box-8` given as a text of Lean, which only the translator elaborates. */
const textFactor = {
  ...twice,
  boxes: twice.boxes.map((box) =>
    box.id === 'box-8' ? { ...box, values: {}, parameters: { factor: '2' } } : box,
  ),
};

/** The checks the checker as it is deployed has to pass, in order: through its typed client, and through plain requests where a request breaks its protocol. */
const checks = Effect.gen(function* () {
  const client = yield* HttpApiClient.make(Api, { baseUrl: 'https://checker.test' });
  const http = yield* HttpClient.HttpClient;
  const started = yield* Clock.currentTimeMillis;
  const capabilities = yield* client.design.capabilities();
  const loaded = yield* Clock.currentTimeMillis;
  yield* Effect.log(`capabilities of a cold object in ${loaded - started} ms`, capabilities);
  if (capabilities.image !== image)
    return yield* new Failed({
      message: `Expected the image ${image} of the palette, and the checker holds ${capabilities.image}`,
    });
  yield* client.design.capabilities();
  yield* Effect.log(
    `capabilities of a warm object in ${(yield* Clock.currentTimeMillis) - loaded} ms`,
  );
  yield* Effect.forEach(
    [
      {
        name: 'Accumulator',
        endpoint: client.design.check,
        design: accumulator,
        expected: accumulatorDiagnostics,
      },
      { name: 'Twice', endpoint: client.design.run, design: twice, expected: twiceDiagnostics },
    ],
    ({ name, endpoint, design, expected }) =>
      Effect.gen(function* () {
        const before = yield* Clock.currentTimeMillis;
        const answer = yield* Schema.decodeUnknownEffect(Answer)(
          yield* endpoint({ query: { name }, payload: fileOf(design) }),
        );
        const translated = yield* Schema.decodeEffect(Answer)(expected);
        if (answer.design !== name || !answer.accepted || !sameRun(answer, translated))
          return yield* new Failed({
            message: `Expected ${name} accepted with the run the translator gives, and the checker answers ${JSON.stringify(answer)}`,
          });
        return yield* Effect.log(
          `${name} answered in ${(yield* Clock.currentTimeMillis) - before} ms`,
          answer.run,
        );
      }),
    { discard: true },
  );
  yield* Effect.forEach(
    [
      { name: 'PairFactor', design: pairFactor, kind: 'parameterType' },
      { name: 'TextFactor', design: textFactor, kind: 'elaborationUnavailable' },
    ],
    ({ name, design, kind }) =>
      Effect.gen(function* () {
        const answer = yield* Schema.decodeUnknownEffect(Answer)(
          yield* client.design.check({ query: { name }, payload: fileOf(design) }),
        );
        if (
          answer.accepted ||
          !answer.refusals.some((refusal) => refusal.kind === kind && refusal.box === 'box-8')
        )
          return yield* new Failed({
            message: `Expected ${name} refused by ${kind} at box-8, and the checker answers ${JSON.stringify(answer)}`,
          });
        return yield* Effect.log(`${name} refused`, answer.refusals);
      }),
    { discard: true },
  );
  // A design posted without a name, which the typed client cannot post, as the name is optional on the wire alone.
  const unnamed = yield* http.execute(
    HttpClientRequest.post('https://checker.test/design/check').pipe(
      HttpClientRequest.bodyUint8Array(fileOf(twice), 'application/json'),
    ),
  );
  const named = yield* Schema.decodeUnknownEffect(Answer)(yield* unnamed.json);
  if (named.design !== 'Design')
    return yield* new Failed({
      message: `Expected a design posted without a name named Design, and it is named ${named.design}`,
    });
  return yield* Effect.forEach(
    [
      {
        request: HttpClientRequest.post('https://checker.test/design/check').pipe(
          HttpClientRequest.bodyText(JSON.stringify(twice), 'text/plain'),
        ),
        status: 415,
      },
      {
        request: HttpClientRequest.post('https://checker.test/design/check').pipe(
          HttpClientRequest.bodyUint8Array(new Uint8Array(64 * 1024 + 1), 'application/json'),
        ),
        status: 413,
      },
      {
        request: HttpClientRequest.post('https://checker.test/design/check?name=..%2FTwice').pipe(
          HttpClientRequest.bodyUint8Array(fileOf(twice), 'application/json'),
        ),
        status: 400,
      },
      { request: HttpClientRequest.get('https://checker.test/design/elsewhere'), status: 404 },
    ],
    ({ request, status }) =>
      Effect.gen(function* () {
        const response = yield* http.execute(request);
        // The body read to its end, as workerd ends the test only once every response it gave is.
        yield* response.text;
        if (response.status !== status)
          return yield* new Failed({
            message: `Expected ${request.method} ${request.url} answered with ${status}, and it is answered with ${response.status}`,
          });
        return yield* Effect.log(`${request.method} ${request.url} answered with ${status}`);
      }),
    { discard: true },
  );
});

/** The checks a checker whose image is wrong in the value or the proof of a declaration has to pass: it answers that it is unavailable, as the kernel of Lean refuses the image, names the declaration, and says why, such as a mismatch of types where the image stays well-formed. */
const refuses = (declaration: string, why = '') =>
  Effect.gen(function* () {
    const client = yield* HttpApiClient.make(Api, { baseUrl: 'https://checker.test' });
    return yield* Effect.forEach(
      [
        client.design.capabilities(),
        client.design.check({ query: { name: 'Twice' }, payload: fileOf(twice) }),
      ],
      (request) =>
        Effect.gen(function* () {
          const error = yield* request.pipe(
            Effect.flip,
            Effect.mapError(
              () =>
                new Failed({
                  message: `Expected the image corrupted in ${declaration} refused, and it is accepted`,
                }),
            ),
          );
          if (
            error._tag !== 'ImageRejected' ||
            !error.reason.includes(declaration) ||
            !error.reason.includes(why)
          )
            return yield* new Failed({
              message: `Expected the image corrupted in ${declaration} refused by the kernel of Lean, and the checker fails with ${String(error)}`,
            });
          return yield* Effect.log(`corrupted in ${declaration}: ${error.reason}`);
        }),
      { discard: true },
    );
  });

/** The test that `workerd test` runs once: every check against the Worker it binds, failing at the first that does not hold. */
export default {
  test: (_controller: unknown, env: Env) =>
    Effect.runPromise(
      Effect.forEach(
        [
          { fetcher: env.checker, checks },
          { fetcher: env.corruptedValue, checks: refuses('Falkara.Simulation.MealyMachine.scale') },
          {
            fetcher: env.corruptedProof,
            checks: refuses('Falkara.Simulation.MealyMachine._proof_1'),
          },
          {
            fetcher: env.swappedValue,
            checks: refuses('Falkara.Simulation.MealyMachine.parallel', 'type mismatch'),
          },
          { fetcher: env.swappedProof, checks: refuses('Nat.add_comm', 'type mismatch') },
        ],
        ({ fetcher, checks }) =>
          checks.pipe(
            Effect.provide(FetchHttpClient.layer),
            Effect.provideService(FetchHttpClient.Fetch, (input, init) =>
              fetcher.fetch(input, init),
            ),
          ),
        { discard: true },
      ),
    ),
};

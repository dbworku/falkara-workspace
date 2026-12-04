import { NodeRuntime, NodeServices } from '@effect/platform-node';
import { type Glue, Kernel } from '@falkara/kernel';
import { Clock, Console, Data, Effect, FileSystem, Layer, Option, Path, Schema } from 'effect';
import { Command, Flag } from 'effect/cli';
import { FetchHttpClient } from 'effect/http';
import { HttpApiClient } from 'effect/http-api';

import { Api } from '../src/Api';
import { type Case, generated, samples } from './Cases';

/** A case the kernel did not accept, with what it answered. */
class Refused extends Data.TaggedError('Refused')<{ readonly message: string }> {}

/** A schema of what the benchmark reads of the diagnostics of a design: whether Lean accepts it, and every refusal. */
const Answer = Schema.Struct({
  accepted: Schema.Boolean,
  refusals: Schema.Array(Schema.Json),
});

/** The milliseconds an effect takes, beside its value. */
const timed = <A, E, R>(effect: Effect.Effect<A, E, R>) =>
  Effect.gen(function* () {
    const started = yield* Clock.currentTimeNanos;
    const value = yield* effect;
    return { value, milliseconds: Number((yield* Clock.currentTimeNanos) - started) / 1e6 };
  });

/** The minimum, the median, and the 90th percentile of milliseconds, to one decimal. */
const summary = (milliseconds: ReadonlyArray<number>) => {
  const sorted = milliseconds.toSorted((a, b) => a - b);
  const at = (quantile: number) =>
    (sorted[Math.min(sorted.length - 1, Math.floor(quantile * sorted.length))] ?? 0).toFixed(1);
  return `min ${at(0)}  median ${at(0.5)}  p90 ${at(0.9)}`;
};

/** The kernel built for WebAssembly in this process, from the build of the checker, as a command line runs it: its start is the compilation of the module and the check of the image. */
const local = Effect.gen(function* () {
  const fileSystem = yield* FileSystem.FileSystem;
  const path = yield* Path.Path;
  const checker = yield* path.fromFileUrl(new URL('..', import.meta.url));
  const { default: glue } = yield* Effect.promise(
    (): Promise<{ readonly default: Glue }> => import(path.join(checker, 'build', 'checker.mjs')),
  );
  const bytes = yield* fileSystem.readFile(path.join(checker, 'build', 'checker.wasm'));
  const image = yield* fileSystem.readFile(path.join(checker, 'assets', 'Simulation.export'));
  const started = yield* timed(
    Kernel.compile(bytes).pipe(Effect.flatMap((module) => Kernel.make({ glue, module, image }))),
  );
  const kernel = started.value;
  return {
    start: Effect.succeed(started.milliseconds),
    idle: Option.none(),
    check: kernel.check,
  };
});

/** The checker served over HTTP at a URL, by workerd on this machine or by Cloudflare: its start is the first request, which instantiates the checker where its Durable Object holds none, and a request of its capabilities is one where the kernel does nothing. */
const remote = (url: string) =>
  Effect.gen(function* () {
    const client = yield* HttpApiClient.make(Api, { baseUrl: url });
    return {
      start: timed(client.design.capabilities()).pipe(
        Effect.map(({ milliseconds }) => milliseconds),
      ),
      idle: Option.some(client.design.capabilities()),
      check: (name: string, design: Uint8Array) =>
        client.design.check({ query: { name }, payload: design }),
    };
  });

const url = Flag.String('url').pipe(
  Flag.withDescription(
    'The checker served over HTTP, such as https://workspace.falkara.com or http://localhost:8787; the kernel in this process where left out.',
  ),
  Flag.optional,
);

const repeat = Flag.Int('repeat').pipe(
  Flag.withDescription('How many times every case is checked after a first check that warms it.'),
  Flag.withDefault(20),
);

/**
 * Measures the checker on the cases of the benchmark: how long it takes to start, how long a request takes where the kernel does nothing, and, for every case, the first check and the checks after it. The kernel in this process needs the checker built into `applications/checker/build` first.
 */
const bench = Command.make('bench', { url, repeat }, ({ url, repeat }) =>
  Effect.gen(function* () {
    const fileSystem = yield* FileSystem.FileSystem;
    const path = yield* Path.Path;
    const designs = yield* path.fromFileUrl(new URL('../../editor/designs', import.meta.url));
    const cases: ReadonlyArray<Case> = [
      ...(yield* Effect.forEach(samples, ({ name, measures }) =>
        fileSystem
          .readFileString(path.join(designs, `${name}.wiring.json`))
          .pipe(Effect.map((text) => ({ name, measures, design: JSON.parse(text) }))),
      )),
      ...generated,
    ];
    const target = yield* Option.match(url, { onNone: () => local, onSome: remote });
    yield* Console.log(`target ${Option.getOrElse(url, () => 'kernel in this process')}`);
    yield* Console.log(`start ${(yield* target.start).toFixed(1)} ms`);
    if (Option.isSome(target.idle)) {
      const idle = target.idle.value;
      const times = yield* Effect.forEach(Array.from({ length: repeat }), () =>
        timed(idle).pipe(Effect.map(({ milliseconds }) => milliseconds)),
      );
      yield* Console.log(`request without the kernel  ${summary(times)} ms`);
    }
    yield* Effect.forEach(
      cases,
      ({ name, measures, design }) =>
        Effect.gen(function* () {
          const file = new TextEncoder().encode(JSON.stringify(design));
          const first = yield* timed(target.check(name, file));
          const answer = yield* Schema.decodeUnknownEffect(Answer)(first.value);
          if (!answer.accepted)
            return yield* new Refused({
              message: `${name} is refused: ${JSON.stringify(answer.refusals)}`,
            });
          const times = yield* Effect.forEach(Array.from({ length: repeat }), () =>
            timed(target.check(name, file)).pipe(Effect.map(({ milliseconds }) => milliseconds)),
          );
          return yield* Console.log(
            `${name.padEnd(16)} first ${first.milliseconds.toFixed(1).padStart(7)}  ${summary(times)} ms  (${measures})`,
          );
        }),
      { discard: true },
    );
  }),
);

NodeRuntime.runMain(
  Command.run(bench, { version: '0.0.0' }).pipe(
    Effect.provide(Layer.mergeAll(FetchHttpClient.layer, NodeServices.layer)),
  ),
);

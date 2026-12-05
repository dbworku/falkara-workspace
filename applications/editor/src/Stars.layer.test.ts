// @vitest-environment happy-dom
import { describe, expect, it } from '@effect/vitest';
import { Effect, Layer, Stream } from 'effect';
import { HttpClient, HttpClientResponse } from 'effect/http';

import * as Stars from '#src/Stars';

describe('layer', () => {
  it.effect(
    'asks GitHub for the count without the headers of the tracer, which the preflight of its API refuses another origin',
    () =>
      Effect.gen(function* () {
        const sent: Array<Readonly<Record<string, string>>> = [];
        // GitHub as the browser would answer it: the count of a repository with seven stars, for a request it lets through.
        const github = Layer.succeed(HttpClient.HttpClient)(
          HttpClient.make((request) => {
            sent.push(request.headers);
            return Effect.succeed(
              HttpClientResponse.fromWeb(
                request,
                new Response(JSON.stringify({ stargazers_count: 7 }), { status: 200 }),
              ),
            );
          }),
        );

        const readings = yield* Stars.Stars.use((stars) =>
          Stream.runCollect(stars.readings.pipe(Stream.take(1))),
        ).pipe(Effect.provide(Stars.Stars.layer.pipe(Layer.provide(github))));

        expect(readings).toStrictEqual([{ count: 7, kept: false }]);
        expect(sent).toHaveLength(1);
        expect(Object.keys(sent[0] ?? {})).not.toContain('b3');
        expect(Object.keys(sent[0] ?? {})).not.toContain('traceparent');
      }),
  );
});

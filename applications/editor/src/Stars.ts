import { Clock, Context, Data, Duration, Effect, Layer, Option, Ref, Schema, Stream } from 'effect';
import { FetchHttpClient, HttpClient, HttpClientResponse } from 'effect/http';
import * as KeyValueStore from 'effect/persistence/KeyValueStore';

import { localStorage } from '#src/Storage';

/** The repository of Falkara Workspace on GitHub, by its owner and its name. */
export const repository = 'falkara/workspace';

/** The page of the repository, which the link beside the wordmark opens. */
export const repositoryUrl = `https://github.com/${repository}`;

/** The key the browser keeps the last count of the stars under across visits, with its short form and when it was read, which the inline script of `index.html` reads before the first paint too. */
export const starsKey = 'falkara-editor/stars';

/** The time between two requests of a tab while it stays visible: ten minutes, six requests an hour, so that a tab stays within a tenth of the 60 requests an hour GitHub gives an address without sign-in, with room for several tabs behind one address and the requests of a return. */
export const interval = Duration.minutes(10);

/** The least time between two requests of a tab, so that a tab the person keeps returning to asks at most once in it. */
export const gap = Duration.seconds(15);

/** The time to wait where GitHub refuses a request for its limit and says no time, as its documentation asks. */
export const pause = Duration.minutes(1);

/** How long a new count rolls in, in milliseconds, the old one sliding up and out as it slides in from below. */
export const rollDuration = 300;

/** A schema of the answer of the API of GitHub for a repository, of which the editor reads the count of its stars alone. */
const Answer = Schema.Struct({ stargazers_count: Schema.Int });

/** A schema of the last count of the stars as the browser keeps it: the count, its short form, which the inline script of `index.html` shows before the first paint, and when it was read, in milliseconds since the epoch. */
const Kept = Schema.fromJsonString(
  Schema.Struct({ count: Schema.Int, short: Schema.String, at: Schema.Int }),
);

/**
 * The count of stars written short, as GitHub writes it: as it is below a thousand, and above it in thousands or millions to one decimal, the decimal left out where it is a zero, as `0`, `7`, `847`, `1.2k`, `12.4k` and `3M`.
 *
 * @param count The count of stars, a whole number of no sign.
 */
export const shortOf = (count: number): string => {
  // The count in a unit to one decimal, the zero after the point left out.
  const inUnit = (unit: number, suffix: string) => `${Number((count / unit).toFixed(1))}${suffix}`;
  return count < 1000 ? `${count}` : count < 999_950 ? inUnit(1000, 'k') : inUnit(1_000_000, 'M');
};

/** What GitHub answered one request for the count: the count, a refusal for its limit with the time from which it takes requests again, in milliseconds since the epoch, or no answer that holds a count. */
export type Asked = Data.TaggedEnum<{
  Counted: { readonly count: number };
  Limited: { readonly until: number };
  Unanswered: {};
}>;
export const Asked = Data.taggedEnum<Asked>();

/** A count the link shows, or none where none is known, and whether it is the one the browser kept from a visit before, which the first paint showed already. */
export interface Reading {
  readonly count: number | null;
  readonly kept: boolean;
}

/** Whether the tab is shown, as it becomes visible or the window regains focus, or hidden. */
export type Visibility = 'shown' | 'hidden';

/**
 * The counts the link shows while it is drawn: the count kept from a visit before, at once, then the count GitHub gives, asked as the tab is shown and every `interval` while it stays shown, never within `gap` of the request before, and never while the tab is hidden. A refusal for the limit keeps the count known and waits for the time GitHub gives; a request that gives no count keeps the count known, or gives none where none is known.
 *
 * @param options.kept The count the browser kept from a visit before, if any.
 * @param options.visibility Whether the tab is shown, starting with whether it is shown now.
 * @param options.ask One request for the count.
 */
export const readingsOf = (options: {
  readonly kept: Option.Option<number>;
  readonly visibility: Stream.Stream<Visibility>;
  readonly ask: Effect.Effect<Asked>;
}): Stream.Stream<Reading> =>
  Stream.unwrap(
    Effect.gen(function* () {
      const known = yield* Ref.make(Option.isSome(options.kept));
      // When the last request was sent and until when GitHub refuses one, in milliseconds since the epoch.
      const asked = yield* Ref.make(Number.NEGATIVE_INFINITY);
      const limited = yield* Ref.make(Number.NEGATIVE_INFINITY);
      const refused = yield* Ref.make(false);
      // One request, as soon as the time since the request before and the limit allow, and the reading it gives, if any: the first as the tab is shown after `gap`, one after a refusal for the limit at the time GitHub gave, and every other after `interval`.
      const round = (first: boolean) =>
        Effect.gen(function* () {
          const after = first || (yield* Ref.get(refused)) ? gap : interval;
          const earliest = Math.max(
            (yield* Ref.get(asked)) + Duration.toMillis(after),
            yield* Ref.get(limited),
          );
          const wait = earliest - (yield* Clock.currentTimeMillis);
          if (wait > 0) yield* Effect.sleep(Duration.millis(wait));
          yield* Ref.set(asked, yield* Clock.currentTimeMillis);
          const answer = yield* options.ask;
          yield* Ref.set(refused, Asked.$is('Limited')(answer));
          if (Asked.$is('Limited')(answer)) yield* Ref.set(limited, answer.until);
          if (Asked.$is('Counted')(answer)) {
            yield* Ref.set(known, true);
            return [{ count: answer.count, kept: false }];
          }
          return (yield* Ref.get(known)) ? [] : [{ count: null, kept: false }];
        });
      // The requests while the tab is shown.
      const rounds = Stream.fromEffect(round(true)).pipe(
        Stream.concat(Stream.fromEffectRepeat(round(false))),
        Stream.flatMap((readings: ReadonlyArray<Reading>) => Stream.fromIterable(readings)),
      );
      return Stream.fromIterable(
        Option.match(options.kept, {
          onNone: () => [],
          onSome: (count): ReadonlyArray<Reading> => [{ count, kept: true }],
        }),
      ).pipe(
        Stream.concat(
          options.visibility.pipe(
            Stream.switchMap((visibility) => (visibility === 'shown' ? rounds : Stream.empty)),
          ),
        ),
      );
    }),
  );

/**
 * The time from which GitHub takes requests again after it refused one for its limit, in milliseconds since the epoch, by the headers it answered with, as its documentation orders them: the seconds of `retry-after`, else the reset of the limit where none is left, else `pause`.
 *
 * @param headers The headers of the refusal.
 * @param now The time of the refusal, in milliseconds since the epoch.
 */
export const limitedUntil = (headers: Readonly<Record<string, string>>, now: number): number => {
  const retryAfter = Number(headers['retry-after']);
  const reset = Number(headers['x-ratelimit-reset']);
  return headers['retry-after'] !== undefined && Number.isFinite(retryAfter)
    ? now + retryAfter * 1000
    : headers['x-ratelimit-remaining'] === '0' && Number.isFinite(reset)
      ? reset * 1000
      : now + Duration.toMillis(pause);
};

/** The count of the stars of the repository of Falkara Workspace on GitHub, kept current while the start screen shows it beside the wordmark. */
export class Stars extends Context.Service<
  Stars,
  {
    /** The counts the link shows while the start screen is drawn, as `readingsOf` gives them. */
    readonly readings: Stream.Stream<Reading>;
  }
>()('editor/Stars') {
  /** The count GitHub gives, by requests to its API over the HTTP client of Effect, past the cache of the browser, as GitHub lets one keep its answer for a minute; kept in the local storage of the browser with its short form and when it was read, so that a visit after shows it at once; and asked by `readingsOf` as the document is shown and hidden and the window regains focus. */
  static readonly layer = Layer.effect(
    Stars,
    Effect.gen(function* () {
      const client = yield* HttpClient.HttpClient;
      const store = yield* KeyValueStore.KeyValueStore;
      const keep = (count: number) =>
        Clock.currentTimeMillis.pipe(
          Effect.flatMap((at) => Schema.encodeEffect(Kept)({ count, short: shortOf(count), at })),
          Effect.flatMap((text) => store.set(starsKey, text)),
          Effect.ignore,
        );
      // The request carries no headers of the tracer, `b3` and `traceparent`, which the API of GitHub does not allow another origin to send, so that the browser's preflight would refuse it.
      const ask = client.get(`https://api.github.com/repos/${repository}`).pipe(
        Effect.provideService(FetchHttpClient.RequestInit, { cache: 'no-store' }),
        Effect.provideService(HttpClient.TracerPropagationEnabled, false),
        Effect.flatMap((response) =>
          response.status === 200
            ? HttpClientResponse.schemaBodyJson(Answer)(response).pipe(
                Effect.tap((answer) => keep(answer.stargazers_count)),
                Effect.map((answer): Asked => Asked.Counted({ count: answer.stargazers_count })),
              )
            : response.status === 403 || response.status === 429
              ? Clock.currentTimeMillis.pipe(
                  Effect.map((now) =>
                    Asked.Limited({ until: limitedUntil(response.headers, now) }),
                  ),
                )
              : Effect.succeed(Asked.Unanswered()),
        ),
        Effect.orElseSucceed(() => Asked.Unanswered()),
      );
      const document = globalThis.document;
      const visibilityNow = (): Visibility =>
        document.visibilityState === 'hidden' ? 'hidden' : 'shown';
      const visibility = Stream.sync(visibilityNow).pipe(
        Stream.concat(
          Stream.merge(
            Stream.fromEventListener(document, 'visibilitychange').pipe(Stream.map(visibilityNow)),
            Stream.fromEventListener(globalThis.window, 'focus').pipe(
              Stream.map((): Visibility => 'shown'),
            ),
          ),
        ),
      );
      return Stars.of({
        readings: Stream.unwrap(
          store.get(starsKey).pipe(
            Effect.flatMap((text) =>
              text === undefined
                ? Effect.succeedNone
                : Schema.decodeEffect(Kept)(text).pipe(
                    Effect.map((kept) => kept.count),
                    Effect.option,
                  ),
            ),
            Effect.orElseSucceed(() => Option.none<number>()),
            Effect.map((kept) => readingsOf({ kept, visibility, ask })),
          ),
        ),
      });
    }),
  ).pipe(Layer.provide(localStorage));

  /** What a test gives in place of GitHub: the readings it is given, as the link would show them. */
  static readonly layerTest = (readings: ReadonlyArray<Reading>) =>
    Layer.succeed(Stars)(Stars.of({ readings: Stream.fromIterable(readings) }));
}

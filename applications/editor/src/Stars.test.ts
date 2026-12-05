import { describe, expect, it } from '@effect/vitest';
import { Duration, Effect, Option, Queue, Ref, Stream } from 'effect';
import { TestClock } from 'effect/testing';
import { HtmlLocator, HtmlScene } from 'effect/ui/html/testing';

import { Editor } from '#src/Editor';
import { EditorMessage } from '#src/EditorDefinition';
import * as Stars from '#src/Stars';

describe('shortOf', () => {
  it.each([
    [0, '0'],
    [7, '7'],
    [847, '847'],
    [999, '999'],
    [1000, '1k'],
    [1234, '1.2k'],
    [12_400, '12.4k'],
    [999_949, '999.9k'],
    [999_950, '1M'],
    [3_040_000, '3M'],
  ])('writes %i stars as %s', (count, short) => {
    expect(Stars.shortOf(count)).toBe(short);
  });
});

describe('limitedUntil', () => {
  it.each([
    [{ 'retry-after': '30' }, 1_030_000],
    [{ 'x-ratelimit-remaining': '0', 'x-ratelimit-reset': '4000' }, 4_000_000],
    [{ 'x-ratelimit-remaining': '12' }, 1_060_000],
    [{}, 1_060_000],
  ])('waits after a refusal with %j until %i', (headers, until) => {
    expect(Stars.limitedUntil(headers, 1_000_000)).toBe(until);
  });
});

/** The readings of `Stars.readingsOf` over a tab whose visibility a test sets and requests it answers in order, the last answer repeated, run in the background, with the count of the requests sent. */
const watch = (kept: Option.Option<number>, answers: ReadonlyArray<Stars.Asked>) =>
  Effect.gen(function* () {
    const visibility = yield* Queue.unbounded<Stars.Visibility>();
    const asked = yield* Ref.make(0);
    const seen = yield* Ref.make<ReadonlyArray<Stars.Reading>>([]);
    const ask = Ref.getAndUpdate(asked, (count) => count + 1).pipe(
      Effect.map(
        (count) => answers[Math.min(count, answers.length - 1)] ?? Stars.Asked.Unanswered(),
      ),
    );
    yield* Stars.readingsOf({ kept, visibility: Stream.fromQueue(visibility), ask }).pipe(
      Stream.runForEach((reading) => Ref.update(seen, (readings) => [...readings, reading])),
      Effect.forkChild,
    );
    return {
      show: (shown: Stars.Visibility) =>
        Queue.offer(visibility, shown).pipe(
          Effect.andThen(Effect.yieldNow.pipe(Effect.repeat({ times: 20 }))),
        ),
      asked: Ref.get(asked),
      seen: Ref.get(seen),
    };
  });

describe('readingsOf', () => {
  it.effect(
    'asks nothing while the tab is hidden, and shows the count kept from a visit before',
    () =>
      Effect.gen(function* () {
        const tab = yield* watch(Option.some(12), [Stars.Asked.Counted({ count: 13 })]);
        yield* tab.show('hidden');
        yield* TestClock.adjust(Duration.hours(2));

        expect(yield* tab.asked).toBe(0);
        expect(yield* tab.seen).toStrictEqual([{ count: 12, kept: true }]);
      }),
  );

  it.effect(
    'asks as the tab is shown and every interval while it stays shown, and stops as it is hidden',
    () =>
      Effect.gen(function* () {
        const tab = yield* watch(Option.none(), [
          Stars.Asked.Counted({ count: 0 }),
          Stars.Asked.Counted({ count: 1 }),
        ]);
        yield* tab.show('shown');
        yield* TestClock.adjust(Duration.millis(1));
        expect(yield* tab.asked).toBe(1);

        yield* TestClock.adjust(Stars.interval);
        expect(yield* tab.asked).toBe(2);

        yield* tab.show('hidden');
        yield* TestClock.adjust(Duration.hours(1));
        expect(yield* tab.asked).toBe(2);
        expect(yield* tab.seen).toStrictEqual([
          { count: 0, kept: false },
          { count: 1, kept: false },
        ]);
      }),
  );

  it.effect('asks again as the tab returns, but never within the gap of the request before', () =>
    Effect.gen(function* () {
      const tab = yield* watch(Option.none(), [Stars.Asked.Counted({ count: 5 })]);
      yield* tab.show('shown');
      yield* TestClock.adjust(Duration.millis(1));
      yield* tab.show('shown');
      yield* TestClock.adjust(Duration.millis(1));
      expect(yield* tab.asked).toBe(1);

      yield* TestClock.adjust(Stars.gap);
      expect(yield* tab.asked).toBe(2);
    }),
  );

  it.effect(
    'keeps the count known while GitHub limits the requests, and asks again at the time it gives',
    () =>
      Effect.gen(function* () {
        const tab = yield* watch(Option.some(12), [
          Stars.Asked.Limited({ until: Duration.toMillis(Duration.minutes(30)) }),
          Stars.Asked.Counted({ count: 14 }),
        ]);
        yield* tab.show('shown');
        yield* TestClock.adjust(Duration.millis(1));
        yield* TestClock.adjust(Duration.minutes(29));
        expect(yield* tab.asked).toBe(1);
        expect(yield* tab.seen).toStrictEqual([{ count: 12, kept: true }]);

        yield* TestClock.adjust(Duration.minutes(1));
        expect(yield* tab.asked).toBe(2);
        expect(yield* tab.seen).toStrictEqual([
          { count: 12, kept: true },
          { count: 14, kept: false },
        ]);
      }),
  );

  it.effect('keeps the count known where GitHub cannot be reached', () =>
    Effect.gen(function* () {
      const tab = yield* watch(Option.some(12), [Stars.Asked.Unanswered()]);
      yield* tab.show('shown');
      yield* TestClock.adjust(Stars.interval);

      expect(yield* tab.asked).toBe(2);
      expect(yield* tab.seen).toStrictEqual([{ count: 12, kept: true }]);
    }),
  );

  it.effect('gives none where GitHub cannot be reached and no count is known', () =>
    Effect.gen(function* () {
      const tab = yield* watch(Option.none(), [Stars.Asked.Unanswered()]);
      yield* tab.show('shown');
      yield* TestClock.adjust(Duration.millis(1));

      expect(yield* tab.seen).toStrictEqual([{ count: null, kept: false }]);
    }),
  );
});

describe('view', () => {
  it.effect(
    'links the wordmark to the repository with the word Star while no count is known, then with the true count, a zero too',
    () =>
      Effect.gen(function* () {
        const scene = yield* HtmlScene.make(Editor, {});

        scene
          .expect(HtmlLocator.role('link', { name: 'Star Falkara Workspace on GitHub' }))
          .toHaveAttribute('href', Stars.repositoryUrl)
          .expect(HtmlLocator.role('link', { name: 'Star Falkara Workspace on GitHub' }))
          .toHaveText('Star')
          .subscription(
            'stars',
            EditorMessage.AnsweredStars({ count: 0, kept: false, still: false }),
          )
          .expect(HtmlLocator.role('link', { name: 'Star Falkara Workspace on GitHub, 0 stars' }))
          .toHaveText('0')
          .subscription(
            'stars',
            EditorMessage.AnsweredStars({ count: null, kept: false, still: false }),
          )
          .expect(HtmlLocator.role('link', { name: 'Star Falkara Workspace on GitHub, 0 stars' }))
          .toHaveText('0');
      }),
  );

  it.effect('rolls a new count in over the one before, which leaves once the roll has played', () =>
    Effect.gen(function* () {
      const scene = yield* HtmlScene.make(Editor, {});

      scene
        .subscription(
          'stars',
          EditorMessage.AnsweredStars({ count: 12_400, kept: true, still: false }),
        )
        .expect(HtmlLocator.role('link', { name: 'Star Falkara Workspace on GitHub, 12400 stars' }))
        .toHaveText('12.4k')
        .subscription(
          'stars',
          EditorMessage.AnsweredStars({ count: 12_500, kept: false, still: false }),
        )
        .expect(HtmlLocator.role('link', { name: 'Star Falkara Workspace on GitHub, 12500 stars' }))
        .toHaveText('12.5k12.4k')
        .subscription('rolled:12500', EditorMessage.RolledStars())
        .expect(HtmlLocator.role('link', { name: 'Star Falkara Workspace on GitHub, 12500 stars' }))
        .toHaveText('12.5k')
        .subscription(
          'stars',
          EditorMessage.AnsweredStars({ count: 12_510, kept: false, still: false }),
        )
        .expect(HtmlLocator.role('link', { name: 'Star Falkara Workspace on GitHub, 12510 stars' }))
        .toHaveText('12.5k');
    }),
  );

  it.effect('changes the count at once, with no roll, where the person asks for less motion', () =>
    Effect.gen(function* () {
      const scene = yield* HtmlScene.make(Editor, {});

      scene
        .subscription('stars', EditorMessage.AnsweredStars({ count: 7, kept: true, still: true }))
        .subscription('stars', EditorMessage.AnsweredStars({ count: 8, kept: false, still: true }))
        .expect(HtmlLocator.role('link', { name: 'Star Falkara Workspace on GitHub, 8 stars' }))
        .toHaveText('8');
    }),
  );
});

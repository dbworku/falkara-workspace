import { describe, expect, it } from '@effect/vitest';
import { Effect, Fiber, Layer } from 'effect';
import * as KeyValueStore from 'effect/persistence/KeyValueStore';
import { TestClock } from 'effect/testing';
import { Story } from 'effect/ui/testing';

import * as Geometry from '#src/Geometry';
import {
  ReadSession,
  Session,
  SessionEvents,
  SessionMessage,
  keep,
  keepDelay,
  sessionKey,
} from '#src/Session';

/** A session as the editor keeps it: one box, the view panned and zoomed, a closed group, a pin, the palette widened, the inspector narrowed, and no file. */
const kept = {
  design: {
    boxes: [
      {
        id: 'box-1',
        primitive: 'MealyMachine.make',
        position: { x: 32, y: 32 },
        parameters: { structure: 'fun s i => (i, s)' },
      },
    ],
    wires: [],
  },
  view: { x: -40, y: 12, zoom: 1.5 },
  mode: 'circuits' as const,
  collapsed: ['runs' as const],
  pinned: ['MealyMachine.series'],
  paletteWidth: 320,
  rail: false,
  inspectorWidth: 256,
  inspectorFolded: false,
  file: null,
  started: true,
  connections: [{ provider: 'gitlab' as const, account: 'falkara' }],
  recent: [{ provider: 'gitlab' as const, repository: 'falkara/workspace' }],
};

describe('update', () => {
  it.effect('tells the editor the session the browser keeps as it starts', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Session, {});

      story
        .expectExact(ReadSession)
        .resolve(ReadSession, SessionMessage.SucceededReadSession({ stored: JSON.stringify(kept) }))
        .emitted(SessionEvents.RestoredSession({ kept }));

      expect(story.model.forgotten).toBe(false);
    }),
  );

  it.effect(
    'reads a session kept before the panels were resized, the modes and the start screen as one of the first widths in Signals, on the start screen',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Session, {});
        const {
          mode: _mode,
          paletteWidth: _width,
          rail: _rail,
          inspectorWidth: _inspector,
          inspectorFolded: _folded,
          file: _file,
          started: _started,
          connections: _connections,
          recent: _recent,
          ...older
        } = kept;

        story
          .resolve(
            ReadSession,
            SessionMessage.SucceededReadSession({ stored: JSON.stringify(older) }),
          )
          .emitted(
            SessionEvents.RestoredSession({
              kept: {
                ...older,
                mode: 'signals',
                paletteWidth: Geometry.paletteWidths.initial,
                rail: false,
                inspectorWidth: Geometry.inspectorWidths.initial,
                inspectorFolded: false,
                file: null,
                started: false,
                connections: [],
                recent: [],
              },
            }),
          );
      }),
  );

  it.effect(
    'tells the editor there is none where the browser keeps no session, or keeps no session it reads',
    () =>
      Effect.gen(function* () {
        const none = yield* Story.make(Session, {});
        const garbled = yield* Story.make(Session, {});

        none
          .resolve(ReadSession, SessionMessage.SucceededReadSession({ stored: null }))
          .emitted(SessionEvents.FoundNoSession());
        garbled
          .resolve(ReadSession, SessionMessage.SucceededReadSession({ stored: '{"design":1}' }))
          .emitted(SessionEvents.FoundNoSession());
      }),
  );

  it.effect(
    'says the session lasts only as long as the page where the browser refuses to read, and that there is none',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Session, {});

        story
          .resolve(ReadSession, SessionMessage.FailedReadSession())
          .emitted(SessionEvents.FoundNoSession());

        expect(story.model.forgotten).toBe(true);
      }),
  );
});

describe('keep', () => {
  it.effect(
    'keeps the session once it has rested for the delay, which ReadSession reads back',
    () =>
      Effect.gen(function* () {
        const store = yield* KeyValueStore.KeyValueStore;
        const json = JSON.stringify(kept);

        const keeping = yield* Effect.forkChild(keep(json));
        yield* TestClock.adjust('299 millis');
        const early = yield* store.get(sessionKey);
        yield* TestClock.adjust('1 millis');
        yield* Fiber.join(keeping);
        const read = yield* ReadSession.make().effect;

        expect(keepDelay).toBe('300 millis');
        expect(early).toBeUndefined();
        expect(read).toStrictEqual(SessionMessage.SucceededReadSession({ stored: json }));
      }).pipe(
        Effect.provide(ReadSession.layer.pipe(Layer.provideMerge(KeyValueStore.layerMemory))),
      ),
  );
});

import * as stylex from '@stylexjs/stylex';
import { Effect, Exit, Layer, Schema } from 'effect';
import * as KeyValueStore from 'effect/persistence/KeyValueStore';
import { Command, Component, UiSchema } from 'effect/ui';
import { Html } from 'effect/ui/html';

import { Design } from '#src/Design';
import { Connection, DesignFile, Group, Origin, View } from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';
import * as Palette from '#src/Palette';
import { localStorage } from '#src/Storage';
import { styled } from '#src/Styled';

/** The key the browser keeps the session of the editor under in its local storage. */
export const sessionKey = 'falkara-editor/session';

/** A schema of what the editor keeps of a session for the next visit, everything a person made or set rather than did for a moment: the design, the parameters written in the inspector included, how the canvas is shown, the mode of the editor, the groups of the palette they closed, the primitives they pinned, the width and the fold of the palette and of the inspector, the file of the design, whether the start screen was left, the providers they are connected to and the repositories they opened designs from. */
export const Kept = Schema.Struct({
  /** The design on the canvas. */
  design: Design,
  /** How the canvas is shown in its panel. */
  view: View,
  /** The mode of the editor, which a session kept before the modes reads as Signals, the one domain the editor had. */
  mode: Palette.Mode.pipe(Schema.withDecodingDefaultKey(Effect.succeed('signals' as const))),
  /** The groups of the palette that are closed. */
  collapsed: Schema.Array(Group),
  /** The pinned primitives, by name, in the order they were pinned. */
  pinned: Schema.Array(Schema.String),
  /** The width of the palette, which a session kept before the palette was resized reads as the width it starts at. */
  paletteWidth: Schema.Finite.pipe(
    Schema.withDecodingDefaultKey(Effect.succeed(Geometry.paletteWidths.initial)),
  ),
  /** Whether the palette is folded to its rail, which a session kept before the rail reads as unfolded. */
  rail: Schema.Boolean.pipe(Schema.withDecodingDefaultKey(Effect.succeed(false))),
  /** The width of the inspector, which a session kept before the inspector was resized reads as the width it starts at. */
  inspectorWidth: Schema.Finite.pipe(
    Schema.withDecodingDefaultKey(Effect.succeed(Geometry.inspectorWidths.initial)),
  ),
  /** Whether the inspector is folded to its rail, which a session kept before reads as unfolded. */
  inspectorFolded: Schema.Boolean.pipe(Schema.withDecodingDefaultKey(Effect.succeed(false))),
  /** The design file the design was last opened from or saved to, which a session kept before reads as none, the design untitled. */
  file: Schema.NullOr(DesignFile).pipe(Schema.withDecodingDefaultKey(Effect.succeed(null))),
  /** Whether the person had left the start screen, which a session kept before the start screen reads as not, so that an empty design shows the start screen. */
  started: Schema.Boolean.pipe(Schema.withDecodingDefaultKey(Effect.succeed(false))),
  /** The providers the person is connected to, which a session kept before the providers reads as none. */
  connections: Schema.Array(Connection).pipe(Schema.withDecodingDefaultKey(Effect.succeed([]))),
  /** The repositories designs were opened from, the latest first, which a session kept before the providers reads as none. */
  recent: Schema.Array(Origin).pipe(Schema.withDecodingDefaultKey(Effect.succeed([]))),
});

/** What the editor keeps of a session. */
export type Kept = typeof Kept.Type;

/** A schema of the session as the browser keeps it, as JSON text. */
export const KeptJson = Schema.fromJsonString(Kept);

/** A schema of what happens to the reading of the session, each a fact named for its cause. */
export const SessionMessage = UiSchema.TaggedEnum({
  /** The browser gave the session it keeps under the key, as it was written, or nothing when it keeps none. */
  SucceededReadSession: { stored: Schema.NullOr(Schema.String) },
  /** The browser refused to read its storage. */
  FailedReadSession: {},
});

/** What happens to the reading of the session. */
export type SessionMessage = typeof SessionMessage.Type;

/** A schema of what the reading of the session tells the editor. */
export const SessionEvents = UiSchema.TaggedEnum({
  /** The browser gave a session it keeps, which the editor takes up. */
  RestoredSession: { kept: Kept },
  /** The browser keeps no session the editor reads, or refused to read its storage, so that the editor starts as it is. */
  FoundNoSession: {},
});

/** The reading of the session, as a component of its own, apart from the editor, which holds the session: it reads it as it starts and tells the editor, and says when the browser keeps nothing, so that the session lasts only as long as the page. */
export const SessionDef = Html.component({
  name: 'Session',
  model: Schema.Struct({
    /** Whether the browser refused to read its storage. */
    forgotten: Schema.Boolean,
  }),
  message: SessionMessage,
  events: SessionEvents,
});

/** The Command that reads the session the browser keeps, and says what it read or that the browser refused. It reaches the storage through the key-value store of Effect, so that a test gives it one of its own. */
export class ReadSession extends Command.Service<ReadSession>()('editor/ReadSession', {
  args: {},
  success: SessionMessage,
}) {
  static readonly layer = this.toLayer(
    Effect.gen(function* () {
      const store = yield* KeyValueStore.KeyValueStore;
      return () =>
        store.get(sessionKey).pipe(
          Effect.match({
            onSuccess: (stored) => SessionMessage.SucceededReadSession({ stored: stored ?? null }),
            onFailure: () => SessionMessage.FailedReadSession(),
          }),
        );
    }),
  );
}

/** How long the session stays unchanged before the browser keeps it, so that a drag, which changes the design at every move of the pointer, is kept once it rests rather than at every move. */
export const keepDelay = '300 millis';

/** Has the browser keep a session, once it has stayed unchanged for the delay: the work of the Subscription the editor keys on the session, which a change of the session starts anew, so that the keeping before it is given up. A browser that refuses keeps nothing, which the reading of the session says as the next page starts. */
export const keep = (json: string) =>
  Effect.gen(function* () {
    yield* Effect.sleep(keepDelay);
    const store = yield* KeyValueStore.KeyValueStore;
    yield* store.set(sessionKey, json);
  }).pipe(Effect.ignore);

/** The styles of the reading of the session: a status read aloud, and seen, quiet, only where the browser keeps nothing. */
const styles = stylex.create({
  status: {
    marginBlockStart: stylex.env.space.two,
    marginBlockEnd: 0,
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
  },
  unseen: {
    position: 'absolute',
    width: 1,
    height: 1,
    margin: 0,
    overflow: 'hidden',
    clipPath: 'inset(50%)',
    whiteSpace: 'nowrap',
  },
});

/** The reading of the session without the Layers it provides itself, for a test that provides its own. A session the browser keeps that is no session, as from a later editor, is read as none. */
export const SessionNoDeps = SessionDef.make({
  init: ($) => $.set({ forgotten: false }).run(ReadSession.make()),
  update: {
    SucceededReadSession: ($, { stored }) =>
      stored === null
        ? $.emit(SessionEvents.FoundNoSession())
        : Exit.match(Schema.decodeExit(KeptJson)(stored), {
            onFailure: () => $.emit(SessionEvents.FoundNoSession()),
            onSuccess: (kept) => $.emit(SessionEvents.RestoredSession({ kept })),
          }),
    FailedReadSession: ($) => $.evolve({ forgotten: true }).emit(SessionEvents.FoundNoSession()),
  },
  view: (h, model) =>
    styled(h.p.attr('role', 'status'), model.forgotten ? styles.status : styles.unseen).children(
      model.forgotten
        ? 'The browser keeps nothing here, so the design and the pins last until the page is left.'
        : '',
    ),
});

/** The reading of the session with what it provides itself: the Command that reads it, over the local storage of the browser. */
export const Session = SessionNoDeps.pipe(
  Component.provide(ReadSession.layer.pipe(Layer.provide(localStorage))),
);

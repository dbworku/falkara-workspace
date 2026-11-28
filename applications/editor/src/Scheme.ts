import { Command, Component, UiSchema } from '@effect/ui';
import { Toggle } from '@effect/ui-kit';
import { Html, HtmlHead } from '@effect/ui/html';
import * as stylex from '@stylexjs/stylex';
import { Effect, Layer, Schema } from 'effect';
import * as KeyValueStore from 'effect/persistence/KeyValueStore';

import { localStorage } from '#src/Storage';
import { styled } from '#src/Styled';

/** A schema of the color schemes the editor is shown in: the one the system prefers, which the browser follows, or the light or the dark one, as the person chose. */
export const SchemeChoice = Schema.Literals(['system', 'light', 'dark']);

/** A color scheme the editor is shown in. */
export type SchemeChoice = typeof SchemeChoice.Type;

/** The key the browser keeps the chosen scheme under in its local storage. The inline script of `index.html` reads the same key, so that a prerendered document is drawn in the chosen scheme before the editor runs. */
export const schemeKey = 'falkara-editor/scheme';

/** A schema of what the switch of the color scheme holds. */
export const SchemeModel = Schema.Struct({
  /** The scheme the person chose, until the choice the browser remembers is read, which the document never learns from the server. */
  chosen: Schema.NullOr(SchemeChoice),
  /** Whether the browser refused to read or to keep the choice, as one does that blocks the storage of the site, so that the choice lasts only as long as the page, which the switch says. */
  forgotten: Schema.Boolean,
});

/** What the switch of the color scheme holds. */
export type SchemeModel = typeof SchemeModel.Type;

/** A schema of what happens to the switch of the color scheme, each a fact named for its cause. */
export const SchemeMessage = UiSchema.TaggedEnum({
  /** A scheme was chosen by its button. */
  ClickedScheme: { scheme: SchemeChoice },
  /** The browser gave the scheme it keeps under the key, as it was written, or nothing when it keeps none. */
  SucceededReadScheme: { stored: Schema.NullOr(Schema.String) },
  /** The browser refused to read its storage. */
  FailedReadScheme: {},
  /** The browser kept the chosen scheme. */
  SucceededWriteScheme: {},
  /** The browser refused to keep the chosen scheme. */
  FailedWriteScheme: {},
});

/** What happens to the switch of the color scheme. */
export type SchemeMessage = typeof SchemeMessage.Type;

/** The switch of the color scheme, as a component of its own: it keeps the choice in the browser and sets it on the document, apart from the design the editor holds. */
export const SchemeDef = Html.component({
  name: 'Scheme',
  model: SchemeModel,
  message: SchemeMessage,
});

/** The Command that reads the scheme the browser keeps, and says what it read or that the browser refused. It reaches the storage through the key-value store of Effect, so that a test gives it one of its own. */
export class ReadScheme extends Command.Service<ReadScheme>()('editor/ReadScheme', {
  args: {},
  success: SchemeMessage,
}) {
  static readonly layer = this.toLayer(
    Effect.gen(function* () {
      const store = yield* KeyValueStore.KeyValueStore;
      return () =>
        store.get(schemeKey).pipe(
          Effect.match({
            onSuccess: (stored) => SchemeMessage.SucceededReadScheme({ stored: stored ?? null }),
            onFailure: () => SchemeMessage.FailedReadScheme(),
          }),
        );
    }),
  );
}

/** The Command that has the browser keep the chosen scheme, and says whether it did. */
export class WriteScheme extends Command.Service<WriteScheme>()('editor/WriteScheme', {
  args: { scheme: SchemeChoice },
  success: SchemeMessage,
}) {
  static readonly layer = this.toLayer(
    Effect.gen(function* () {
      const store = yield* KeyValueStore.KeyValueStore;
      return ({ scheme }) =>
        store.set(schemeKey, scheme).pipe(
          Effect.match({
            onSuccess: () => SchemeMessage.SucceededWriteScheme(),
            onFailure: () => SchemeMessage.FailedWriteScheme(),
          }),
        );
    }),
  );
}

/** The schemes the switch offers, in its order, each with its label, which names its button, and its glyph, drawn on a square of sixteen: a screen for the scheme of the system, a sun for the light, and a moon for the dark. */
const schemes: ReadonlyArray<{
  readonly scheme: SchemeChoice;
  readonly label: string;
  readonly glyph: ReadonlyArray<string>;
}> = [
  { scheme: 'system', label: 'System', glyph: ['M2 3h12v8H2z', 'M6 14h4', 'M8 11v3'] },
  {
    scheme: 'light',
    label: 'Light',
    glyph: [
      'M8 5.5a2.5 2.5 0 1 0 0 5a2.5 2.5 0 1 0 0-5',
      'M8 1.5v1.5',
      'M8 13v1.5',
      'M1.5 8H3',
      'M13 8h1.5',
      'M3.4 3.4l1 1',
      'M11.6 11.6l1 1',
      'M3.4 12.6l1-1',
      'M11.6 4.4l1-1',
    ],
  },
  { scheme: 'dark', label: 'Dark', glyph: ['M13 9.5A5.5 5.5 0 1 1 6.5 3a4.5 4.5 0 0 0 6.5 6.5z'] },
];

/** The styles of the switch, every length and color from `stylex.env`, as those of the editor. */
const styles = stylex.create({
  // The switch is a row of three glyphs sunk into a well of the ground, the lowest level, the chosen one raised out of it, so that it stands out in either scheme.
  options: {
    display: 'flex',
    gap: 2,
    padding: 2,
    borderRadius: stylex.env.space.one,
    backgroundColor: stylex.env.color.ground,
  },
  // A scheme is a glyph, named by its label, quiet until the pointer is over it, with a ring of the accent under the keyboard's focus.
  option: {
    display: 'grid',
    placeItems: 'center',
    padding: stylex.env.space.half,
    borderWidth: 0,
    borderRadius: stylex.env.space.half,
    backgroundColor: 'transparent',
    color: {
      default: stylex.env.color.mutedText,
      ':hover': stylex.env.color.text,
    },
    cursor: 'pointer',
    outlineColor: stylex.env.color.accent,
    outlineOffset: 2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  // The chosen scheme: raised out of the well with a shadow, in the accent, so that it is told apart by more than its color.
  chosen: {
    backgroundColor: stylex.env.color.raised,
    boxShadow: '0 1px 3px color-mix(in oklch, black 25%, transparent)',
    color: {
      default: stylex.env.color.accent,
      ':hover': stylex.env.color.accent,
    },
  },
  glyph: {
    fill: 'none',
    stroke: 'currentColor',
    strokeLinecap: 'round',
    strokeLinejoin: 'round',
    strokeWidth: 1.5,
  },
  // The status is read aloud and not seen, as the switch has no room for a sentence beside it.
  status: {
    position: 'absolute',
    width: 1,
    height: 1,
    margin: 0,
    overflow: 'hidden',
    clipPath: 'inset(50%)',
    whiteSpace: 'nowrap',
  },
});

/**
 * The switch of the color scheme without the Layers it provides itself, for a test that provides its own. It starts by reading the scheme the browser keeps, which the server never knows, so that a document prerendered with no choice shows none until the browser has said; a choice made before the reading is not undone by it. A chosen scheme is set on the root of the document as `data-scheme`, which `src/Styles.css` turns into the `color-scheme` every color follows, and kept by the browser for the next visit. A scheme the browser keeps that the switch does not offer, as from a later editor, is the scheme of the system.
 */
export const SchemeNoDeps = SchemeDef.make({
  init: ($) => $.set({ chosen: null, forgotten: false }).run(ReadScheme.make()),
  update: {
    ClickedScheme: ($, { scheme }) =>
      $.evolve({ chosen: scheme }).run(WriteScheme.make({ scheme })),
    SucceededReadScheme: ($, { stored }) =>
      $.model.chosen !== null
        ? $.model
        : $.evolve({ chosen: Schema.is(SchemeChoice)(stored) ? stored : 'system' }),
    FailedReadScheme: ($) => $.evolve({ chosen: (chosen) => chosen ?? 'system', forgotten: true }),
    SucceededWriteScheme: ($) => $.evolve({ forgotten: false }),
    FailedWriteScheme: ($) => $.evolve({ forgotten: true }),
  },
  // The schemes as toggle buttons in a named group, each a glyph named by its label, which its title shows under the pointer, the chosen one pressed, with a status that says when the browser keeps no choice.
  view: (h, model) =>
    styled(h.div.attrs({ role: 'group', 'aria-label': 'Color scheme' }), styles.options).children(
      schemes.map(({ scheme, label, glyph }) =>
        styled(
          Toggle(h, {
            element: h.button.key(scheme).attrs({ 'aria-label': label, title: label }),
            props: { pressed: model.chosen === scheme },
            onToggle: () => SchemeMessage.ClickedScheme({ scheme }),
          }),
          styles.option,
          model.chosen === scheme && styles.chosen,
        ).children(
          styled(
            h.svg.attrs({
              viewBox: '0 0 16 16',
              width: '16',
              height: '16',
              'aria-hidden': 'true',
            }),
            styles.glyph,
          ).children(glyph.map((path, index) => h.path.key(`${index}`).attr('d', path))),
        ),
      ),
      styled(h.p.attr('role', 'status'), styles.status).children(
        model.forgotten
          ? 'The browser keeps no choice here, so this one lasts until the page is left.'
          : '',
      ),
    ),
  // The chosen scheme on the root of the document, once it is known; until then the root keeps what the inline script of `index.html` set.
  head: ({ model }) =>
    model.chosen === null ? [] : [HtmlHead.htmlData('data-scheme', model.chosen)],
});

/** The switch of the color scheme with what it provides itself: the Commands that read and keep the choice, over the local storage of the browser. */
export const Scheme = SchemeNoDeps.pipe(
  Component.provide(
    Layer.mergeAll(ReadScheme.layer, WriteScheme.layer).pipe(Layer.provide(localStorage)),
  ),
);

import * as stylex from '@stylexjs/stylex';
import { Effect, Layer, Schema } from 'effect';
import * as KeyValueStore from 'effect/persistence/KeyValueStore';
import { Command, Component, UiSchema } from 'effect/ui';
import { Html, HtmlCommand, HtmlHead } from 'effect/ui/html';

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
  /** A scheme was chosen by its item. */
  ClickedScheme: { scheme: SchemeChoice },
  /** An arrow key was pressed on an item of the switch, which moves focus to the item of an index, going round. */
  PressedSchemeKey: { index: Schema.Int },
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

/** A schema of what the switch of the color scheme tells the editor it lies in. */
export const SchemeEvents = UiSchema.TaggedEnum({
  /** A scheme was chosen, which closes the menu the switch lies in. */
  ChoseScheme: {},
});

/** The switch of the color scheme, as a component of its own: it keeps the choice in the browser and sets it on the document, apart from the design the editor holds. */
export const SchemeDef = Html.component({
  name: 'Scheme',
  model: SchemeModel,
  message: SchemeMessage,
  events: SchemeEvents,
});

/** An item of the switch, by its index, which the arrow keys move focus to. */
const schemeItem = (index: number) => Html.ref(`scheme:${index}`, 'button');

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
export const schemes: ReadonlyArray<{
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

/** The tick beside the chosen scheme, drawn on a square of sixteen. */
const tick = ['M3 8.5l3 3 7-7'];

/** The styles of the switch, every length and color from `stylex.env`, as those of the editor. */
const styles = stylex.create({
  // The switch is a group of the menu it lies in, under a quiet label, as a group of the palette is labelled.
  options: {
    display: 'grid',
    paddingBlockStart: stylex.env.space.half,
    borderBlockStartColor: `color-mix(in oklch, ${stylex.env.color.border} 35%, transparent)`,
    borderBlockStartStyle: 'solid',
    borderBlockStartWidth: 1,
    marginBlockStart: stylex.env.space.half,
  },
  label: {
    paddingBlock: stylex.env.space.half,
    paddingInline: stylex.env.space.one,
    color: stylex.env.color.mutedText,
    fontFamily: stylex.env.font.mono,
    fontSize: `calc(${stylex.env.fontSize.small} * 0.9)`,
    fontWeight: 500,
    letterSpacing: '0.08em',
    textTransform: 'uppercase',
  },
  // A scheme is an item of the menu: the tick where it is chosen, its glyph and its label, washed under the pointer and the keyboard's focus, with a ring of the accent under the keyboard's focus.
  option: {
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.one,
    minHeight: 32,
    paddingBlock: 0,
    paddingInline: stylex.env.space.one,
    borderWidth: 0,
    borderRadius: stylex.env.space.half,
    backgroundColor: {
      default: 'transparent',
      ':hover': stylex.env.color.wash,
      ':focus-visible': stylex.env.color.wash,
    },
    color: stylex.env.color.text,
    fontFamily: 'inherit',
    fontSize: 'inherit',
    textAlign: 'start',
    cursor: 'pointer',
    outlineColor: stylex.env.color.accent,
    outlineOffset: -2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  glyph: {
    flexShrink: 0,
    fill: 'none',
    stroke: 'currentColor',
    strokeLinecap: 'round',
    strokeLinejoin: 'round',
    strokeWidth: 1.5,
  },
  // The tick of the chosen scheme, in the accent; its place is kept by the others, so that the labels line up.
  tick: {
    color: stylex.env.color.accent,
  },
  untick: {
    visibility: 'hidden',
  },
  muted: {
    color: stylex.env.color.mutedText,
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
      $.evolve({ chosen: scheme })
        .run(WriteScheme.make({ scheme }))
        .emit(SchemeEvents.ChoseScheme()),
    PressedSchemeKey: ($, { index }) =>
      $.run(HtmlCommand.Focus.make({ ref: schemeItem(index) }).pipe(Command.asNoop)),
    SucceededReadScheme: ($, { stored }) =>
      $.model.chosen !== null
        ? $.model
        : $.evolve({ chosen: Schema.is(SchemeChoice)(stored) ? stored : 'system' }),
    FailedReadScheme: ($) => $.evolve({ chosen: (chosen) => chosen ?? 'system', forgotten: true }),
    SucceededWriteScheme: ($) => $.evolve({ forgotten: false }),
    FailedWriteScheme: ($) => $.evolve({ forgotten: true }),
  },
  // The schemes as the radio items of a group of a menu, labelled Theme, each its tick where it is chosen, its glyph and its label, moved between by the arrow keys, with a status that says when the browser keeps no choice.
  view: (h, model) =>
    styled(h.div.attrs({ role: 'group', 'aria-label': 'Theme' }), styles.options).children(
      styled(h.span.attr('aria-hidden', 'true'), styles.label).children('Theme'),
      schemes.map(({ scheme, label, glyph }, index) =>
        styled(
          h.button
            .key(scheme)
            .ref(schemeItem(index))
            .attrs({
              type: 'button',
              role: 'menuitemradio',
              'aria-checked': model.chosen === scheme ? 'true' : 'false',
            })
            .on('click', SchemeMessage.ClickedScheme({ scheme }))
            .on(
              'keydown',
              ({ key }) =>
                key === 'ArrowDown' || key === 'ArrowUp'
                  ? SchemeMessage.PressedSchemeKey({
                      index:
                        (index + (key === 'ArrowDown' ? 1 : -1) + schemes.length) % schemes.length,
                    })
                  : undefined,
              { preventDefault: true },
            ),
          styles.option,
        ).children(
          [
            { paths: tick, style: model.chosen === scheme ? styles.tick : styles.untick },
            { paths: glyph, style: styles.muted },
          ].map(({ paths, style }, at) =>
            styled(
              h.svg.key(`${at}`).attrs({
                viewBox: '0 0 16 16',
                width: '16',
                height: '16',
                'aria-hidden': 'true',
              }),
              styles.glyph,
              style,
            ).children(paths.map((path, each) => h.path.key(`${each}`).attr('d', path))),
          ),
          h.span.children(label),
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

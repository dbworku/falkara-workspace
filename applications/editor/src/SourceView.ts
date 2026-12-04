import * as stylex from '@stylexjs/stylex';
import { Html } from 'effect/ui/html';
import { Button, Field, Input } from 'effect/ui/kit';

import {
  EditorDef,
  EditorMessage,
  type EditorModel,
  type Origin,
  type Picker,
} from '#src/EditorDefinition';
import * as Glyph from '#src/Glyph';
import * as Marks from '#src/Marks';
import * as Repositories from '#src/Repositories';
import { styled } from '#src/Styled';
import { common, icon, keysOf } from '#src/ViewParts';

/** The search of the picker, which takes focus as the picker opens and as it goes back. */
export const pickerSearch = Html.ref('picker-search', 'input');

/** A row of the picker: a repository, or a design file of a branch of one, by its path. */
export type Row =
  | { readonly _tag: 'Repository'; readonly repository: Repositories.Repository }
  | { readonly _tag: 'File'; readonly path: string };

/** The rows the picker shows, as its search filters them: the repositories, those designs were opened from first, the latest first, then the others, the latest changed first; or the design files of the branch, by their paths; none while they load or after they failed. */
export const rowsOf = (picker: Picker, recent: ReadonlyArray<Origin>): ReadonlyArray<Row> => {
  const query = picker.query.trim().toLowerCase();
  if (picker.view._tag === 'Repositories') {
    if (picker.view.load._tag !== 'Loaded') return [];
    const rank = (repository: Repositories.Repository) => {
      const index = recent.findIndex(
        (origin) =>
          origin.provider === picker.provider &&
          origin.repository === Repositories.fullNameOf(repository),
      );
      return index < 0 ? recent.length : index;
    };
    return [...picker.view.load.repositories]
      .filter((repository) => Repositories.fullNameOf(repository).toLowerCase().includes(query))
      .sort((a, b) => rank(a) - rank(b) || b.changed.localeCompare(a.changed))
      .map((repository) => ({ _tag: 'Repository', repository }));
  }
  if (picker.view.load._tag !== 'Loaded') return [];
  return picker.view.load.paths
    .filter((path) => path.toLowerCase().includes(query))
    .map((path) => ({ _tag: 'File', path }));
};

/** When a repository last changed, as a person reads a date, in the time of the editor's own zone of no place, so that the server and the browser write it alike. */
const changedOf = (instant: string) =>
  `Changed ${new Intl.DateTimeFormat('en-GB', { day: 'numeric', month: 'short', year: 'numeric', timeZone: 'UTC' }).format(new Date(instant))}`;

/** The styles of the sources and the picker. Every length and color comes from `stylex.env`, save the lengths of the layout of the start screen itself. */
const styles = stylex.create({
  // The bar of the sources: one solid bar of the quiet color of the track of the slider of the mode, its corners rounded as the slider's, of segments of equal widths, three buttons rather than a choice, so that nothing in it rests raised or chosen; the quietest thing on the start screen.
  sourcesBar: {
    position: 'relative',
    display: 'flex',
    alignItems: 'stretch',
    boxSizing: 'border-box',
    borderRadius: 16,
    backgroundColor: stylex.env.color.track,
    boxShadow: `inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 22%, transparent)`,
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.body,
  },
  barAt: (width: string, height: string) => ({ width, height }),
  // A segment of the bar, all of it the target of its button: its glyph, its words and what follows them centred together, quiet at rest; under the pointer the film of ink and its words and glyph in full ink, and pressed a deeper film; under the keyboard's focus on its button the ring of ink inside it, following the rounded corners of the bar at its ends. Nothing slides.
  segment: {
    position: 'relative',
    display: 'flex',
    flexBasis: 0,
    flexGrow: 1,
    alignItems: 'center',
    justifyContent: 'center',
    gap: 6,
    minWidth: 0,
    paddingInline: 12,
    borderRadius: { default: 0, ':first-child': '16px 0 0 16px', ':last-child': '0 16px 16px 0' },
    backgroundColor: {
      default: 'transparent',
      ':hover': `color-mix(in oklch, ${stylex.env.color.text} 7%, transparent)`,
      ':active': `color-mix(in oklch, ${stylex.env.color.text} 13%, transparent)`,
    },
    color: { default: stylex.env.color.mutedText, ':hover': stylex.env.color.text },
    outlineColor: stylex.env.color.accent,
    outlineOffset: -3,
    outlineStyle: { default: 'none', ':has(> button:first-of-type:focus-visible)': 'solid' },
    outlineWidth: 2,
    transitionDuration: { default: '120ms', '@media (prefers-reduced-motion: reduce)': '0s' },
    transitionProperty: 'background-color, color',
  },
  // A segment whose buttons are disabled: faded, with no film under the pointer, its words never rising to ink.
  segmentDisabled: {
    backgroundColor: { default: 'transparent', ':hover': 'transparent', ':active': 'transparent' },
    color: { default: stylex.env.color.mutedText, ':hover': stylex.env.color.mutedText },
    cursor: 'not-allowed',
    opacity: 0.5,
  },
  // A hairline between two segments, stopping short of the top and the bottom of the bar.
  divider: {
    flexShrink: 0,
    width: 1,
    marginBlock: 12,
    backgroundColor: `color-mix(in oklch, ${stylex.env.color.border} 35%, transparent)`,
  },
  // The button of a segment: its glyph 8 pixels before its words and its key 8 pixels after them, the words in the sans at weight 500; the whole segment is its target, as its outline of no paint covers the segment.
  action: {
    display: 'inline-flex',
    alignItems: 'center',
    gap: 8,
    minWidth: 0,
    padding: 0,
    borderWidth: 0,
    backgroundColor: 'transparent',
    color: 'inherit',
    cursor: { default: 'pointer', ':disabled': 'not-allowed' },
    font: 'inherit',
    fontWeight: 500,
    outline: 'none',
    whiteSpace: 'nowrap',
    '::before': {
      content: '""',
      position: 'absolute',
      inset: 0,
      borderRadius: 'inherit',
    },
  },
  // The words of an action, cut where the segment is too narrow, which the segment never grows for.
  words: {
    overflow: 'hidden',
    textOverflow: 'ellipsis',
  },
  // The small chevron of a connected segment after its account, quiet, which opens its menu, over the target of the segment.
  chevron: {
    position: 'relative',
    zIndex: 1,
    display: 'inline-flex',
    alignItems: 'center',
    justifyContent: 'center',
    minWidth: 24,
    minHeight: 32,
    padding: 0,
    borderWidth: 0,
    borderRadius: stylex.env.space.half,
    backgroundColor: 'transparent',
    color: stylex.env.color.mutedText,
    cursor: { default: 'pointer', ':disabled': 'not-allowed' },
    outlineColor: stylex.env.color.accent,
    outlineOffset: 0,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  // A key 8 pixels after the words of its action.
  keyAfter: {
    marginInlineStart: 0,
  },
  chevronGlyph: {
    width: 12,
    height: 12,
    transform: 'rotate(90deg)',
  },
  // The mark of a provider, filled in the color of the text around it.
  mark: {
    flexShrink: 0,
    width: 16,
    height: 16,
    fill: 'currentColor',
  },
  // The name of a connected account, quiet in the mono at a smaller size, its x-height that of the sans beside it, with no tracking of its own, so that it looks no larger than the words around it.
  account: {
    color: stylex.env.color.mutedText,
    fontFamily: stylex.env.font.mono,
    fontSizeAdjust: 'ex-height 0.52',
    fontWeight: 400,
    letterSpacing: 0,
  },
  // A key, drawn as a key: a solid fill a small step off the ground, so that no dot of the grid shows through it, a hairline and a lower edge, in the mono.
  keycap: {
    backgroundColor: stylex.env.color.track,
    paddingInline: stylex.env.space.half,
    borderRadius: stylex.env.space.half,
    boxShadow: `inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 35%, transparent), inset 0 -1px 0 color-mix(in oklch, ${stylex.env.color.border} 60%, transparent)`,
    color: stylex.env.color.mutedText,
    fontFamily: stylex.env.font.mono,
    fontSize: stylex.env.fontSize.small,
    fontVariantNumeric: 'tabular-nums',
  },
  // The menu of a connected source, under its chevron.
  menu: {
    position: 'absolute',
    insetBlockStart: 'calc(100% + 4px)',
    insetInlineEnd: 0,
  },
  menuItem: {
    display: 'flex',
    alignItems: 'center',
    minHeight: 32,
    paddingInline: stylex.env.space.one,
    borderWidth: 0,
    borderRadius: stylex.env.space.half,
    backgroundColor: {
      default: 'transparent',
      ':hover': stylex.env.color.wash,
      ':focus-visible': stylex.env.color.wash,
    },
    color: stylex.env.color.text,
    cursor: 'pointer',
    font: 'inherit',
    textAlign: 'start',
    outline: 'none',
  },
  // The picker, as the other dialogs of the editor are drawn.
  dialog: {
    width: 'min(40rem, calc(100vw - 2rem))',
    maxHeight: 'calc(100vh - 4rem)',
    padding: 0,
    borderWidth: 0,
    borderRadius: stylex.env.space.oneAndHalf,
    backgroundColor: stylex.env.color.raised,
    boxShadow: `inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 40%, transparent), 0 24px 64px color-mix(in oklch, black 35%, transparent)`,
    color: stylex.env.color.text,
    '::backdrop': {
      backgroundColor: 'color-mix(in oklch, black 40%, transparent)',
    },
  },
  head: {
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.one,
    paddingBlock: stylex.env.space.oneAndHalf,
    paddingInline: stylex.env.space.two,
  },
  // The repository of the design files, in the mono, and its branch chooser beside it.
  where: {
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.one,
    minWidth: 0,
    paddingInline: stylex.env.space.two,
    paddingBlockEnd: stylex.env.space.one,
  },
  mono: {
    fontFamily: stylex.env.font.mono,
    fontVariantNumeric: 'tabular-nums',
  },
  branch: {
    minHeight: 32,
    paddingInline: stylex.env.space.one,
    borderWidth: 0,
    borderRadius: stylex.env.space.half,
    backgroundColor: stylex.env.color.wash,
    color: stylex.env.color.text,
    fontFamily: stylex.env.font.mono,
    fontSize: stylex.env.fontSize.small,
    outlineColor: stylex.env.color.accent,
    outlineOffset: 2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  search: {
    paddingInline: stylex.env.space.two,
    paddingBlockEnd: stylex.env.space.one,
  },
  // The rows, one stop of the order of focus, which the arrows move through.
  list: {
    display: 'grid',
    alignContent: 'start',
    gap: 2,
    minHeight: 220,
    maxHeight: 'min(24rem, calc(100vh - 16rem))',
    overflowY: 'auto',
    paddingInline: stylex.env.space.one,
    paddingBlockEnd: stylex.env.space.two,
    outlineColor: stylex.env.color.accent,
    outlineOffset: -2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  // A row: its name in the mono and what is said of it in quieter text, the film of ink where the keyboard is on it or the pointer over it.
  row: {
    display: 'flex',
    alignItems: 'baseline',
    justifyContent: 'space-between',
    gap: stylex.env.space.two,
    minHeight: 36,
    paddingBlock: stylex.env.space.half,
    paddingInline: stylex.env.space.one,
    borderRadius: stylex.env.space.half,
    backgroundColor: {
      default: 'transparent',
      ':hover': `color-mix(in oklch, ${stylex.env.color.accent} 6%, transparent)`,
    },
    cursor: 'pointer',
  },
  rowActive: {
    backgroundColor: {
      default: stylex.env.color.tint,
      ':hover': stylex.env.color.tint,
    },
  },
  folder: {
    color: stylex.env.color.mutedText,
  },
  quiet: {
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
    whiteSpace: 'nowrap',
  },
  // A row while it loads: a quiet bar in place of its text.
  placeholder: {
    display: 'flex',
    alignItems: 'center',
    minHeight: 36,
    paddingInline: stylex.env.space.one,
  },
  bar: (width: number) => ({
    width: `${width}%`,
    height: 10,
    borderRadius: 5,
    backgroundColor: `color-mix(in oklch, ${stylex.env.color.text} 10%, transparent)`,
  }),
  // What the picker says where it has no rows, and what it offers.
  said: {
    display: 'grid',
    justifyItems: 'start',
    gap: stylex.env.space.one,
    paddingInline: stylex.env.space.one,
    paddingBlock: stylex.env.space.one,
  },
  saying: {
    margin: 0,
  },
  // The repository a design file was opened from, before its name in the header of the inspector.
  origin: {
    display: 'inline-flex',
    alignItems: 'center',
    gap: stylex.env.space.half,
    minWidth: 0,
    color: stylex.env.color.mutedText,
    fontFamily: stylex.env.font.mono,
    fontSize: stylex.env.fontSize.small,
  },
});

/** The mark of a provider, as its owner publishes it, hidden from assistive technology as its name is said beside it. */
export const mark = EditorDef.fragment((h, provider: Repositories.Provider) =>
  styled(h.svg.attrs({ viewBox: '0 0 16 16', 'aria-hidden': 'true' }), styles.mark).children(
    provider === 'github'
      ? h.path.attr('d', Marks.github)
      : h.path.attrs({ d: Marks.gitlab, 'fill-rule': 'evenodd', 'clip-rule': 'evenodd' }),
  ),
);

/** The repository a design file was opened from, the mark of its provider and its full name, for the header of the inspector. */
export const origin = EditorDef.fragment((h, from: Origin) =>
  styled(
    h.span.attrs({
      title: `Opened from ${from.repository} on ${Repositories.titleOf(from.provider)}`,
    }),
    styles.origin,
  ).children(
    mark(h, from.provider),
    styled(h.span, common.cut).children(from.repository),
    styled(h.span, common.unseen).children(`on ${Repositories.titleOf(from.provider)}`),
  ),
);

/**
 * A key, drawn as a key, for the eye alone, as the control it belongs to names its key itself.
 *
 * @param key The key, as it is written on it.
 * @param title What the key does, for the pointer, where no word beside it says it.
 * @param afterWord Whether the key follows the word of its control, 6 pixels after it rather than the 8 of the gap of the control.
 */
export const keycap = EditorDef.fragment((h, key: string, title?: string, afterWord?: boolean) =>
  styled(
    h.kbd.attrs({ 'aria-hidden': 'true', title }),
    styles.keycap,
    afterWord === true && styles.keyAfter,
  ).children(key),
);

/** Whether the segments of the providers in the bar of the start screen take a press: not yet, as no provider is registered beyond the mocks, so that GitHub and GitLab show there, disabled, their titles saying so. The menu of the file still offers them. */
const providersOpen = false;

/** What connecting to a provider asks for, said in the title of its source and while its sign-in is open, never as a line of its own. */
const asked = 'Read access to the repositories you choose.';

/** How much the labels of the bar of the sources say, by the room the window gives it: their words in full, as Open file and Connect GitHub; their words shortened, as File and GitHub; or their glyphs alone, their names their titles. */
export type Labels = 'full' | 'short' | 'glyphs';

/** About how wide a character of the mono of an account is at the size of body text, set to the x-height of the sans, and how much of a connected segment its mark, its name, its chevron and their spaces take beside the account, in CSS pixels, by which an account is cut to the room its segment leaves. */
const accountRoom = { character: 9, full: 132, short: 80 };

/**
 * A name cut in its middle to a count of characters, its start and its end kept about an ellipsis, so that two names alike at their start still tell apart.
 *
 * @param name The name.
 * @param most The most characters it may take, the ellipsis among them.
 */
export const middleOf = (name: string, most: number): string => {
  if (name.length <= most) return name;
  const kept = Math.max(most - 1, 2);
  const start = Math.ceil(kept / 2);
  return `${name.slice(0, start)}…${name.slice(name.length - (kept - start))}`;
};

/**
 * The bar of the sources a design is opened from, under the row of the start screen, named Open an existing design for assistive technology alone: one solid bar of segments of equal widths, three buttons rather than a choice, divided by hairlines. Open file, which opens the picker of the browser, with its key; and each provider offered, Connect GitHub and Connect GitLab, which connects by its sign-in, showing the work going on and Connecting… while its window is open, the others still usable; once connected, its mark, its name and the account in the mono, cut in its middle where the segment is too narrow for it, and a small chevron to its menu, Choose a design… and Disconnect, the segment opening the picker. What connecting asks for is the title of each provider. A narrower window shortens the words and then shows the glyphs alone; the bar never grows, never wraps and never scrolls.
 *
 * @param width The width of the bar, in CSS pixels, which its segments share.
 * @param height The height of the bar, in CSS pixels.
 * @param labels How much the labels say.
 */
export const sources = EditorDef.fragment(
  (h, model: EditorModel, width: number, height: number, labels: Labels) => {
    const segmentWidth = width / (model.sources.length + 1);
    const segments = [
      styled(h.div.key('file'), styles.segment).children(
        styled(
          Button(h, { element: h.button.key('file'), onPress: EditorMessage.ClickedOpen() }).attrs({
            'aria-label': 'Open file',
            'aria-keyshortcuts': 'Meta+O Control+O',
            title: `Open a design file (${keysOf.open})`,
          }),
          styles.action,
        ).children(
          icon(h, Glyph.controls.document),
          labels === 'glyphs'
            ? []
            : [styled(h.span, styles.words).children(labels === 'full' ? 'Open file' : 'File')],
          labels === 'full' ? [keycap(h, keysOf.open, undefined, true)] : [],
        ),
      ),
      ...model.sources.map((provider) => {
        const title = Repositories.titleOf(provider);
        const account = model.connections.find((connection) => connection.provider === provider);
        const signingIn = model.signingIn === provider;
        return styled(
          h.div.key(provider),
          styles.segment,
          !providersOpen && styles.segmentDisabled,
        ).children(
          ...(account === undefined
            ? [
                styled(
                  Button(h, {
                    element: h.button.key('source'),
                    onPress: EditorMessage.ClickedSource({ provider }),
                    props: { disabled: !providersOpen },
                  }).attrs({
                    'aria-label': signingIn ? `Connecting to ${title}…` : `Connect ${title}`,
                    'aria-busy': signingIn ? 'true' : undefined,
                    title: !providersOpen
                      ? `${title} is not available yet`
                      : signingIn
                        ? `Connecting to ${title}… ${asked}`
                        : `Connect ${title} to open a design from it. ${asked}`,
                  }),
                  styles.action,
                ).children(
                  signingIn
                    ? styled(h.span.attr('aria-hidden', 'true'), common.spinner)
                    : mark(h, provider),
                  labels === 'glyphs'
                    ? []
                    : [
                        styled(h.span, styles.words).children(
                          signingIn
                            ? 'Connecting…'
                            : labels === 'full'
                              ? `Connect ${title}`
                              : title,
                        ),
                      ],
                ),
              ]
            : [
                styled(
                  Button(h, {
                    element: h.button.key('source'),
                    onPress: EditorMessage.ClickedSource({ provider }),
                    props: { disabled: !providersOpen },
                  }).attrs({
                    'aria-label': `${account.account} on ${title}`,
                    title: !providersOpen
                      ? `${title} is not available yet`
                      : `Choose a design from ${account.account} on ${title}`,
                  }),
                  styles.action,
                ).children(
                  mark(h, provider),
                  labels === 'full' ? [styled(h.span, styles.words).children(title)] : [],
                  labels === 'glyphs'
                    ? []
                    : [
                        styled(h.span, styles.account).children(
                          middleOf(
                            account.account,
                            Math.floor(
                              (segmentWidth -
                                (labels === 'full' ? accountRoom.full : accountRoom.short)) /
                                accountRoom.character,
                            ),
                          ),
                        ),
                      ],
                ),
                styled(
                  Button(h, {
                    element: h.button.key('menu'),
                    onPress: EditorMessage.ToggledSourceMenu({ provider }),
                    props: { disabled: !providersOpen },
                  }).attrs({
                    'aria-label': `Menu of ${title}`,
                    'aria-haspopup': 'menu',
                    'aria-expanded': model.sourceMenu === provider ? 'true' : 'false',
                  }),
                  styles.chevron,
                ).children(icon(h, Glyph.controls.chevron, styles.chevronGlyph)),
                ...(model.sourceMenu === provider
                  ? [
                      styled(
                        h.div.attrs({ role: 'menu', 'aria-label': title }),
                        common.menu,
                        styles.menu,
                      ).children(
                        styled(
                          h.button
                            .key('choose')
                            .attrs({ type: 'button', role: 'menuitem' })
                            .on(
                              'click',
                              EditorMessage.ChoseSourceItem({ provider, item: 'choose' }),
                            ),
                          styles.menuItem,
                        ).children('Choose a design…'),
                        styled(
                          h.button
                            .key('disconnect')
                            .attrs({ type: 'button', role: 'menuitem' })
                            .on(
                              'click',
                              EditorMessage.ChoseSourceItem({ provider, item: 'disconnect' }),
                            ),
                          styles.menuItem,
                        ).children('Disconnect'),
                      ),
                    ]
                  : []),
              ]),
        );
      }),
    ];
    return styled(
      h.div.attrs({ role: 'group', 'aria-label': 'Open an existing design' }),
      styles.sourcesBar,
      styles.barAt(`${width}px`, `${height}px`),
    ).children(
      segments.flatMap((segment, index) =>
        index === 0
          ? [segment]
          : [
              styled(h.span.key(`divider:${index}`).attr('aria-hidden', 'true'), styles.divider),
              segment,
            ],
      ),
    );
  },
);

/** The keys of the rows of the picker, heard in its search and on its list. */
const pickerKeys = ({ key }: { readonly key: string }) =>
  key === 'ArrowDown' || key === 'ArrowUp' || key === 'Home' || key === 'End' || key === 'Enter'
    ? EditorMessage.PressedPickerKey({ key })
    : key === 'Escape'
      ? EditorMessage.PressedPickerEscape()
      : undefined;

/** The id of a row of the picker, which the list names as the one the keyboard is on. */
const rowId = (index: number) => `picker-row-${index}`;

/**
 * The picker of a design from a repository of a provider, a dialog as the other dialogs of the editor are, titled by the provider: its search, focused as it opens, filtering as the person writes; then the repositories, those designs were opened from first, each its owner and name in the mono and when it last changed; or, once one is chosen, beside its name the chooser of its branch, on its default branch at first, and its design files alone, each its path in the mono, the folder quiet and the name in ink, with the back control. Loading shows quiet rows in place of the rows, a repository with no design file says so and offers the back control, and a failure says what failed and offers Retry. The arrows, Home and End move through the rows, Enter chooses, and Escape goes back one level and then closes; the list is one stop of the order of focus.
 */
export const picker = EditorDef.fragment((h, model: EditorModel) => {
  const open = model.picker;
  const provider = open?.provider ?? 'github';
  const rows = open === null ? [] : rowsOf(open, model.recent);
  const view = open?.view;
  const load = view?.load;
  return styled(
    h.dialog
      .key('picker')
      .attrs({ 'aria-label': `Open from ${Repositories.titleOf(provider)}` })
      .modal(open !== null),
    styles.dialog,
  )
    .on('cancel', EditorMessage.PressedPickerEscape(), { preventDefault: true })
    .children(
      ...(open === null
        ? []
        : [
            styled(h.div, styles.head).children(
              view?._tag === 'Files'
                ? [
                    styled(
                      Button(h, {
                        element: h.button.key('back'),
                        onPress: EditorMessage.PressedPickerBack(),
                      }).attrs({ 'aria-label': 'Back to the repositories', title: 'Back (Esc)' }),
                      common.button,
                      common.square,
                      common.flat,
                    ).children(icon(h, Glyph.controls.back)),
                  ]
                : [],
              styled(h.h2, common.title).children(`Open from ${Repositories.titleOf(provider)}`),
              styled(h.span, common.pushEnd),
              styled(
                Button(h, {
                  element: h.button.key('close'),
                  onPress: EditorMessage.ClosedPicker(),
                }).attrs({ 'aria-label': 'Close', title: 'Close' }),
                common.button,
                common.square,
                common.flat,
              ).children(icon(h, Glyph.controls.clear)),
            ),
            ...(view?._tag === 'Files'
              ? [
                  styled(h.div, styles.where).children(
                    mark(h, provider),
                    styled(h.span, styles.mono, common.cut).children(
                      Repositories.fullNameOf(view.repository),
                    ),
                    styled(
                      h.select
                        .key('branch')
                        .attrs({ 'aria-label': 'Branch' })
                        .on('change', ({ value }) => EditorMessage.ChoseBranch({ branch: value })),
                      styles.branch,
                    ).children(
                      view.branches.map((branch) =>
                        h.option
                          .key(branch)
                          .attrs({
                            value: branch,
                            selected: branch === view.branch ? '' : undefined,
                          })
                          .children(branch),
                      ),
                    ),
                  ),
                ]
              : []),
            Field(h, {
              key: 'picker-search',
              view: (field) =>
                styled(field.root(h.div), styles.search).children(
                  styled(field.label(h.label), common.unseen).children('Search'),
                  styled(
                    Input(h, {
                      element: field.control(
                        h.input
                          .ref(pickerSearch)
                          .attrs({
                            type: 'search',
                            placeholder:
                              view?._tag === 'Files'
                                ? 'Search design files'
                                : 'Search repositories',
                            'aria-controls': 'picker-rows',
                            'aria-activedescendant':
                              rows.length === 0 ? undefined : rowId(open.active),
                          })
                          .on('keydown', pickerKeys, { preventDefault: true }),
                      ),
                      props: { value: open.query },
                      onUpdate: ({ value }) => EditorMessage.UpdatedPickerQuery({ query: value }),
                    }),
                    common.control,
                  ),
                ),
            }),
            ...(load?._tag === 'Loading'
              ? [
                  styled(
                    h.div.key('loading').attrs({ role: 'status', 'aria-label': 'Loading' }),
                    styles.list,
                  ).children(
                    [62, 48, 70, 40, 56].map((width, index) =>
                      styled(
                        h.div.key(`bar:${index}`).attr('aria-hidden', 'true'),
                        styles.placeholder,
                      ).children(styled(h.span, styles.bar(width))),
                    ),
                  ),
                ]
              : load?._tag === 'Failed'
                ? [
                    styled(h.div.key('failed').attr('role', 'alert'), styles.said).children(
                      styled(h.p, styles.saying).children(load.reason),
                      styled(
                        Button(h, {
                          element: h.button.key('retry'),
                          onPress: EditorMessage.RetriedPicker(),
                        }),
                        common.button,
                      ).children('Retry'),
                    ),
                  ]
                : rows.length === 0
                  ? [
                      styled(h.div.key('none'), styles.said).children(
                        styled(h.p, styles.saying).children(
                          open.query.trim() !== ''
                            ? `Nothing matches “${open.query.trim()}”.`
                            : view?._tag === 'Files'
                              ? `${Repositories.fullNameOf(view.repository)} holds no design file on ${view.branch}.`
                              : `${Repositories.titleOf(provider)} shares no repository with the editor.`,
                        ),
                        view?._tag === 'Files'
                          ? [
                              styled(
                                Button(h, {
                                  element: h.button.key('back-none'),
                                  onPress: EditorMessage.PressedPickerBack(),
                                }),
                                common.button,
                              ).children('Back to the repositories'),
                            ]
                          : [],
                      ),
                    ]
                  : [
                      styled(
                        h.div
                          .key('rows')
                          .attrs({
                            id: 'picker-rows',
                            role: 'listbox',
                            tabindex: '0',
                            'aria-label': view?._tag === 'Files' ? 'Design files' : 'Repositories',
                            'aria-activedescendant': rowId(open.active),
                          })
                          .on('keydown', pickerKeys, { preventDefault: true }),
                        styles.list,
                      ).children(
                        rows.map((row, index) =>
                          row._tag === 'Repository'
                            ? styled(
                                h.div
                                  .key(Repositories.fullNameOf(row.repository))
                                  .attrs({
                                    id: rowId(index),
                                    role: 'option',
                                    'aria-selected': index === open.active ? 'true' : 'false',
                                  })
                                  .on(
                                    'click',
                                    EditorMessage.ChoseRepository({
                                      repository: Repositories.fullNameOf(row.repository),
                                    }),
                                  ),
                                styles.row,
                                index === open.active && styles.rowActive,
                              ).children(
                                styled(h.span, styles.mono, common.cut).children(
                                  Repositories.fullNameOf(row.repository),
                                ),
                                styled(h.span, styles.quiet).children(
                                  changedOf(row.repository.changed),
                                ),
                              )
                            : styled(
                                h.div
                                  .key(row.path)
                                  .attrs({
                                    id: rowId(index),
                                    role: 'option',
                                    'aria-selected': index === open.active ? 'true' : 'false',
                                  })
                                  .on('click', EditorMessage.ChoseSourceFile({ path: row.path })),
                                styles.row,
                                index === open.active && styles.rowActive,
                              ).children(
                                styled(h.span, styles.mono, common.cut).children(
                                  styled(h.span, styles.folder).children(
                                    row.path.slice(0, row.path.lastIndexOf('/') + 1),
                                  ),
                                  row.path.slice(row.path.lastIndexOf('/') + 1),
                                ),
                              ),
                        ),
                      ),
                    ]),
          ]),
    );
});

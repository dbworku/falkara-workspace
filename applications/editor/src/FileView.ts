import { Button } from '@effect/ui-kit';
import * as stylex from '@stylexjs/stylex';
import { Cause, Exit } from 'effect';

import * as Design from '#src/Design';
import { EditorDef, EditorMessage, type EditorModel, isRunOffered } from '#src/EditorDefinition';
import * as Examples from '#src/Examples';
import * as Glyph from '#src/Glyph';
import { menuItems } from '#src/MenuView';
import { Scheme } from '#src/Scheme';
import { styled } from '#src/Styled';
import { common, icon, keysOf } from '#src/ViewParts';

/** The styles of the menu of the design file and of the dialogs. Every length and color comes from `stylex.env`, which the Vite config works out with Falkara Presentation. */
const styles = stylex.create({
  // A dialog over the editor: a raised card in the middle of the window, as tall as its content and no taller than the window, over the editor dimmed.
  dialog: {
    width: 'min(44rem, calc(100vw - 2rem))',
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
  dialogHead: {
    position: 'sticky',
    insetBlockStart: 0,
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.one,
    paddingBlock: stylex.env.space.oneAndHalf,
    paddingInline: stylex.env.space.two,
    backgroundColor: stylex.env.color.raised,
  },
  // The text of the design file in its dialog, as tall as the window leaves under the head of the dialog, on the raised surface of the dialog, where the colors of its syntax are verified.
  dialogCode: {
    maxBlockSize: 'calc(100vh - 12rem)',
    marginBlock: 0,
    marginInline: stylex.env.space.two,
    marginBlockEnd: stylex.env.space.two,
    backgroundColor: stylex.env.color.raised,
    boxShadow: `inset 0 0 0 1px color-mix(in oklch, ${stylex.env.color.border} 35%, transparent)`,
  },
  // A line of the text of the design file, its number in a gutter that is not selected with it.
  codeLine: {
    display: 'block',
  },
  gutter: {
    display: 'inline-block',
    width: '3ch',
    marginInlineEnd: stylex.env.space.two,
    color: stylex.env.color.mutedText,
    textAlign: 'end',
    userSelect: 'none',
  },
  syntaxKey: {
    color: stylex.env.color.text,
    fontWeight: 600,
  },
  syntaxString: {
    color: stylex.env.color.syntaxString,
  },
  syntaxNumber: {
    color: stylex.env.color.syntaxNumber,
  },
  // The sheet of the keys in groups, side by side where the dialog is wide enough.
  sheet: {
    display: 'grid',
    gridTemplateColumns: 'repeat(auto-fit, minmax(18rem, 1fr))',
    gap: stylex.env.space.three,
    paddingBlockEnd: stylex.env.space.three,
    paddingInline: stylex.env.space.two,
  },
  sheetGroup: {
    minWidth: 0,
  },
  sheetList: {
    display: 'grid',
    gridTemplateColumns: 'auto 1fr',
    gap: `${stylex.env.space.half} ${stylex.env.space.oneAndHalf}`,
    marginBlock: stylex.env.space.one,
    fontSize: stylex.env.fontSize.small,
  },
  sheetKeys: {
    whiteSpace: 'nowrap',
  },
  sheetWhat: {
    margin: 0,
  },
  // The menu of the file, fixed under its button, its end at the end of the button, anchored to it by CSS anchor positioning, so that no panel that clips clips it; laid out and unseen while it is closed.
  fileMenu: {
    position: 'fixed',
    insetBlockStart: `calc(anchor(bottom) + ${stylex.env.space.half})`,
    insetInlineEnd: 'anchor(right)',
    zIndex: 5,
  },
  closedMenu: {
    display: 'none',
  },
  // The text of the design file as it is written, every line whole: a line longer than the panel scrolls rather than break within a name or a number, and a file longer than the block scrolls within it.
  json: {
    maxBlockSize: '24rem',
    marginBlock: stylex.env.space.one,
    padding: stylex.env.space.oneAndHalf,
    overflow: 'auto',
    borderRadius: stylex.env.space.one,
    backgroundColor: stylex.env.color.ground,
    fontFamily: 'ui-monospace, monospace',
    fontSize: stylex.env.fontSize.small,
    whiteSpace: 'pre',
    tabSize: 2,
  },
});

/**
 * The menu of the design file: open a file, open an example, each titled by what it computes, save, copy as JSON, view JSON, the canvas cleared, the sheet of the keys, and the theme, the switch of the color scheme, a component of its own whose tick marks the scheme chosen. It lies under its button, at the end of the header of the inspector, or of the chip of the file on the canvas while the inspector is folded, anchored to it by CSS anchor positioning. It is laid out while closed, unseen, so that the switch it holds keeps setting the scheme on the document.
 */
export const fileMenu = EditorDef.fragment((h, model: EditorModel) =>
  styled(
    h.div.attrs({ role: 'menu', 'aria-label': 'File' }),
    common.menu,
    styles.fileMenu,
    !model.fileMenu && styles.closedMenu,
  )
    .style({ positionAnchor: '--file' })
    .on('pointerdown', () => undefined)
    .on('click', () => undefined)
    .on('dblclick', () => undefined)
    .children(
      menuItems(
        h,
        [
          { label: 'Open…', keys: '⌘O', message: EditorMessage.ChoseFileItem({ item: 'open' }) },
          ...Examples.examples.map(({ name, title, description }, index) => ({
            label: title,
            keys: '',
            message: EditorMessage.ChoseExample({ name }),
            description,
            ...(index === 0 ? { heading: 'Open example' } : {}),
          })),
          {
            label: 'Save',
            keys: '⌘S',
            message: EditorMessage.ChoseFileItem({ item: 'save' }),
            divided: true,
          },
          {
            label: 'Copy as JSON',
            keys: '',
            message: EditorMessage.ChoseFileItem({ item: 'copy' }),
          },
          { label: 'View JSON', keys: '', message: EditorMessage.ChoseFileItem({ item: 'json' }) },
          {
            label: 'Clear canvas',
            keys: '',
            message: EditorMessage.ClickedClear(),
            disabled: model.design.boxes.length === 0,
            danger: true,
          },
          {
            label: 'Keyboard shortcuts',
            keys: '?',
            message: EditorMessage.ChoseFileItem({ item: 'shortcuts' }),
          },
        ],
        true,
      ),
      Scheme(h, {
        key: 'scheme',
        props: {},
        onEmit: { ChoseScheme: () => EditorMessage.ChoseTheme() },
      }),
    ),
);

/** The button of the menu of the design file, the anchor the menu lies under. */
export const fileMenuButton = EditorDef.fragment((h, model: EditorModel) =>
  styled(
    Button(h, { element: h.button.key('menu'), onPress: EditorMessage.ClickedFileMenu() })
      .attrs({
        'aria-label': 'File',
        'aria-haspopup': 'menu',
        'aria-expanded': model.fileMenu ? 'true' : 'false',
        title: 'File and theme',
      })
      .style({ anchorName: '--file' }),
    common.button,
    common.square,
    common.flat,
  ).children(icon(h, Glyph.controls.more)),
);

/** The text of a design file as it is written, a line at a time, each token in the color of its kind: a key in the text, a string in its green, a number or a literal in its amber, and the punctuation quieter. */
const highlighted = EditorDef.fragment((h, line: string) =>
  [
    ...line.matchAll(
      /("(?:[^"\\]|\\.)*")(\s*:)?|(-?\d+(?:\.\d+)?(?:[eE][+-]?\d+)?|true|false|null)|([{}[\],:])|(\s+)/g,
    ),
  ].flatMap(([token, string, colon, literal, punctuation], index) =>
    string !== undefined
      ? colon !== undefined
        ? [
            styled(h.span.key(`${index}`), styles.syntaxKey).children(string),
            styled(h.span.key(`${index}:`), common.quiet).children(colon),
          ]
        : [styled(h.span.key(`${index}`), styles.syntaxString).children(string)]
      : literal !== undefined
        ? [styled(h.span.key(`${index}`), styles.syntaxNumber).children(literal)]
        : punctuation !== undefined
          ? [styled(h.span.key(`${index}`), common.quiet).children(punctuation)]
          : [styled(h.span.key(`${index}`), common.keep).children(token)],
  ),
);

/** The dialogs over the editor: the text of the design file, every line numbered and highlighted, with its copy; and the sheet of every key of the editor, by where it works. Each is a modal dialog, which Escape closes, as its button does. */
export const dialogs = EditorDef.fragment((h, model: EditorModel) => {
  const close = styled(
    Button(h, { element: h.button.key('close'), onPress: EditorMessage.ClosedDialog() }).attrs({
      'aria-label': 'Close',
      title: 'Close (Esc)',
    }),
    common.button,
    common.square,
    common.flat,
  ).children(icon(h, Glyph.controls.clear));
  const json = Exit.match(Design.toJson(model.design), {
    onSuccess: (text) => text,
    onFailure: (cause) => Cause.pretty(cause),
  });
  return [
    styled(
      h.dialog
        .key('json')
        .attrs({ 'aria-label': 'Design file as JSON' })
        .modal(model.dialog === 'json'),
      styles.dialog,
    )
      .on('cancel', EditorMessage.ClosedDialog())
      .children(
        styled(h.div, styles.dialogHead).children(
          styled(h.h2, common.title).children('Design file'),
          styled(h.span, common.kind, common.cut).children(model.file?.name ?? 'Untitled design'),
          styled(
            Button(h, { element: h.button.key('copy'), onPress: EditorMessage.ClickedCopy() }),
            common.button,
            common.pushEnd,
          ).children('Copy'),
          close,
        ),
        styled(
          h.pre.attrs({ role: 'group', tabindex: '0', 'aria-label': 'Design file' }),
          styles.json,
          styles.dialogCode,
        ).children(
          json
            .split('\n')
            .map((line, index) =>
              styled(h.span.key(`${index}`), styles.codeLine).children(
                styled(h.span.attr('aria-hidden', 'true'), styles.gutter).children(
                  String(index + 1),
                ),
                highlighted(h, line),
              ),
            ),
        ),
      ),
    styled(
      h.dialog
        .key('shortcuts')
        .attrs({ 'aria-label': 'Keyboard shortcuts' })
        .modal(model.dialog === 'shortcuts'),
      styles.dialog,
    )
      .on('cancel', EditorMessage.ClosedDialog())
      .children(
        styled(h.div, styles.dialogHead).children(
          styled(h.h2, common.title).children('Keyboard shortcuts'),
          styled(h.span, common.pushEnd),
          close,
        ),
        styled(h.div, styles.sheet).children(
          shortcutGroups.map(({ title, rows }) =>
            styled(h.section.key(title), styles.sheetGroup).children(
              styled(h.h3, common.subheading, common.hintText).children(title),
              styled(h.dl, styles.sheetList).children(
                // The keys of the check and of the run only where the canvas offers them.
                rows
                  .filter(
                    ([keys]) =>
                      (keys !== keysOf.check || model.capabilities?.check === true) &&
                      (keys !== keysOf.run || isRunOffered(model)),
                  )
                  .flatMap(([keys, what]) => [
                    styled(h.dt.key(`${keys}:keys`), styles.sheetKeys).children(
                      styled(h.kbd, common.keys).children(keys),
                    ),
                    styled(h.dd.key(`${keys}:what`), styles.sheetWhat).children(what),
                  ]),
              ),
            ),
          ),
        ),
      ),
  ];
});

/** Every key of the editor, by where it works, as the sheet of the keys lists them: the keys and what they do. */
const shortcutGroups: ReadonlyArray<{
  readonly title: string;
  readonly rows: ReadonlyArray<readonly [string, string]>;
}> = [
  {
    title: 'Palette',
    rows: [
      ['/  ⌘K', 'Search the primitives'],
      ['↑ ↓  Home End', 'Move between the groups and the rows'],
      ['← →', 'Fold and unfold a group'],
      ['Enter', 'Place the primitive in the middle of the view'],
      ['A–Z', 'Go to the next primitive of the letter'],
      ['P', 'Pin or unpin the primitive'],
      ['⌘B', 'Fold the palette'],
    ],
  },
  {
    title: 'Canvas',
    rows: [
      [keysOf.run, 'Run the design'],
      [keysOf.check, 'Check the design with Lean'],
      [`${keysOf.undo}  ${keysOf.redo}`, 'Undo and redo'],
      ['⌘C  ⌘V  ⌘D', 'Copy, paste at the pointer, duplicate'],
      ['⌘A', 'Select every box'],
      ['⌫', 'Delete what is selected'],
      ['Tab  ⇧Tab', 'Step through the boxes; with none selected, search to add one'],
      ['↑ ↓ ← →  ⇧', 'Move the selected boxes, by four steps with Shift'],
      ['Enter', 'Go into the ports of a box'],
      ['⇧F10', 'Open the menu of what is selected'],
      ['Esc', 'Close what is open, then clear the selection'],
      ['Space + drag', 'Pan the view'],
      [`${keysOf.zoomIn}  ${keysOf.zoomOut}  ${keysOf.actual}`, 'Zoom in, out, to 100%'],
      [`${keysOf.fit}  ${keysOf.selection}`, 'Fit the view to every box, to the selection'],
    ],
  },
  {
    title: 'Panel',
    rows: [
      ['⌘O', 'Open a design file'],
      ['⌘S', 'Save the design file'],
      ['?', 'Show these shortcuts'],
      ['⇧⌘B', 'Fold the inspector'],
      ['↑ ↓  Home End', 'Move between the rows of the outline'],
      ['← →', 'Fold and unfold the wires of a box'],
      ['Enter', 'Select the row on the canvas'],
      ['F2', 'Rename the box'],
      ['⌫', 'Delete the box or the wire'],
      ['Esc', 'Back to the outline'],
    ],
  },
];

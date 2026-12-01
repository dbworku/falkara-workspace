import { Clipboard } from '@effect/platform-browser';
import { Command } from '@effect/ui';
import { HtmlCommand, HtmlFiles } from '@effect/ui/html';
import { Array, Effect, Exit, Option, Result, Schema } from 'effect';

import { recorded, selecting, withToast } from '#src/Changes';
import * as Design from '#src/Design';
import { EditorDef, EditorMessage, type EditorModel, fitOf, isExpert } from '#src/EditorDefinition';
import { fileItem } from '#src/MenuView';
import * as Typing from '#src/Typing';

/** The Command that writes the text of the design file to the clipboard, and says whether the clipboard took it. It reaches the clipboard through the service of Effect, so that a test gives it one of its own. */
export class CopyDesign extends Command.Service<CopyDesign>()('editor/CopyDesign', {
  args: { json: Schema.String },
  success: EditorMessage,
}) {
  static readonly layer = this.toLayer(
    Effect.gen(function* () {
      const clipboard = yield* Clipboard.Clipboard;
      return ({ json }) =>
        clipboard.writeString(json).pipe(
          Effect.match({
            onSuccess: () => EditorMessage.SucceededCopyDesign({ json }),
            onFailure: () => EditorMessage.FailedCopyDesign({ json }),
          }),
        );
    }),
  );
}

/** The Command that reads a design file the person chose and says whether it holds a design the editor could have made: a text the schema of the design file decodes, whose wires unify and close no loop through no delay, as the editor draws them by whether the checker elaborates the texts of Lean. A diagram of signals, `*.wiring.json`, is one such file. A file read anew interrupts the read before it, so that the last file chosen is the one opened. */
export const OpenDesign = Command.make(
  'editor/OpenDesign',
  { args: { file: Schema.instanceOf(File), expert: Schema.Boolean }, mode: 'switch' },
  ({ file, expert }) =>
    HtmlFiles.readAsText(file).pipe(
      Effect.flatMap(Schema.decodeEffect(Design.DesignJson)),
      Effect.match({
        onFailure: (error) =>
          EditorMessage.RefusedDesign({
            name: file.name,
            reason:
              error._tag === 'FileReadError'
                ? 'The browser could not read the file.'
                : `The file holds no design: ${error.message}`,
          }),
        onSuccess: (design) =>
          Result.match(Typing.solve(design, expert), {
            onSuccess: () => EditorMessage.OpenedDesign({ name: file.name, design }),
            onFailure: (refusal) =>
              EditorMessage.RefusedDesign({
                name: file.name,
                reason: `The wire from ${refusal.wire.from.port} of ${refusal.wire.from.box} into ${refusal.wire.to.port} of ${refusal.wire.to.box} ${refusal._tag === 'Mismatch' ? `does not unify: the output gives ${Typing.format(refusal.from)}, and the input takes ${Typing.format(refusal.to)}.` : 'closes a loop through no delay.'}`,
              }),
          }),
      }),
    ),
);

/** The Command that gives the browser the text of a design to keep as a file of a name, which the browser saves where the person keeps downloads, and says the file keeps the design. */
export const SaveDesign = Command.make(
  'editor/SaveDesign',
  { args: { name: Schema.String, json: Schema.String, design: Design.Design } },
  ({ name, json, design }) =>
    HtmlFiles.download(new File([json], name, { type: 'application/json' })).pipe(
      Effect.as(EditorMessage.SavedDesign({ name, design })),
    ),
);

/** The Command that saves the design as it stands, to the file it was last opened from or saved to, or to `Untitled.design.json` while it has none; a design that has no text, which the editor never makes, saves nothing. */
const saveOf = (model: EditorModel) =>
  Exit.match(Design.toJson(model.design), {
    onFailure: () => Option.none(),
    onSuccess: (json) =>
      Option.some(
        SaveDesign.make({
          name: model.file?.name ?? 'Untitled.design.json',
          json,
          design: model.design,
        }),
      ),
  });

/** The update of the design file: the theme chosen, the menu of the file and its items, a save, a file dropped, picked, opened or refused, the dialogs, and the text of the file copied. */
export const fileUpdate = {
  ChoseTheme: EditorDef.update('ChoseTheme', ($) => $.evolve({ fileMenu: false })),
  // The menu opens with focus on its first item, as a menu of the system does, and closes again by the same button.
  ClickedFileMenu: EditorDef.update('ClickedFileMenu', ($) =>
    $.model.fileMenu
      ? $.evolve({ fileMenu: false })
      : $.evolve({ fileMenu: true, menu: null, zoomMenu: false }).run(
          HtmlCommand.Focus.make({ ref: fileItem(0) }).pipe(Command.asNoop),
        ),
  ),
  // Every item does what its name says, and the menu closes.
  ChoseFileItem: EditorDef.update('ChoseFileItem', ($, { item }) => {
    const closed = { ...$.model, fileMenu: false };
    return item === 'open'
      ? $.set(closed).run(
          HtmlFiles.pick(({ files }) => EditorMessage.PickedDesignFile({ files }), {
            accept: ['.json', 'application/json'],
          }),
        )
      : item === 'save'
        ? Option.match(saveOf($.model), {
            onNone: () => $.set(closed),
            onSome: (save) => $.set(closed).run(save),
          })
        : item === 'copy'
          ? Exit.match(Design.toJson($.model.design), {
              onFailure: () => $.set(closed),
              onSuccess: (json) => $.set(closed).run(CopyDesign.make({ json })),
            })
          : $.set({ ...closed, dialog: item });
  }),
  PressedSave: EditorDef.update('PressedSave', ($) =>
    Option.match(saveOf($.model), { onNone: () => $.model, onSome: (save) => $.run(save) }),
  ),
  // The file keeps the design as it was given to the browser, which has no changes to keep until it changes again.
  SavedDesign: EditorDef.update('SavedDesign', ($, { name, design }) =>
    $.evolve({ file: { name, design }, ...withToast($.model, 'success', `Saved ${name}.`) }),
  ),
  // A file dropped on the window is opened as one chosen in the picker.
  DroppedFiles: EditorDef.update('DroppedFiles', ($, { files }) =>
    Option.match(Array.head(files), {
      onNone: () => $.model,
      onSome: (file) => $.run(OpenDesign.make({ file, expert: isExpert($.model) })),
    }),
  ),
  ClosedDialog: EditorDef.update('ClosedDialog', ($) => $.evolve({ dialog: null })),
  PressedShortcutsKey: EditorDef.update('PressedShortcutsKey', ($) =>
    $.evolve({ dialog: (dialog) => (dialog === 'shortcuts' ? null : 'shortcuts') }),
  ),
  // The text of the design file as it stands goes to the clipboard. A design that has no text, which the editor never makes, copies nothing.
  ClickedCopy: EditorDef.update('ClickedCopy', ($) =>
    Exit.match(Design.toJson($.model.design), {
      onFailure: () => $.model,
      onSuccess: (json) => $.run(CopyDesign.make({ json })),
    }),
  ),
  SucceededCopyDesign: EditorDef.update('SucceededCopyDesign', ($) =>
    $.evolve(withToast($.model, 'success', 'Copied the design file as JSON.')),
  ),
  FailedCopyDesign: EditorDef.update('FailedCopyDesign', ($) =>
    $.evolve(
      withToast(
        $.model,
        'error',
        'Could not copy the design file. Select its text in View JSON instead.',
      ),
    ),
  ),
  // The browser's picker offers JSON files.
  ClickedOpen: EditorDef.update('ClickedOpen', ($) =>
    $.evolve({ fileMenu: false }).run(
      HtmlFiles.pick(({ files }) => EditorMessage.PickedDesignFile({ files }), {
        accept: ['.json', 'application/json'],
      }),
    ),
  ),
  // The file chosen is read; a picker dismissed reads nothing.
  PickedDesignFile: EditorDef.update('PickedDesignFile', ($, { files }) =>
    Option.match(Array.head(files), {
      onNone: () => $.model,
      onSome: (file) => $.run(OpenDesign.make({ file, expert: isExpert($.model) })),
    }),
  ),
  // The design of the file takes the place of the one on the canvas, the view fitted to its boxes but never larger than their own size, or from the origin at its own size while the browser has not given the size of the panel; nothing the person was doing to the design before stays, nor anything said of it. A box placed next is numbered after the highest number the file gives a box, so that no id is given twice.
  OpenedDesign: EditorDef.update('OpenedDesign', ($, { name, design }) =>
    $.evolve({
      ...recorded($.model, null),
      design,
      placed: Math.max(
        0,
        ...design.boxes.map((box) =>
          /^box-[1-9][0-9]*$/.test(box.id) ? Number(box.id.slice('box-'.length)) : 0,
        ),
      ),
      ...selecting(null),
      connecting: null,
      dragging: null,
      drawing: null,
      dragged: false,
      renaming: null,
      view: Option.getOrElse(
        fitOf(
          $.model,
          design,
          design.boxes.map((box) => box.id),
          1,
        ),
        () => ({ x: 0, y: 0, zoom: 1 }),
      ),
      gliding: false,
      panning: null,
      file: { name, design },
      draft: null,
      expanded: [],
      refused: null,
      check: null,
      problem: null,
      ...withToast($.model, 'success', `Opened ${name}.`),
    }),
  ),
  RefusedDesign: EditorDef.update('RefusedDesign', ($, { name, reason }) =>
    $.evolve(withToast($.model, 'error', `Could not open ${name}. ${reason}`)),
  ),
};

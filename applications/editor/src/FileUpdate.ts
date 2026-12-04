import { Clipboard } from '@effect/platform-browser';
import { Array, Effect, Exit, Option, Result, Schema } from 'effect';
import { Command } from 'effect/ui';
import { HtmlCommand, HtmlFiles } from 'effect/ui/html';

import { canvas } from '#src/CanvasView';
import { designOf, opened, recorded, refused, selecting, withToast } from '#src/Changes';
import * as Design from '#src/Design';
import { EditorDef, EditorMessage, type EditorModel, isExpert } from '#src/EditorDefinition';
import * as Examples from '#src/Examples';
import { fileItem } from '#src/MenuView';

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

/** The Command that reads a design file the person chose and says whether it holds a design the editor could have made, by `designOf`. A file read anew interrupts the read before it, so that the last file chosen is the one opened. */
export const OpenDesign = Command.make(
  'editor/OpenDesign',
  { args: { file: Schema.instanceOf(File), expert: Schema.Boolean }, mode: 'switch' },
  ({ file, expert }) =>
    HtmlFiles.readAsText(file).pipe(
      Effect.match({
        onFailure: () =>
          EditorMessage.RefusedDesign({
            name: file.name,
            reason: 'The browser could not read the file.',
          }),
        onSuccess: (text) =>
          Result.match(designOf(text, expert), {
            onSuccess: (design) => EditorMessage.OpenedDesign({ name: file.name, design }),
            onFailure: (reason) => EditorMessage.RefusedDesign({ name: file.name, reason }),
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

/** The change that New design makes: an empty design, untitled and at the origin, in place of the one on the canvas, in one step of the history unless the design was empty already, with nothing the person was doing to it, and the start screen shown again. */
const newDesignOf = (model: EditorModel): EditorModel => ({
  ...model,
  ...(model.design.boxes.length === 0 ? {} : recorded(model, null)),
  design: Design.empty,
  placed: 0,
  ...selecting(null),
  connecting: null,
  dragging: null,
  drawing: null,
  dragged: false,
  renaming: null,
  view: { x: 0, y: 0, zoom: 1 },
  gliding: false,
  panning: null,
  file: null,
  draft: null,
  expanded: [],
  inserted: null,
  refused: null,
  check: null,
  problem: null,
  started: false,
});

/** The update of the design file: the theme chosen, the menu of the file and its items, a save, a file dropped, picked, opened or refused, an example chosen, the dialogs, and the text of the file copied. */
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
    return item === 'new'
      ? $.set(newDesignOf(closed)).run(HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop))
      : item === 'open'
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
            : item === 'package'
              ? // The dialog starts from the package of the design, or from a library named after the file where the design has none.
                $.set({
                  ...closed,
                  dialog: item,
                  packageDraft: $.model.design.package ?? {
                    name: Design.packageNameOf($.model.file?.name ?? null),
                    kind: 'library',
                  },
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
  // A dialog closed gives up what was written in it.
  ClosedDialog: EditorDef.update('ClosedDialog', ($) =>
    $.evolve({ dialog: null, packageDraft: null }),
  ),
  UpdatedPackageName: EditorDef.update('UpdatedPackageName', ($, { name }) =>
    $.evolve({ packageDraft: (draft) => (draft === null ? null : { ...draft, name }) }),
  ),
  PickedPackageKind: EditorDef.update('PickedPackageKind', ($, { kind }) =>
    $.evolve({ packageDraft: (draft) => (draft === null ? null : { ...draft, kind }) }),
  ),
  // The design takes the package written, in one step of the history, and the dialog closes; a name that npm takes for no package keeps the dialog open, its field saying why.
  SubmittedPackage: EditorDef.update('SubmittedPackage', ($) => {
    const draft = $.model.packageDraft;
    if (draft === null || !Design.isPackageName(draft.name.trim())) return $.model;
    const chosen = { name: draft.name.trim(), kind: draft.kind };
    return $.evolve({
      ...recorded($.model, null),
      design: Design.setPackage(chosen),
      dialog: null,
      packageDraft: null,
      ...withToast($.model, 'success', `The design ships as ${chosen.name}.`),
    });
  }),
  RemovedPackage: EditorDef.update('RemovedPackage', ($) =>
    $.evolve({
      ...recorded($.model, null),
      design: Design.setPackage(null),
      dialog: null,
      packageDraft: null,
      ...withToast($.model, 'success', 'The design ships as no package.'),
    }),
  ),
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
  OpenedDesign: EditorDef.update('OpenedDesign', ($, { name, design }) =>
    $.evolve(opened($.model, name, design)),
  ),
  RefusedDesign: EditorDef.update('RefusedDesign', ($, { name, reason }) =>
    $.evolve(refused($.model, name, reason)),
  ),
  // An example opens as the file of its name would, its text read by `designOf`, and the menu closes.
  ChoseExample: EditorDef.update('ChoseExample', ($, { name }) =>
    Option.match(Examples.named(name), {
      onNone: () => $.evolve({ fileMenu: false }),
      onSome: ({ text }) =>
        $.evolve({
          ...Result.match(designOf(text, isExpert($.model)), {
            onSuccess: (design) => opened($.model, name, design),
            onFailure: (reason) => refused($.model, name, reason),
          }),
          fileMenu: false,
        }),
    }),
  ),
};

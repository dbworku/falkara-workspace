import { Array, Option } from 'effect';
import { Command } from 'effect/ui';
import { HtmlCommand } from 'effect/ui/html';

import { canvas } from '#src/CanvasView';
import { fitting, gliding, selecting, undone, withoutEverything } from '#src/Changes';
import {
  EditorDef,
  EditorMessage,
  type EditorModel,
  type ZoomDirection,
  fitOf,
  middleOf,
  selectedBoxesOf,
} from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';
import { menuItem } from '#src/MenuView';

/** The Command that zooms the view a way about the middle of the free canvas: it works out the level to go to from the view as it is, the next level in or out, or the size of the canvas itself, and measures the panel, whose size the middle is found in. */
const zoomAboutCentre = (model: EditorModel, direction: typeof ZoomDirection.Type) =>
  HtmlCommand.measure(canvas, (rect) =>
    EditorMessage.CompletedMeasureZoom({
      zoom:
        direction === 'reset'
          ? 1
          : direction === 'in'
            ? Option.getOrElse(
                Array.findFirst(Geometry.zoomLevels, (level) => level > model.view.zoom),
                () => Geometry.maximumZoom,
              )
            : Option.getOrElse(
                Array.findLast(Geometry.zoomLevels, (level) => level < model.view.zoom),
                () => Geometry.minimumZoom,
              ),
      centre: Option.match(rect, {
        onNone: () => null,
        onSome: (rect) => middleOf(model, rect),
      }),
    }),
  );

/** The update of the navigation: the zoom level and its menu, a fit, undo and redo, the canvas cleared, and the steps of the zoom by its buttons and keys. */
export const navigationUpdate = {
  ClickedZoomLevel: EditorDef.update('ClickedZoomLevel', ($) =>
    $.evolve({ zoomMenu: (open) => !open, menu: null, quickAdd: null }).run(
      HtmlCommand.Focus.make({ ref: menuItem(0) }).pipe(Command.asNoop),
    ),
  ),
  // The view fits every box, or the selected ones, as large as the panel shows them whole but never larger than their own size, or goes to a level about the middle of the panel; either glides there, once the panel is measured as it is laid out now.
  ChoseZoom: EditorDef.update('ChoseZoom', ($, { choice }) =>
    typeof choice === 'number'
      ? $.evolve({ zoomMenu: false }).run(
          HtmlCommand.measure(canvas, (rect) =>
            EditorMessage.CompletedMeasureZoom({
              zoom: choice,
              centre: Option.match(rect, {
                onNone: () => null,
                onSome: (rect) => ({ x: rect.width / 2, y: rect.height / 2 }),
              }),
            }),
          ),
        )
      : $.evolve({ zoomMenu: false }).run(
          fitting(
            choice === 'fit' ? $.model.design.boxes.map((box) => box.id) : selectedBoxesOf($.model),
          ),
        ),
  ),
  // The panel as it was measured is the panel from now on, as the browser tells of a change of its size only after it is laid out, and the view fits the boxes in it.
  CompletedMeasureFit: EditorDef.update('CompletedMeasureFit', ($, { ids, panel }) =>
    $.evolve({
      panel: (old) => panel ?? old,
      ...Option.match(
        fitOf({ ...$.model, panel: panel ?? $.model.panel }, $.model.design, ids, 1),
        {
          onNone: () => ({}),
          onSome: gliding,
        },
      ),
    }),
  ),
  // Undo puts back the design before the last change, and redo the one undone last; what the person was doing on the design changed is done with.
  PressedUndo: EditorDef.update('PressedUndo', ($) => $.set(undone($.model))),
  // Clearing empties the canvas in one step, which undo, or the action of its notification, brings back; no dialog asks first. A menu it was chosen in closes, and focus, which was on its item, goes to the canvas.
  ClickedClear: EditorDef.update('ClickedClear', ($) => {
    const cleared = { ...withoutEverything($.model), menu: null, fileMenu: false };
    return $.model.menu === null && !$.model.fileMenu
      ? $.set(cleared)
      : $.set(cleared).run(HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop));
  }),
  PressedRedo: EditorDef.update('PressedRedo', ($) =>
    Option.match(Array.head($.model.history.future), {
      onNone: () => $.model,
      onSome: (design) =>
        $.evolve({
          design,
          history: {
            past: [...$.model.history.past, $.model.design],
            future: $.model.history.future.slice(1),
          },
          edit: null,
          started: true,
          ...selecting(null),
          connecting: null,
          renaming: null,
          refused: null,
          inserted: null,
        }),
    }),
  ),
  // Zooming by a button or a key keeps the centre of the panel where it is, which the panel is measured for.
  ClickedZoom: EditorDef.update('ClickedZoom', ($, { direction }) =>
    $.run(zoomAboutCentre($.model, direction)),
  ),
  PressedZoom: EditorDef.update('PressedZoom', ($, { direction }) =>
    $.run(zoomAboutCentre($.model, direction)),
  ),
  // The point of the canvas at the middle of the free canvas stays there as the canvas is drawn at the new zoom, which it glides to; a panel that is not drawn zooms about its corner.
  CompletedMeasureZoom: EditorDef.update('CompletedMeasureZoom', ($, { zoom, centre }) =>
    $.evolve({
      gliding: true,
      view: (view) => ({
        x: (centre?.x ?? 0) - ((centre?.x ?? 0) - view.x) * (zoom / view.zoom),
        y: (centre?.y ?? 0) - ((centre?.y ?? 0) - view.y) * (zoom / view.zoom),
        zoom,
      }),
    }),
  ),
};

import { Array, Option } from 'effect';
import { Command } from 'effect/ui';
import { HtmlCommand } from 'effect/ui/html';

import { canvas } from '#src/CanvasView';
import { recorded, selecting, withoutSelection } from '#src/Changes';
import * as Design from '#src/Design';
import {
  EditorDef,
  EditorMessage,
  type EditorModel,
  type Entity,
  type Pointer,
  type View,
  boundsOf,
  frameOf,
  isExpert,
  isStarting,
  marqueedOf,
  selectedBoxesOf,
  toCanvas,
} from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';

/**
 * How the view is shown while pointers press the canvas, from how it was and where they were as the last of them pressed. One pointer pans it by how far it went. Two, as two fingers, zoom it by how far apart they went, within the smallest and the largest zoom, and pan it by how far their midpoint went, so that the point of the canvas that lay between them stays between them; they wait for the panel to be measured, which places their midpoint in the panel, and two that pressed at one place zoom nothing.
 */
const pannedView = (
  panning: NonNullable<EditorModel['panning']>,
  pointers: ReadonlyArray<Pointer>,
): View => {
  const [firstAnchor, secondAnchor] = panning.anchor;
  const [first, second] = pointers;
  if (firstAnchor === undefined || first === undefined) return panning.from;
  if (secondAnchor === undefined || second === undefined) {
    return {
      x: panning.from.x + first.x - firstAnchor.x,
      y: panning.from.y + first.y - firstAnchor.y,
      zoom: panning.from.zoom,
    };
  }
  if (panning.origin === null) return panning.from;
  const apart = Math.hypot(secondAnchor.x - firstAnchor.x, secondAnchor.y - firstAnchor.y);
  const zoom =
    apart === 0
      ? panning.from.zoom
      : Math.min(
          Math.max(
            (panning.from.zoom * Math.hypot(second.x - first.x, second.y - first.y)) / apart,
            Geometry.minimumZoom,
          ),
          Geometry.maximumZoom,
        );
  // The point of the canvas between the pointers as they pressed, and where their midpoint is now in the panel.
  const between = {
    x:
      ((firstAnchor.x + secondAnchor.x) / 2 - panning.origin.x - panning.from.x) /
      panning.from.zoom,
    y:
      ((firstAnchor.y + secondAnchor.y) / 2 - panning.origin.y - panning.from.y) /
      panning.from.zoom,
  };
  return {
    x: (first.x + second.x) / 2 - panning.origin.x - between.x * zoom,
    y: (first.y + second.y) / 2 - panning.origin.y - between.y * zoom,
    zoom,
  };
};

/** The folds of the panels for a window of a width: the panels a narrower window folded unfold as far as the free canvas keeps `Geometry.narrowFreeWidth` between them, and where it would be narrower, the inspector folds to its rail, and then the palette, each marked as folded by the window rather than the person. */
const foldsOf = (model: EditorModel, width: number) => {
  const unfolded = {
    ...model,
    rail: model.rail && !model.windowFolded.palette,
    inspectorFolded: model.inspectorFolded && !model.windowFolded.inspector,
  };
  const freeOf = (folded: EditorModel) => {
    const frame = frameOf(folded);
    return width - frame.start - frame.end;
  };
  const inspectorFolds = !unfolded.inspectorFolded && freeOf(unfolded) < Geometry.narrowFreeWidth;
  const withInspector = {
    ...unfolded,
    inspectorFolded: unfolded.inspectorFolded || inspectorFolds,
  };
  const paletteFolds = !withInspector.rail && freeOf(withInspector) < Geometry.narrowFreeWidth;
  return {
    rail: withInspector.rail || paletteFolds,
    inspectorFolded: withInspector.inspectorFolded,
    windowFolded: { palette: paletteFolds, inspector: inspectorFolds },
  };
};

/** The update of the canvas: its size, the wheel and Space over it, the pointer over it, a click, a press that pans, pinches or drags a marquee, the arrow keys, an entity chosen in the inspector and brought into view, Escape and Delete. */
export const canvasUpdate = {
  // The canvas fills the window, so a change of its size is a change of the window, which folds or unfolds the panels it folded, `foldsOf`; the person's own fold or unfold holds until the window changes again.
  ResizedCanvas: EditorDef.update('ResizedCanvas', ($, panel) =>
    $.evolve({ panel, ...foldsOf($.model, panel.width) }),
  ),
  ResizedInspector: EditorDef.update('ResizedInspector', ($, { height }) =>
    $.evolve({ inspectorHeight: height }),
  ),
  // A wheel with Command or Control, or a pinch of a trackpad, zooms the view about the point under the pointer, within the smallest and the largest zoom; a wheel alone, or two fingers on a trackpad, pans it, as a page scrolls. Either follows the hand at once.
  WheeledCanvas: EditorDef.update('WheeledCanvas', ($, { x, y, dx, dy, zoom }) =>
    $.evolve({
      view: (view) =>
        zoom
          ? Geometry.zoomAbout(
              view,
              Math.min(
                Math.max(view.zoom * Math.exp(-dy * Geometry.wheelZoomRate), Geometry.minimumZoom),
                Geometry.maximumZoom,
              ),
              { x: x - ($.model.panel?.x ?? 0), y: y - ($.model.panel?.y ?? 0) },
            )
          : { x: view.x - dx, y: view.y - dy, zoom: view.zoom },
      gliding: false,
      menu: null,
      zoomMenu: false,
    }),
  ),
  PressedSpace: EditorDef.update('PressedSpace', ($) => $.evolve({ spaceHeld: true })),
  ReleasedSpace: EditorDef.update('ReleasedSpace', ($) => $.evolve({ spaceHeld: false })),
  MovedOverCanvas: EditorDef.update('MovedOverCanvas', ($, point) =>
    $.evolve({ cursor: toCanvas($.model, point) }),
  ),
  LeftCanvas: EditorDef.update('LeftCanvas', ($) => $.evolve({ cursor: null })),
  // A click on the canvas deselects, gives up the wire started by a click and closes what is open over the canvas; the click a pointer sends as it ends a pan or a marquee only ends it.
  ClickedCanvas: EditorDef.update('ClickedCanvas', ($) =>
    $.model.dragged
      ? $.evolve({ dragged: false })
      : $.evolve({
          ...selecting(null),
          connecting: null,
          menu: null,
          zoomMenu: false,
          fileMenu: false,
          quickAdd: null,
        }),
  ),
  // A touch, the middle button, or any button with Space held starts panning the view from where it is; the main button of a mouse or a pen starts a marquee. A second pointer, as a second finger, joins a pan to zoom: both are taken anew from where they are, with the view as it is, and the panel is measured, which places their midpoint in it; the press is a drag from then on. A third pointer is ignored.
  PressedCanvas: EditorDef.update('PressedCanvas', ($, { pointer, x, y, button, touch, shift }) =>
    $.model.panning === null && $.model.marquee === null
      ? touch || button === 1 || $.model.spaceHeld
        ? $.evolve({
            dragged: false,
            gliding: false,
            menu: null,
            zoomMenu: false,
            panning: {
              pointers: [{ id: pointer, x, y }],
              anchor: [{ id: pointer, x, y }],
              from: $.model.view,
              origin: null,
            },
          })
        : button === 0
          ? $.evolve({
              dragged: false,
              menu: null,
              zoomMenu: false,
              marquee: { pointer, press: { x, y }, at: { x, y }, additive: shift },
            })
          : $.model
      : $.model.panning === null ||
          $.model.panning.pointers.length !== 1 ||
          $.model.panning.pointers.some((pressing) => pressing.id === pointer)
        ? $.model
        : $.evolve({
            dragged: true,
            panning: {
              pointers: [...$.model.panning.pointers, { id: pointer, x, y }],
              anchor: [...$.model.panning.pointers, { id: pointer, x, y }],
              from: $.model.view,
              origin: $.model.panning.origin,
            },
          }).run(
            HtmlCommand.measure(canvas, (rect) =>
              EditorMessage.CompletedMeasurePinch({
                origin: Option.match(rect, {
                  onNone: () => null,
                  onSome: (rect) => ({ x: rect.x, y: rect.y }),
                }),
              }),
            ),
          ),
  ),
  CompletedMeasurePinch: EditorDef.update('CompletedMeasurePinch', ($, { origin }) =>
    $.evolve({ panning: (panning) => (panning === null ? null : { ...panning, origin }) }),
  ),
  // The marquee follows its pointer, and the view the pointers that pan it. As a pointer first goes farther than the drag threshold from where it pressed, the press becomes a drag, so that the click that ends it deselects nothing.
  MovedCanvas: EditorDef.update('MovedCanvas', ($, { pointer, x, y }) =>
    $.model.marquee !== null && $.model.marquee.pointer === pointer
      ? $.evolve({
          marquee: { ...$.model.marquee, at: { x, y } },
          dragged: (dragged) =>
            dragged ||
            Math.hypot(x - ($.model.marquee?.press.x ?? x), y - ($.model.marquee?.press.y ?? y)) >
              Geometry.dragThreshold,
        })
      : Option.match(
          Option.fromNullishOr($.model.panning).pipe(
            Option.filter((panning) =>
              panning.pointers.some((pressing) => pressing.id === pointer),
            ),
          ),
          {
            onNone: () => $.model,
            onSome: (panning) =>
              $.evolve({
                panning: {
                  ...panning,
                  pointers: panning.pointers.map((pressing) =>
                    pressing.id === pointer ? { id: pointer, x, y } : pressing,
                  ),
                },
                view: pannedView(
                  panning,
                  panning.pointers.map((pressing) =>
                    pressing.id === pointer ? { id: pointer, x, y } : pressing,
                  ),
                ),
                dragged: (dragged) =>
                  dragged ||
                  panning.anchor.some(
                    (anchor) =>
                      anchor.id === pointer &&
                      Math.hypot(x - anchor.x, y - anchor.y) > Geometry.dragThreshold,
                  ),
              }),
          },
        ),
  ),
  // A marquee dragged selects every box it touches, with those selected before where Shift was held; one never dragged is the click the browser sends next. A lifted pointer of a pan leaves the others where they are, taken anew with the view as it is, so that a pinch that loses a finger goes on as a pan; the last ends the pan where the view is.
  ReleasedCanvas: EditorDef.update('ReleasedCanvas', ($, { pointer }) => {
    const marquee = $.model.marquee;
    if (marquee !== null && marquee.pointer === pointer) {
      if (!$.model.dragged) return $.evolve({ marquee: null });
      const touched = marqueedOf($.model);
      const kept = marquee.additive
        ? [...touched, ...selectedBoxesOf($.model).filter((id) => !touched.includes(id))]
        : touched;
      return $.evolve({
        marquee: null,
        selected: Option.getOrNull(
          Option.map(Array.head(kept), (id): Entity => ({ _tag: 'Box', id })),
        ),
        also: kept.slice(1),
      });
    }
    return $.evolve({
      panning: (panning) =>
        panning === null || !panning.pointers.some((pressing) => pressing.id === pointer)
          ? panning
          : panning.pointers.length === 1
            ? null
            : {
                pointers: panning.pointers.filter((pressing) => pressing.id !== pointer),
                anchor: panning.pointers.filter((pressing) => pressing.id !== pointer),
                from: $.model.view,
                origin: panning.origin,
              },
    });
  }),
  // The browser took a press over, as when a touch becomes a gesture of its own: the view stays where the pan brought it, as nothing was made or lost by it, and the pan ends; a marquee selects nothing.
  CancelledCanvas: EditorDef.update('CancelledCanvas', ($, { pointer }) =>
    $.evolve({
      panning: (panning) =>
        panning === null || !panning.pointers.some((pressing) => pressing.id === pointer)
          ? panning
          : null,
      marquee: (marquee) => (marquee?.pointer === pointer ? null : marquee),
    }),
  ),
  // The view pans by a step in the direction of the key, as a page scrolls: the canvas moves the other way.
  PressedCanvasArrow: EditorDef.update('PressedCanvasArrow', ($, { key }) =>
    $.evolve({
      view: (view) => ({
        x:
          view.x +
          (key === 'ArrowLeft' ? Geometry.panStep : key === 'ArrowRight' ? -Geometry.panStep : 0),
        y:
          view.y +
          (key === 'ArrowUp' ? Geometry.panStep : key === 'ArrowDown' ? -Geometry.panStep : 0),
        zoom: view.zoom,
      }),
    }),
  ),
  // The box or the wire chosen in the inspector is selected, and highlighted on the canvas; the panel is measured, so that it is brought into view if it lies outside.
  ClickedEntity: EditorDef.update('ClickedEntity', ($, { entity }) =>
    $.evolve(selecting(entity)).run(
      HtmlCommand.measure(canvas, (rect) =>
        EditorMessage.CompletedMeasureReveal({
          size: Option.match(rect, {
            onNone: () => null,
            onSome: (rect) => ({ width: rect.width, height: rect.height }),
          }),
        }),
      ),
    ),
  ),
  // A selection that lies whole within the panel stays where it is, so that the view does not jump; one that does not is brought to the middle of the panel, at the zoom the view has.
  CompletedMeasureReveal: EditorDef.update('CompletedMeasureReveal', ($, { size }) =>
    Option.match(
      Option.all([
        Option.fromNullishOr(size),
        Option.flatMap(Option.fromNullishOr($.model.selected), (entity) =>
          boundsOf($.model.design, isExpert($.model), entity),
        ),
      ]),
      {
        onNone: () => $.model,
        onSome: ([size, bounds]) =>
          bounds.x * $.model.view.zoom + $.model.view.x >= 0 &&
          bounds.y * $.model.view.zoom + $.model.view.y >= 0 &&
          (bounds.x + bounds.width) * $.model.view.zoom + $.model.view.x <= size.width &&
          (bounds.y + bounds.height) * $.model.view.zoom + $.model.view.y <= size.height
            ? $.model
            : $.evolve({
                view: {
                  x: size.width / 2 - (bounds.x + bounds.width / 2) * $.model.view.zoom,
                  y: size.height / 2 - (bounds.y + bounds.height / 2) * $.model.view.zoom,
                  zoom: $.model.view.zoom,
                },
              }),
      },
    ),
  ),
  // Escape closes what is open over the canvas first, the quick search, a menu or the name being written, focus going back to the canvas; then gives up a box dragged from the palette, a marquee, or the wire being drawn, by either way; and deselects only when none of them is.
  PressedEscape: EditorDef.update('PressedEscape', ($) =>
    $.model.sourceMenu !== null
      ? $.evolve({ sourceMenu: null })
      : $.model.fileMenu
        ? $.evolve({ fileMenu: false })
        : $.model.quickAdd !== null ||
            $.model.menu !== null ||
            $.model.zoomMenu ||
            $.model.renaming !== null
          ? $.evolve({ quickAdd: null, menu: null, zoomMenu: false, renaming: null }).run(
              HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop),
            )
          : $.model.placing !== null
            ? $.evolve({ placing: null, dragged: false })
            : $.model.marquee !== null
              ? $.evolve({ marquee: null })
              : isStarting($.model)
                ? $.evolve({ started: true })
                : $.model.connecting === null && $.model.drawing === null
                  ? $.evolve(selecting(null))
                  : $.evolve({ connecting: null, drawing: null }),
  ),
  // Start your own leaves the start screen for a blank canvas in the mode chosen; focus, which was on the button that goes with the start screen, goes to the canvas.
  ClickedStartOwn: EditorDef.update('ClickedStartOwn', ($) =>
    $.evolve({ started: true }).run(HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop)),
  ),
  // The selected boxes or the selected wire are deleted, in one step of the history. Focus may have been on what is gone, a box or the item of the inspector that named it, so it goes to the canvas rather than be lost to the document.
  PressedDelete: EditorDef.update('PressedDelete', ($) =>
    $.model.selected === null
      ? $.model
      : $.model.selected._tag === 'Box'
        ? $.set(withoutSelection($.model)).run(
            HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop),
          )
        : $.evolve({
            ...recorded($.model, null),
            design: Design.disconnect($.model.selected.to),
            ...selecting(null),
          }).run(HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop)),
  ),
};

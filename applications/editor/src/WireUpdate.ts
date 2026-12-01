import { Command, UiStruct } from '@effect/ui';
import { HtmlCommand } from '@effect/ui/html';
import { Option, Result } from 'effect';

import { canvas, refusalOf } from '#src/CanvasView';
import { recorded, selecting, withToast } from '#src/Changes';
import * as Design from '#src/Design';
import {
  EditorDef,
  EditorMessage,
  type EditorModel,
  aimedOf,
  boxAt,
  isExpert,
  pointerOf,
  rejectedOf,
} from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';
import { quickAddField } from '#src/MenuView';
import * as Typing from '#src/Typing';

/** What drawing a wire into the design of the editor changes, when the types of the design with the wire unify and the wire closes no loop through no delay: the design gains the wire, in one step of the history, and the wire is selected, so that the inspector shows it at once, and no refusal stands. Otherwise the design stays as it is and keeps the refusal of the wire, which the canvas announces and the inspector shows. */
const withWire = (model: EditorModel, wire: Design.Wire) =>
  Result.match(Typing.solve(Design.connect(wire)(model.design), isExpert(model)), {
    onSuccess: () =>
      ({
        ...recorded(model, null),
        design: Design.connect(wire),
        ...selecting({ _tag: 'Wire', to: wire.to }),
        refused: null,
      }) satisfies UiStruct.EvolveFields<EditorModel>,
    onFailure: (refusal) =>
      ({
        refused: refusal,
        ...withToast(model, 'error', refusalOf(model.design, isExpert(model), refusal)),
      }) satisfies UiStruct.EvolveFields<EditorModel>,
  });

/** The update of the wires: the pointer over a wire, a wire drawn from an output into an input by a click on each or by a drag, released where it is refused or where no box lies, and a wire selected by a click. */
export const wireUpdate = {
  EnteredWire: EditorDef.update('EnteredWire', ($, { to }) => $.evolve({ hoveredWire: to })),
  LeftWire: EditorDef.update('LeftWire', ($) => $.evolve({ hoveredWire: null })),
  // A wire starts at the port, or the wire that started there is given up when the port is clicked again; either way the refusal of the last wire is done with.
  // The click a pointer sends as it ends a drag starts no wire of its own: the drag drew its wire, gave it up, or was refused.
  ClickedOutput: EditorDef.update('ClickedOutput', ($, { box, port, pointer }) =>
    pointer && $.model.dragged
      ? $.evolve({ dragged: false })
      : $.evolve({
          ...selecting({ _tag: 'Box', id: box }),
          connecting: (connecting) =>
            connecting?.box === box && connecting.port === port ? null : { box, port },
          refused: null,
        }),
  ),
  // The press may become a drag that draws a wire, or stay the click it starts as; the refusal of the last wire is done with.
  PressedOutput: EditorDef.update('PressedOutput', ($, { box, port, x, y }) =>
    $.evolve({
      ...selecting({ _tag: 'Box', id: box }),
      menu: null,
      quickAdd: null,
      dragged: false,
      drawing: { from: { box, port }, press: { x, y }, pointer: { x, y }, origin: null },
      refused: null,
    }),
  ),
  CompletedMeasureCanvas: EditorDef.update('CompletedMeasureCanvas', ($, { origin }) =>
    $.evolve({ drawing: (drawing) => (drawing === null ? null : { ...drawing, origin }) }),
  ),
  // The wire follows the pointer. As the pointer first goes farther than the drag threshold from where it pressed, the press becomes a drag, which takes the place of a wire started by a click. A pointer event says where the pointer is in the viewport alone, so the canvas panel is measured then, which with the view places the pointer on the canvas; a press that stays a click measures nothing.
  MovedWire: EditorDef.update('MovedWire', ($, { x, y }) =>
    $.model.drawing === null
      ? $.model
      : $.model.dragged ||
          Math.hypot(x - $.model.drawing.press.x, y - $.model.drawing.press.y) <=
            Geometry.dragThreshold
        ? $.evolve({ drawing: { ...$.model.drawing, pointer: { x, y } } })
        : $.evolve({
            drawing: { ...$.model.drawing, pointer: { x, y } },
            dragged: true,
            connecting: null,
          }).run(
            HtmlCommand.measure(canvas, (rect) =>
              EditorMessage.CompletedMeasureCanvas({
                origin: Option.match(rect, {
                  onNone: () => null,
                  onSome: (rect) => ({ x: rect.x, y: rect.y }),
                }),
              }),
            ),
          ),
  ),
  // A drag released near an input port that takes the wire draws the wire into it. Released over an input port that does not take it, it draws nothing and says why. Released where no box lies, it opens the quick search there, showing the primitives that take the wire, which a box placed from it enters. Released over a box elsewhere, it draws nothing. A press that never became a drag is a click, which the browser sends next.
  ReleasedWire: EditorDef.update('ReleasedWire', ($, { x, y }) => {
    const drawing = $.model.drawing;
    if (drawing === null) return $.model;
    const released = { ...$.model, drawing: { ...drawing, pointer: { x, y } } };
    return Option.match(aimedOf(released), {
      onSome: (to) => $.evolve({ ...withWire($.model, { from: drawing.from, to }), drawing: null }),
      onNone: () =>
        Option.match(rejectedOf(released), {
          onSome: (to) =>
            to.box === drawing.from.box
              ? $.evolve({
                  drawing: null,
                  ...withToast(
                    $.model,
                    'error',
                    'A wire never joins a box to itself, as no composition of the theory does.',
                  ),
                })
              : $.evolve({ ...withWire($.model, { from: drawing.from, to }), drawing: null }),
          onNone: () =>
            Option.match(pointerOf(released), {
              onNone: () => $.evolve({ drawing: null }),
              onSome: (at) =>
                Option.isSome(boxAt($.model.design, at))
                  ? $.evolve({ drawing: null })
                  : $.evolve({
                      drawing: null,
                      quickAdd: { at, query: '', active: 0, from: drawing.from },
                    }).run(HtmlCommand.Focus.make({ ref: quickAddField }).pipe(Command.asNoop)),
            }),
        }),
    });
  }),
  CancelledWire: EditorDef.update('CancelledWire', ($) => $.evolve({ drawing: null })),
  // The wire being drawn enters the port where its types unify, and is selected, or is refused where they do not; either way it is no longer being drawn. Without a wire being drawn, or from the same box, which no composition of the theory wires to itself, the click changes nothing.
  ClickedInput: EditorDef.update('ClickedInput', ($, { box, port }) =>
    $.model.connecting === null || $.model.connecting.box === box
      ? $.model
      : $.evolve({
          ...withWire($.model, { from: $.model.connecting, to: { box, port } }),
          connecting: null,
        }),
  ),
  ClickedWire: EditorDef.update('ClickedWire', ($, { to }) =>
    $.evolve(selecting({ _tag: 'Wire', to })),
  ),
};

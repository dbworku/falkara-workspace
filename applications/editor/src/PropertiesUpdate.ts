import { Command } from '@effect/ui';
import { HtmlCommand } from '@effect/ui/html';
import { Array, Option, Predicate, Schema, Struct } from 'effect';

import { canvas } from '#src/CanvasView';
import { copyOf, recorded, selecting, withCopy, withoutSelection } from '#src/Changes';
import * as Design from '#src/Design';
import {
  EditorDef,
  boxName,
  invalidOf,
  isExpert,
  parameterTypeOf,
  selectedBoxesOf,
} from '#src/EditorDefinition';
import * as Value from '#src/Value';

/** The update of the properties of the selection: a field written, taken, given up and stepped, the way back to the outline, the selection duplicated and deleted, a wire removed, and a value added to or removed from a stream. */
export const propertiesUpdate = {
  // A field is written into its draft, which the design takes as the field is submitted.
  UpdatedDraft: EditorDef.update('UpdatedDraft', ($, { key, value }) =>
    $.evolve({ draft: { key, value } }),
  ),
  // The draft is the design's, in one step of the history where it changes the design: the name of a box, the text of a parameter, a part of the value of a parameter, which takes the rest of the value it had, or of the value its type starts from, or a coordinate of a box, which only a number takes; a draft that is no value the design takes stays, said why beside its field, the design keeping the last value it took.
  SubmittedDraft: EditorDef.update('SubmittedDraft', ($) => {
    const draft = $.model.draft;
    if (draft === null) return $.model;
    if (Option.isSome(invalidOf(draft.key, draft.value))) return $.model;
    const [kind, id = '', name = '', path = ''] = draft.key.split(':');
    const box = $.model.design.boxes.find((each) => each.id === id);
    if (box === undefined) return $.evolve({ draft: null });
    const design =
      kind === 'name' || kind === 'outline'
        ? // A name written as the one the box goes by without a name of its own takes the name away, so that the box keeps its number.
          Design.rename(
            id,
            draft.value.trim() === boxName(Struct.omit(box, ['name'])) ? '' : draft.value,
          )($.model.design)
        : kind === 'parameter'
          ? Design.setParameter(id, name, draft.value)($.model.design)
          : kind === 'value'
            ? Option.match(
                Option.flatMap(
                  Option.orElse(Option.fromNullishOr(box.values?.[name]), () =>
                    Option.flatMap(
                      parameterTypeOf($.model.design, isExpert($.model), id, name),
                      Value.initialOf,
                    ),
                  ),
                  (value) => Value.write(value, path.split('.'), draft.value),
                ),
                {
                  onNone: () => $.model.design,
                  onSome: (value) => Design.setValue(id, name, value)($.model.design),
                },
              )
            : Design.move(id, {
                x: kind === 'x' ? Number(draft.value) : box.position.x,
                y: kind === 'y' ? Number(draft.value) : box.position.y,
              })($.model.design);
    return $.evolve({
      ...(Schema.toEquivalence(Design.Design)(design, $.model.design)
        ? {}
        : { ...recorded($.model, null), design }),
      draft: null,
    });
  }),
  RevertedDraft: EditorDef.update('RevertedDraft', ($) => $.evolve({ draft: null })),
  // A boolean of the value of a parameter is ticked or unticked at once, in one step of the history, taking the rest of the value it had, or of the value its type starts from.
  ToggledValue: EditorDef.update('ToggledValue', ($, { box, parameter, path, checked }) =>
    Option.match(
      Option.flatMap(
        Option.orElse(
          Option.fromNullishOr(
            $.model.design.boxes.find((each) => each.id === box)?.values?.[parameter],
          ),
          () =>
            Option.flatMap(
              parameterTypeOf($.model.design, isExpert($.model), box, parameter),
              Value.initialOf,
            ),
        ),
        (value) => Value.write(value, path, `${checked}`),
      ),
      {
        onNone: () => $.model,
        onSome: (value) =>
          $.evolve({
            ...recorded($.model, null),
            design: Design.setValue(box, parameter, value),
          }),
      },
    ),
  ),
  // An arrow key steps a coordinate of a box by the distance, from the value its field holds, and the design takes it at once, the steps of one coordinate key after key one step of the history.
  SteppedDraft: EditorDef.update('SteppedDraft', ($, { key, delta }) => {
    const [kind, id = ''] = key.split(':');
    const box = $.model.design.boxes.find((each) => each.id === id);
    if (box === undefined) return $.model;
    const from =
      $.model.draft?.key === key && Option.isNone(invalidOf(key, $.model.draft.value))
        ? Number($.model.draft.value)
        : kind === 'x'
          ? box.position.x
          : box.position.y;
    return $.evolve({
      ...recorded($.model, `move:${id}`),
      design: Design.move(id, {
        x: kind === 'x' ? from + delta : box.position.x,
        y: kind === 'y' ? from + delta : box.position.y,
      }),
      draft: null,
    });
  }),
  ClickedBack: EditorDef.update('ClickedBack', ($) => $.evolve(selecting(null))),
  ClickedDuplicate: EditorDef.update('ClickedDuplicate', ($) =>
    selectedBoxesOf($.model).length === 0
      ? $.model
      : withCopy($.model, copyOf($.model.design, selectedBoxesOf($.model)), null),
  ),
  // The selected boxes are gone with the button, so focus goes to the canvas rather than be lost to the document.
  ClickedDelete: EditorDef.update('ClickedDelete', ($) =>
    $.model.selected?._tag !== 'Box'
      ? $.model
      : $.set(withoutSelection($.model)).run(
          HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop),
        ),
  ),
  // The wire is gone, in one step of the history, and with it the selection of it and the button, so focus goes to the canvas rather than be lost to the document.
  ClickedRemoveWire: EditorDef.update('ClickedRemoveWire', ($, { box, port }) =>
    $.evolve({
      ...recorded($.model, null),
      design: Design.disconnect({ box, port }),
      selected: (selected) =>
        selected?._tag === 'Wire' && selected.to.box === box && selected.to.port === port
          ? null
          : selected,
    }).run(HtmlCommand.Focus.make({ ref: canvas }).pipe(Command.asNoop)),
  ),
  // A value joins the opening of the stream, the value its elements start from, in one step of the history; a stream not yet given a value starts as its type gives it.
  ClickedAddValue: EditorDef.update('ClickedAddValue', ($, { box, parameter }) =>
    Option.match(
      Option.flatMap(parameterTypeOf($.model.design, isExpert($.model), box, parameter), (type) =>
        type._tag !== 'Stream'
          ? Option.none()
          : Option.flatMap(Value.initialOf(type.element), (element) =>
              Option.map(
                Option.orElse(
                  Option.fromNullishOr(
                    $.model.design.boxes.find((each) => each.id === box)?.values?.[parameter],
                  ),
                  () => Value.initialOf(type),
                ),
                (stream) =>
                  !Predicate.isBoolean(stream) && 'opening' in stream
                    ? { opening: [...stream.opening, element], rest: stream.rest }
                    : stream,
              ),
            ),
      ),
      {
        onNone: () => $.model,
        onSome: (stream) =>
          $.evolve({
            ...recorded($.model, null),
            design: Design.setValue(box, parameter, stream),
          }),
      },
    ),
  ),
  // The value at the index leaves the opening of the stream, in one step of the history.
  ClickedRemoveValue: EditorDef.update('ClickedRemoveValue', ($, { box, parameter, index }) =>
    Option.match(
      Option.fromNullishOr(
        $.model.design.boxes.find((each) => each.id === box)?.values?.[parameter],
      ),
      {
        onNone: () => $.model,
        onSome: (stream) =>
          !Predicate.isBoolean(stream) && 'opening' in stream
            ? $.evolve({
                ...recorded($.model, null),
                design: Design.setValue(box, parameter, {
                  opening: Array.remove(stream.opening, index),
                  rest: stream.rest,
                }),
              })
            : $.model,
      },
    ),
  ),
};

import * as stylex from '@stylexjs/stylex';
import { Html } from 'effect/ui/html';
import { Input } from 'effect/ui/kit';

import {
  EditorDef,
  EditorMessage,
  type EditorModel,
  isExpert,
  outlineActiveOf,
  outlineRowsOf,
  problemsOf,
  selectedBoxesOf,
} from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';
import * as Glyph from '#src/Glyph';
import { styled } from '#src/Styled';
import {
  chip,
  common,
  connection,
  icon,
  listKeys,
  nameOf,
  placedOf,
  tallyOf,
  wireNameOf,
} from '#src/ViewParts';

/** A row of the outline, by its key, which the keys of the outline move focus to. */
export const outlineRow = (key: string) => Html.ref(`outline:${key}`, 'div');

/** The field a box is renamed in on its row of the outline, which focus goes to as it opens. */
export const outlineName = Html.ref('outlineName', 'input');

/** The styles of the outline. Every length and color comes from `stylex.env`, which the Vite config works out with Falkara Presentation. */
const styles = stylex.create({
  // The line that sums the design up, quiet, as the label of a section is.
  // The line that sums the design up, its counts in the mono.
  tally: {
    marginBlock: 0,
    paddingBlockEnd: stylex.env.space.one,
    color: stylex.env.color.mutedText,
    fontFamily: stylex.env.font.mono,
    fontSize: stylex.env.fontSize.small,
    fontVariantNumeric: 'tabular-nums',
  },
  filter: {
    marginBlockEnd: stylex.env.space.one,
  },
  tree: {
    display: 'grid',
    gap: 2,
  },
  // The row of what is selected: on the tint, marked by a bar of the accent at its start, as the palette marks the row being dragged.
  currentRow: {
    backgroundColor: { default: stylex.env.color.tint, ':hover': stylex.env.color.tint },
    boxShadow: `inset 3px 0 0 ${stylex.env.color.accent}`,
    fontWeight: 600,
  },
  // A wire under its box, set in by the width of the toggle and the chip, in the small type of its ports.
  wireRow: {
    gap: 0,
    paddingInlineStart: `calc(${stylex.env.space.half} + 24px + ${stylex.env.space.one})`,
    fontSize: stylex.env.fontSize.small,
  },
  // The toggle that unfolds the wires of a box, a chevron, its place kept by a box without wires so that the chips line up.
  toggle: {
    display: 'grid',
    flexShrink: 0,
    placeItems: 'center',
    width: 24,
    height: 24,
    padding: 0,
    borderWidth: 0,
    borderRadius: stylex.env.space.half,
    backgroundColor: { default: 'transparent', ':hover': stylex.env.color.tint },
    color: stylex.env.color.mutedText,
    cursor: 'pointer',
  },
  rowTitle: {
    minWidth: 0,
    overflow: 'hidden',
    textOverflow: 'ellipsis',
  },
  rowWarning: {
    display: 'grid',
    marginInlineStart: 'auto',
    color: stylex.env.color.danger,
  },
  inlineName: {
    minWidth: 0,
    flexGrow: 1,
    paddingBlock: 0,
  },
});

/** The outline, while nothing is selected: one line that sums the design up, what Lean refuses of the design as a whole, a filter where the design holds more boxes than a glance takes, and one tree of the boxes, each a row with its chip, its name and a warning where Lean refuses it, unfolding to the wires it sends and takes. The tree is one stop of the order of focus, its rows moved between by the keys `PressedOutlineKey` hears. The pointer resting on a row highlights what it shows on the canvas, a click selects it, and a double click on a box, or F2, writes its name in place. */
export const outline = EditorDef.fragment((h, model: EditorModel) => {
  const placed = model.design.boxes.map(placedOf(model.design, isExpert(model)));
  const refusals = problemsOf(model);
  const rows = outlineRowsOf(model);
  const active = outlineActiveOf(model);
  const boxes = model.design.boxes.length;
  const wires = model.design.wires.length;
  return [
    styled(h.p.key('summary'), styles.tally).children(
      boxes === 0
        ? 'Nothing placed yet'
        : `${tallyOf(boxes, wires)}${refusals.length === 0 ? '' : ` · ${refusals.length} ${refusals.length === 1 ? 'problem' : 'problems'}`}`,
    ),
    refusals
      .filter((refusal) => refusal.box === undefined)
      .map((refusal, index) =>
        styled(h.p.key(`design-refusal:${index}`), common.problem).children(refusal.message),
      ),
    boxes > Geometry.outlineFilterCount
      ? [
          styled(
            Input(h, {
              element: h.input.key('filter').attrs({
                type: 'search',
                'aria-label': 'Filter the outline',
                placeholder: 'Filter boxes',
              }),
              props: { value: model.outlineFilter },
              onUpdate: ({ value }) => EditorMessage.UpdatedOutlineFilter({ filter: value }),
            }),
            common.control,
            styles.filter,
          ),
        ]
      : [],
    boxes === 0
      ? []
      : [
          styled(h.div.key('tree').attrs({ role: 'tree', 'aria-label': 'Outline' }), styles.tree)
            .on(
              'keydown',
              ({ key, ctrl, meta, alt, editable }) =>
                ctrl || meta || alt || editable
                  ? undefined
                  : [...listKeys, 'Enter', 'F2', 'Delete', 'Backspace'].includes(key)
                    ? EditorMessage.PressedOutlineKey({ key })
                    : undefined,
              { preventDefault: true },
            )
            .on('pointerleave', EditorMessage.HoveredOutline({ entity: null }))
            .children(
              rows.map(({ key, entity, box }) => {
                const isSelected =
                  entity._tag === 'Box'
                    ? selectedBoxesOf(model).includes(entity.id)
                    : model.selected?._tag === 'Wire' &&
                      model.selected.to.box === entity.to.box &&
                      model.selected.to.port === entity.to.port;
                // The row, one stop of the order of focus while it is the active one, which a click selects what it shows by, and the pointer resting on highlights it on the canvas.
                const base = h.div
                  .key(key)
                  .ref(outlineRow(key))
                  .attrs({
                    role: 'treeitem',
                    tabindex: active === key ? '0' : '-1',
                    'aria-selected': isSelected ? 'true' : 'false',
                    'aria-level': entity._tag === 'Box' ? '1' : '2',
                  })
                  .on('click', EditorMessage.ClickedOutlineRow({ key }))
                  .on('focusin', EditorMessage.FocusedOutlineRow({ key }))
                  // A mouse or a pen resting on the row highlights what it shows; a touch taps it, which selects.
                  .on('pointerenter', ({ pointerType }) =>
                    pointerType === 'touch' ? undefined : EditorMessage.HoveredOutline({ entity }),
                  );
                if (entity._tag === 'Box') {
                  const messages = refusals
                    .filter((refusal) => refusal.box === box.id)
                    .map((refusal) => refusal.message);
                  const hasWires = model.design.wires.some(
                    (wire) => wire.from.box === box.id || wire.to.box === box.id,
                  );
                  const isOpen = model.expanded.includes(box.id);
                  return styled(
                    base
                      .attrs({
                        'aria-expanded': hasWires ? (isOpen ? 'true' : 'false') : undefined,
                      })
                      .on('dblclick', EditorMessage.DoubleClickedOutlineRow({ id: box.id })),
                    common.row,
                    isSelected && styles.currentRow,
                  ).children(
                    hasWires
                      ? styled(
                          h.button
                            .key('toggle')
                            .attrs({
                              type: 'button',
                              tabindex: '-1',
                              'aria-hidden': 'true',
                              title: isOpen ? 'Fold its wires' : 'Unfold its wires',
                            })
                            .on('click', EditorMessage.ToggledOutlineBox({ id: box.id }))
                            .on('dblclick', () => undefined),
                          styles.toggle,
                        ).children(icon(h, Glyph.controls.chevron, isOpen && common.chevronOpen))
                      : styled(h.span.key('toggle'), styles.toggle),
                    chip(h, box),
                    model.draft?.key === `outline:${box.id}`
                      ? styled(
                          Input(h, {
                            element: h.input
                              .key('name')
                              .ref(outlineName)
                              .attrs({ 'aria-label': `Name of ${nameOf(placed, box.id)}` })
                              .on('click', () => undefined)
                              .on('dblclick', () => undefined)
                              .on('focusout', EditorMessage.SubmittedDraft())
                              .on(
                                'keydown',
                                ({ key: pressed }) =>
                                  pressed === 'Enter'
                                    ? EditorMessage.SubmittedDraft()
                                    : pressed === 'Escape'
                                      ? EditorMessage.RevertedDraft()
                                      : undefined,
                                { preventDefault: true },
                              ),
                            props: { value: model.draft.value },
                            onUpdate: ({ value }) =>
                              EditorMessage.UpdatedDraft({ key: `outline:${box.id}`, value }),
                          }),
                          common.control,
                          styles.inlineName,
                        )
                      : styled(h.span.key('name'), styles.rowTitle).children(
                          nameOf(placed, box.id),
                        ),
                    messages.length === 0
                      ? []
                      : [
                          styled(
                            h.span.key('warning').attrs({
                              role: 'img',
                              'aria-label': `Problem: ${messages.join(' ')}`,
                              title: messages.join(' '),
                            }),
                            styles.rowWarning,
                          ).children(icon(h, Glyph.controls.warning)),
                        ],
                  );
                }
                const wire = model.design.wires.find(
                  (each) => each.to.box === entity.to.box && each.to.port === entity.to.port,
                );
                const sends = wire?.from.box === box.id;
                return styled(base, common.row, styles.wireRow, isSelected && styles.currentRow)
                  .attr('title', wire === undefined ? undefined : wireNameOf(placed, wire))
                  .children(
                    wire === undefined
                      ? []
                      : sends
                        ? connection(
                            h,
                            wire.from.port,
                            '→',
                            nameOf(placed, wire.to.box),
                            wire.to.port,
                          )
                        : connection(
                            h,
                            wire.to.port,
                            '←',
                            nameOf(placed, wire.from.box),
                            wire.from.port,
                          ),
                  );
              }),
            ),
        ],
  ];
});

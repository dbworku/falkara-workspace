import * as stylex from '@stylexjs/stylex';
import { Array, Function, HashMap, Option, Predicate, Rational, Record, Result } from 'effect';
import { Button, Checkbox, Field, Input } from 'effect/ui/kit';

import type * as Design from '#src/Design';
import type * as Diagnostics from '#src/Diagnostics';
import {
  EditorDef,
  EditorMessage,
  type EditorModel,
  diagnosticsOf,
  invalidOf,
  isExpert,
  isStale,
  problemsOf,
} from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';
import * as Glyph from '#src/Glyph';
import * as Palette from '#src/Palette';
import { type Style, styled } from '#src/Styled';
import * as Typing from '#src/Typing';
import * as Value from '#src/Value';
import {
  type Placed,
  chip,
  common,
  connection,
  icon,
  keysOf,
  nameOf,
  placedOf,
  typeTextOf,
  wireNameOf,
} from '#src/ViewParts';

/** The styles of the properties of the selection. Every length and color comes from `stylex.env`, which the Vite config works out with Falkara Presentation. */
const styles = stylex.create({
  portLabel: {
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
    fontWeight: 600,
  },
  // A type as the wires solve it, in the type of code on the ground with rounded corners, broken anywhere rather than pushed past the panel.
  typeText: {
    justifySelf: 'start',
    paddingBlock: 2,
    paddingInline: stylex.env.space.one,
    borderRadius: stylex.env.space.half,
    backgroundColor: stylex.env.color.ground,
    color: stylex.env.color.text,
    fontFamily: stylex.env.font.mono,
    fontVariantNumeric: 'tabular-nums',
    fontSize: stylex.env.fontSize.small,
    overflowWrap: 'anywhere',
  },
  // A part of a panel that opens and closes, named as a section is, its marker kept, as no chevron takes its place.
  fold: {
    color: {
      default: stylex.env.color.mutedText,
      ':hover': stylex.env.color.text,
    },
    fontFamily: stylex.env.font.mono,
    fontSize: `calc(${stylex.env.fontSize.small} * 0.9)`,
    fontWeight: 500,
    letterSpacing: '0.08em',
    textTransform: 'uppercase',
    cursor: 'pointer',
    userSelect: 'none',
    outlineColor: stylex.env.color.accent,
    outlineOffset: 2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  description: {
    marginBlockStart: stylex.env.space.half,
    marginBlockEnd: 0,
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
  },
  // A deletion is said in the danger, on nothing until the pointer is over it, and then on the wash.
  danger: {
    backgroundColor: {
      default: 'transparent',
      ':hover': stylex.env.color.wash,
    },
    boxShadow: `inset 0 0 0 1px ${stylex.env.color.danger}`,
    color: stylex.env.color.danger,
  },
  // The connection of a port, set in under the name of the port, its parts spaced by the spaces of its arrow alone.
  linkRow: {
    gap: 0,
    fontSize: stylex.env.fontSize.small,
  },
  // A type in the inspector, cut to two lines, its whole in its title.
  typeClamp: {
    display: '-webkit-box',
    overflow: 'hidden',
    WebkitBoxOrient: 'vertical',
    WebkitLineClamp: 2,
  },
  // The head of the properties of a box: its chip and the field of its name in a row.
  head: {
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.one,
    marginBlockStart: stylex.env.space.one,
  },
  nameField: {
    flexGrow: 1,
    marginBlockStart: 0,
  },
  // The name of a box, written in the serif of names, as large as the title of a panel.
  nameInput: {
    fontFamily: stylex.env.font.serif,
    fontSize: stylex.env.fontSize.heading,
    fontWeight: 600,
    letterSpacing: '-0.01em',
  },
  // What is typed into a field, a coordinate, a part of a value or a text of Lean, in the mono, its figures of one width.
  typedInput: {
    fontFamily: stylex.env.font.mono,
    fontVariantNumeric: 'tabular-nums',
  },
  // The label of a field, above it, quiet and small, as every label of the inspector is.
  fieldLabel: {
    marginBlock: 0,
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
    fontWeight: 600,
  },
  fieldError: {
    marginBlock: 0,
    color: stylex.env.color.danger,
    fontSize: stylex.env.fontSize.small,
  },
  // Two fields side by side, as the coordinates of a box and the numerator and the denominator of a rational number.
  pair: {
    display: 'grid',
    gridTemplateColumns: '1fr 1fr',
    gap: stylex.env.space.one,
  },
  // The fields of the value of a parameter, a group named by the parameter, which draws no frame of its own, so that it reads as the other fields do.
  values: {
    display: 'grid',
    minWidth: 0,
    marginInline: 0,
    marginBlockStart: stylex.env.space.oneAndHalf,
    marginBlockEnd: 0,
    padding: 0,
    borderWidth: 0,
  },
  // The name of the parameter over the fields of its value, laid out as the label of a field is.
  legend: {
    padding: 0,
  },
  // A field of a boolean: its checkbox and then its label in one row, the label a target of the checkbox as well.
  checkField: {
    display: 'flex',
    alignItems: 'center',
    gap: stylex.env.space.one,
    marginBlockStart: stylex.env.space.oneAndHalf,
  },
  // A checkbox is a field: a square sunk into its panel, on the ground, edged by the border, with a ring of the accent under the keyboard's focus; ticked, it is filled with the accent and its tick drawn in the panel.
  checkbox: {
    display: 'grid',
    flexShrink: 0,
    placeItems: 'center',
    boxSizing: 'border-box',
    width: 20,
    height: 20,
    padding: 0,
    borderWidth: 1,
    borderStyle: 'solid',
    borderColor: {
      default: stylex.env.color.border,
      ':is([data-checked])': stylex.env.color.accent,
    },
    borderRadius: stylex.env.space.half,
    backgroundColor: {
      default: stylex.env.color.ground,
      ':is([data-checked])': stylex.env.color.accent,
    },
    color: stylex.env.color.ground,
    cursor: 'pointer',
    outlineColor: stylex.env.color.accent,
    outlineOffset: 2,
    outlineStyle: { default: 'none', ':focus-visible': 'solid' },
    outlineWidth: 2,
  },
  // The label of a checkbox, after it, quiet and small as every label of the inspector is, which a click ticks too.
  checkLabel: {
    cursor: 'pointer',
  },
  // A button that adds a value to the opening of a stream or removes one, set off from the fields around it.
  valueAction: {
    justifySelf: 'start',
    marginBlockStart: stylex.env.space.one,
  },
  portEntry: {
    marginBlockStart: stylex.env.space.one,
  },
  portLine: {
    display: 'grid',
    gap: 2,
    marginBlock: 0,
  },
  quietLine: {
    marginBlock: stylex.env.space.half,
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
  },
  // The back control, at the start of the view, quiet.
  back: {
    gap: stylex.env.space.half,
    marginInlineStart: `calc(${stylex.env.space.one} * -1)`,
    color: stylex.env.color.mutedText,
    fontSize: stylex.env.fontSize.small,
  },
  // The actions of a view in a row at its bottom, apart from what is above them.
  actions: {
    display: 'flex',
    flexWrap: 'wrap',
    gap: stylex.env.space.one,
    marginBlockStart: stylex.env.space.three,
  },
  field: {
    display: 'grid',
    gap: stylex.env.space.half,
    marginBlockStart: stylex.env.space.oneAndHalf,
  },
  // The texts of Lean and Effect stand apart from the fields above them.
  source: {
    marginBlockStart: stylex.env.space.two,
  },
  // A text of Lean or Effect as it is written, every line whole, on the ground with rounded corners, as the design file is: a line longer than the panel scrolls rather than break within a name, and a text longer than the block scrolls within it.
  code: {
    maxBlockSize: '16rem',
    marginBlock: stylex.env.space.one,
    padding: stylex.env.space.oneAndHalf,
    overflow: 'auto',
    borderRadius: stylex.env.space.one,
    backgroundColor: stylex.env.color.ground,
    fontFamily: stylex.env.font.mono,
    fontVariantNumeric: 'tabular-nums',
    fontSize: stylex.env.fontSize.small,
    whiteSpace: 'pre',
    tabSize: 2,
  },
});

/** The term of a box as the last check of the design gave it; or why there is none to show: the design was never checked, is being checked, changed since, or its check failed, Lean checked a diagram of signals as one machine, as the checker of production does, or Lean gave the box no term. */
const checkedTermOf = (model: EditorModel, id: string): Result.Result<Diagnostics.Term, string> =>
  model.check === null
    ? Result.fail('Not checked yet.')
    : model.check._tag === 'Checking'
      ? Result.fail('Checking the design with Lean.')
      : isStale(model)
        ? Result.fail('Changed since the last check.')
        : model.check._tag === 'Failed'
          ? Result.fail('The last check failed.')
          : Result.fromOption(
              Record.get(model.check.diagnostics.terms, id),
              Function.constant(
                model.check.diagnostics.run === undefined
                  ? 'Lean gave this box no term.'
                  : 'Lean checked the diagram as one machine, which gives this box no term of its own.',
              ),
            );

/** The first elements the stream of a box gave as the last run of the design took them, if the design was run and has not changed since in a way Lean reads, and the box is a stream. */
const outputsOf = (model: EditorModel, id: string): Option.Option<ReadonlyArray<string>> =>
  model.check?._tag === 'Checked' && !isStale(model) && model.check.outputs !== null
    ? Record.get(model.check.outputs, id)
    : Option.none();

/** A text of Lean or Effect as it is written, read-only, in a region of its own that scrolls both ways and takes focus, so that the keyboard scrolls it too, named by what the text is. */
const codeBlock = EditorDef.fragment((h, key: string, label: string, text: string) =>
  styled(
    h.pre.key(key).attrs({ role: 'group', tabindex: '0', 'aria-label': label }),
    styles.code,
  ).children(text),
);

/** The first elements that a box gave in the last run of the design, under a heading of their own, as the run is what the person looks for after Run. */
const runPanel = EditorDef.fragment((h, name: string, outputs: ReadonlyArray<string>) => [
  styled(h.h3.key('run'), common.subheading).children('Run'),
  styled(h.p.key('outputs-note'), styles.description).children(
    `The first ${outputs.length} elements that the last run gave:`,
  ),
  codeBlock(h, 'outputs', `Outputs of ${name} in Effect`, outputs.join(', ')),
]);

/** The texts of the primitive of a box in Lean and in Effect: the definition and the signature the primitive is declared by, always, and the term the kernel of Lean checked for the box and the expression the program `design` writes for it, after a check of the design as it stands, else one note of why there are none. The editor writes no term itself, as the checker and the program of the design are the ones that give them. */
const sourcePanel = EditorDef.fragment(
  (
    h,
    name: string,
    primitive: Palette.Primitive,
    checked: Result.Result<Diagnostics.Term, string>,
    type: Option.Option<string>,
  ) =>
    styled(h.details.key('lean'), styles.source).children(
      styled(h.summary, styles.fold).children('Lean and Effect'),
      styled(h.h4, common.subheading).children('Lean'),
      codeBlock(h, 'definition', `Definition of ${primitive.title} in Lean`, primitive.source.lean),
      Result.match(checked, {
        onFailure: () => [],
        onSuccess: (term) => [
          ...Option.toArray(
            Option.map(type, (type) =>
              styled(h.p.key('type'), styles.description).children(`Type: ${type}`),
            ),
          ),
          codeBlock(h, 'term', `Checked term of ${name} in Lean`, term.lean),
        ],
      }),
      styled(h.h4, common.subheading).children('Effect'),
      codeBlock(
        h,
        'signature',
        `Signature of ${primitive.title} in Effect`,
        primitive.source.effect,
      ),
      Result.match(checked, {
        onFailure: (note) => [styled(h.p.key('term-note'), styles.description).children(note)],
        onSuccess: (term) => [
          codeBlock(h, 'expression', `Expression of ${name} in Effect`, term.effect),
        ],
      }),
    ),
);

/** A field of the inspector, which writes a draft of a key that the design takes as Enter is pressed or focus leaves it, and that Escape gives up: its label above it, which a click on focuses the field, and beside it why its text is no value the design takes, or what Lean refuses of it. A field of a number steps by a step of the grid on the arrow keys up and down, and by four with Shift. */
const draftField = EditorDef.fragment(
  (
    h,
    model: EditorModel,
    key: string,
    label: string,
    value: string,
    options: {
      readonly number?: boolean;
      readonly refused?: ReadonlyArray<string>;
      readonly unseenLabel?: boolean;
      readonly style?: Style;
      readonly name?: boolean;
    } = {},
  ) => {
    const text = model.draft?.key === key ? model.draft.value : value;
    const why = [...Option.toArray(invalidOf(key, text)), ...(options.refused ?? [])];
    return Field(h, {
      key,
      props: { invalid: why.length > 0 },
      view: (field) =>
        styled(field.root(h.div), styles.field, options.style).children(
          styled(
            field.label(h.label),
            styles.fieldLabel,
            options.unseenLabel === true && common.unseen,
          ).children(label),
          styled(
            Input(h, {
              element: field
                .control(h.input)
                .attrs({ inputmode: options.number === true ? 'numeric' : undefined })
                .on('focusout', EditorMessage.SubmittedDraft())
                .on(
                  'keydown',
                  ({ key: pressed, shift }) =>
                    pressed === 'Enter'
                      ? EditorMessage.SubmittedDraft()
                      : pressed === 'Escape'
                        ? EditorMessage.RevertedDraft()
                        : options.number === true &&
                            (pressed === 'ArrowUp' || pressed === 'ArrowDown')
                          ? EditorMessage.SteppedDraft({
                              key,
                              delta:
                                (pressed === 'ArrowUp' ? 1 : -1) *
                                (shift ? Geometry.largeStep : Geometry.gridStep),
                            })
                          : undefined,
                  { preventDefault: true },
                ),
              props: { value: text },
              onUpdate: ({ value: written }) => EditorMessage.UpdatedDraft({ key, value: written }),
            }),
            common.control,
            options.name === true ? styles.nameInput : styles.typedInput,
          ),
          Option.match(Option.fromNullishOr(field.error(h.p)), {
            onNone: () => [],
            onSome: (error) => [
              styled(error.attr('role', undefined), styles.fieldError).children(why.join(' ')),
            ],
          }),
        ),
    });
  },
);

/** The back control of a view of the selection, which goes back to the outline, as Escape does. */
export const back = EditorDef.fragment((h) =>
  styled(
    Button(h, { element: h.button.key('back'), onPress: EditorMessage.ClickedBack() }).attrs({
      title: 'Back to the outline (Esc)',
    }),
    common.button,
    common.square,
    common.flat,
    styles.back,
  ).children(icon(h, Glyph.controls.back), 'Outline'),
);

/** The actions of the selected boxes at the bottom of their view, duplicate and delete, each with its key in its title. */
export const boxActions = EditorDef.fragment((h, count: number) =>
  styled(h.div.key('actions'), styles.actions).children(
    styled(
      Button(h, {
        element: h.button.key('duplicate'),
        onPress: EditorMessage.ClickedDuplicate(),
      }).attrs({
        title: `Duplicate (${keysOf.duplicate})`,
      }),
      common.button,
    ).children(count > 1 ? `Duplicate ${count} boxes` : 'Duplicate'),
    styled(
      Button(h, { element: h.button.key('delete'), onPress: EditorMessage.ClickedDelete() }).attrs({
        title: `Delete (${keysOf.delete})`,
      }),
      common.button,
      styles.danger,
    ).children(count > 1 ? `Delete ${count} boxes` : 'Delete'),
  ),
);

/** A part of the fields of a value: a rational number, by the path of its parts in the value, the label of its fields and the number where the value has one; a boolean, by its path, the label of its checkbox and the boolean where the value has one; the removal of a value of the opening of a stream, by its index; or the addition of one. */
type Part =
  | {
      readonly _tag: 'Rational';
      readonly path: ReadonlyArray<string>;
      readonly label: string;
      readonly value: Option.Option<Rational.Rational>;
    }
  | {
      readonly _tag: 'Boolean';
      readonly path: ReadonlyArray<string>;
      readonly label: string;
      readonly value: Option.Option<boolean>;
    }
  | { readonly _tag: 'Remove'; readonly index: number }
  | { readonly _tag: 'Add' };

/** The parts of the fields of a value of a type, in the order they are shown, from the value where the box has one, at a path of the parts and under a label: a rational number is one part, and so is a boolean; a pair the parts of its first component and then of its second; and a stream every value of its opening, each with its removal, then the value it goes on with, labelled After, then the addition of a value to its opening. A type of no value has none. */
const partsOf = (
  type: Palette.Type,
  value: Option.Option<Value.Value>,
  path: ReadonlyArray<string>,
  label: string,
): ReadonlyArray<Part> =>
  type._tag === 'Rational'
    ? [{ _tag: 'Rational', path, label, value: Option.filter(value, Rational.isRational) }]
    : type._tag === 'Boolean'
      ? [{ _tag: 'Boolean', path, label, value: Option.filter(value, Predicate.isBoolean) }]
      : type._tag === 'Product'
        ? [
            ...partsOf(
              type.first,
              Option.flatMap(value, (pair) =>
                !Predicate.isBoolean(pair) && 'first' in pair
                  ? Option.some(pair.first)
                  : Option.none(),
              ),
              [...path, 'first'],
              `${label} first`,
            ),
            ...partsOf(
              type.second,
              Option.flatMap(value, (pair) =>
                !Predicate.isBoolean(pair) && 'second' in pair
                  ? Option.some(pair.second)
                  : Option.none(),
              ),
              [...path, 'second'],
              `${label} second`,
            ),
          ]
        : type._tag === 'Stream'
          ? [
              ...Option.match(
                Option.flatMap(value, (stream) =>
                  !Predicate.isBoolean(stream) && 'opening' in stream
                    ? Option.some(stream.opening)
                    : Option.none(),
                ),
                { onNone: () => [], onSome: (opening) => opening },
              ).flatMap((element, index): ReadonlyArray<Part> => [
                { _tag: 'Remove', index },
                ...partsOf(
                  type.element,
                  Option.some(element),
                  [...path, 'opening', `${index}`],
                  `value ${index + 1}`,
                ),
              ]),
              ...partsOf(
                type.element,
                Option.flatMap(value, (stream) =>
                  !Predicate.isBoolean(stream) && 'rest' in stream
                    ? Option.some(stream.rest)
                    : Option.none(),
                ),
                [...path, 'rest'],
                'after',
              ),
              { _tag: 'Add' },
            ]
          : [];

/** The properties of the selected box: the back control, its chip and its name to write, the primitive it is in quieter text with what it makes, what Lean refuses of it in full, its settings, the parameters of its primitive, each in the fields of its type, and where it lies, each a field of its own, its ports, each with its type and what it is wired to, which a click selects, its texts in Lean and Effect, and its actions. */
export const boxProperties = EditorDef.fragment((h, model: EditorModel, found: Placed) => {
  const { box, primitive } = found;
  const placed = model.design.boxes.map(placedOf(model.design, isExpert(model)));
  const name = nameOf(placed, box.id);
  const substitution = Result.getOrElse(Typing.solve(model.design, isExpert(model)), () =>
    HashMap.empty<string, Palette.Type>(),
  );
  const refusals = problemsOf(model).filter((refusal) => refusal.box === box.id);
  const diagnostics = diagnosticsOf(model);
  // A connection of a port, which selects its wire and brings both its ends into view.
  const wireButton = (wire: Design.Wire, sends: boolean) =>
    styled(
      Button(h, {
        element: h.button.key(`${wire.to.box}:${wire.to.port}`),
        onPress: EditorMessage.ClickedEntity({ entity: { _tag: 'Wire', to: wire.to } }),
      }).attrs({ title: wireNameOf(placed, wire) }),
      common.row,
      styles.linkRow,
    ).children(
      sends
        ? connection(h, wire.from.port, '→', nameOf(placed, wire.to.box), wire.to.port)
        : connection(h, wire.to.port, '←', nameOf(placed, wire.from.box), wire.from.port),
    );
  return [
    back(h),
    styled(h.div.key('head'), styles.head).children(
      chip(h, box),
      draftField(h, model, `name:${box.id}`, 'Name', name, {
        unseenLabel: true,
        style: styles.nameField,
        name: true,
      }),
    ),
    styled(h.p.key('kind'), common.kind).children(`${primitive.title} · ${primitive.name}`),
    primitive.description === ''
      ? []
      : [styled(h.p.key('description'), common.clamped).children(primitive.description)],
    refusals.map((refusal, index) =>
      styled(h.p.key(`problem:${index}`), common.problem).children(refusal.message),
    ),
    styled(h.h3.key('settings'), common.subheading).children('Settings'),
    primitive.parameters.flatMap(({ name: parameter, type: stated }) => {
      // The type of the parameter as the wires solve it.
      const type = Typing.apply(substitution, Typing.rename(box.id, primitive, stated));
      const refused = refusals
        .filter((refusal) => refusal.parameter === parameter)
        .map(() => 'Lean refuses it, as said above.');
      const parts = partsOf(type, Option.fromNullishOr(box.values?.[parameter]), [], '');
      // A value is written in the fields of its type; a text of Lean only where the checker elaborates one, or where the parameter takes no value, as a function, which only a text gives; a value whose type no wire fixes yet waits for one.
      const typed = Value.isValueType(type);
      const text = isExpert(model) || !(typed || type._tag === 'Variable');
      return [
        ...(typed
          ? [
              styled(h.fieldset.key(`values:${parameter}`), styles.values).children(
                styled(h.legend, styles.fieldLabel, styles.legend).children(parameter),
                parts.map((part, index) =>
                  part._tag === 'Rational'
                    ? styled(h.div.key(part.path.join('.')), styles.pair).children(
                        (['numerator', 'denominator'] as const).map((side) =>
                          draftField(
                            h,
                            model,
                            `value:${box.id}:${parameter}:${[...part.path, side].join('.')}`,
                            `${part.label} ${side}`
                              .trim()
                              .replace(/^./, (first) => first.toUpperCase()),
                            Option.match(part.value, {
                              onNone: () => '',
                              onSome: (rational) => `${rational[side]}`,
                            }),
                            {
                              refused:
                                index === parts.findIndex(({ _tag }) => _tag === 'Rational') &&
                                side === 'numerator'
                                  ? refused
                                  : [],
                            },
                          ),
                        ),
                      )
                    : part._tag === 'Boolean'
                      ? Field(h, {
                          key: `check:${box.id}:${parameter}:${part.path.join('.')}`,
                          props: {},
                          view: (field) =>
                            styled(field.root(h.div), styles.checkField).children(
                              Checkbox(h, {
                                props: { checked: Option.getOrElse(part.value, () => false) },
                                onEmit: {
                                  Toggled: ({ checked }) =>
                                    EditorMessage.ToggledValue({
                                      box: box.id,
                                      parameter,
                                      path: part.path,
                                      checked,
                                    }),
                                },
                                view: (checkbox) =>
                                  styled(
                                    // Named by its label by id as well, as the locators of Effect UI name a button by no `for` of a label.
                                    checkbox
                                      .root(field.control(h.button))
                                      .attr(
                                        'aria-labelledby',
                                        `check:${box.id}:${parameter}:${part.path.join('.')}:label`,
                                      ),
                                    styles.checkbox,
                                  ).children(checkbox.checked ? icon(h, Glyph.controls.check) : []),
                              }),
                              styled(
                                field
                                  .label(h.label)
                                  .attr(
                                    'id',
                                    `check:${box.id}:${parameter}:${part.path.join('.')}:label`,
                                  ),
                                styles.fieldLabel,
                                styles.checkLabel,
                              ).children(
                                (part.label.trim() === '' ? parameter : part.label.trim()).replace(
                                  /^./,
                                  (first) => first.toUpperCase(),
                                ),
                              ),
                            ),
                        })
                      : part._tag === 'Remove'
                        ? styled(
                            Button(h, {
                              element: h.button.key(`remove:${part.index}`),
                              onPress: EditorMessage.ClickedRemoveValue({
                                box: box.id,
                                parameter,
                                index: part.index,
                              }),
                            }),
                            common.button,
                            common.flat,
                            styles.valueAction,
                          ).children(`Remove value ${part.index + 1}`)
                        : styled(
                            Button(h, {
                              element: h.button.key('add'),
                              onPress: EditorMessage.ClickedAddValue({ box: box.id, parameter }),
                            }),
                            common.button,
                            styles.valueAction,
                          ).children('Add value'),
                ),
              ),
            ]
          : []),
        ...(text
          ? [
              draftField(
                h,
                model,
                `parameter:${box.id}:${parameter}`,
                typed ? `${parameter} in Lean` : parameter,
                box.parameters[parameter] ?? '',
                { refused: typed ? [] : refused },
              ),
            ]
          : []),
        ...(!typed && !text
          ? [
              styled(h.div.key(`waiting:${parameter}`), styles.field).children(
                styled(h.p, styles.fieldLabel).children(parameter),
                styled(h.p, styles.quietLine).children('Takes a value once a wire gives its type.'),
              ),
            ]
          : []),
      ];
    }),
    styled(h.div.key('position'), styles.pair).children(
      draftField(h, model, `x:${box.id}`, 'X', String(box.position.x), { number: true }),
      draftField(h, model, `y:${box.id}`, 'Y', String(box.position.y), { number: true }),
    ),
    styled(h.h3.key('ports'), common.subheading).children('Ports'),
    [
      ...primitive.inputs.map((port) => ({ port, side: 'Input' as const })),
      ...primitive.outputs.map((port) => ({ port, side: 'Output' as const })),
    ].map(({ port, side }) => {
      const wires = model.design.wires.filter((wire) =>
        side === 'Input'
          ? wire.to.box === box.id && wire.to.port === port.name
          : wire.from.box === box.id && wire.from.port === port.name,
      );
      return styled(h.div.key(`${side}:${port.name}`), styles.portEntry).children(
        styled(h.p, styles.portLine).children(
          styled(h.span, styles.portLabel).children(`${side} ${port.name}`),
          styled(h.span, common.unseen).children(': '),
          styled(
            h.code.attr('title', typeTextOf(substitution, box, primitive, port)),
            styles.typeText,
            styles.typeClamp,
          ).children(typeTextOf(substitution, box, primitive, port)),
        ),
        wires.length === 0
          ? styled(h.p, styles.quietLine).children('Not connected')
          : wires.map((wire) => wireButton(wire, side === 'Output')),
      );
    }),
    ...Option.match(outputsOf(model, box.id), {
      onNone: () => [],
      onSome: (outputs) => runPanel(h, name, outputs),
    }),
    // A box of the plumbing but the product has no text in Lean or Effect, as no declaration of the theory states it; the product is the one of Mathlib.
    ...(Palette.categoryOf(primitive) === 'signals'
      ? []
      : [
          sourcePanel(
            h,
            name,
            primitive,
            checkedTermOf(model, box.id),
            Option.flatMap(diagnostics, (diagnostics) => Record.get(diagnostics.types, box.id)),
          ),
        ]),
    boxActions(h, 1),
  ];
});

/** The properties of the selected wire: the back control, what it carries, its two ends, each a row that selects its box, what Lean refuses of the input it enters, and its deletion. */
export const wireProperties = EditorDef.fragment((h, model: EditorModel, wire: Design.Wire) => {
  const placed = model.design.boxes.map(placedOf(model.design, isExpert(model)));
  const substitution = Result.getOrElse(Typing.solve(model.design, isExpert(model)), () =>
    HashMap.empty<string, Palette.Type>(),
  );
  const carried = Option.getOrElse(
    Option.flatMap(
      Array.findFirst(placed, ({ box }) => box.id === wire.from.box),
      ({ box, primitive }) =>
        Option.map(
          Array.findFirst(primitive.outputs, (port) => port.name === wire.from.port),
          (port) => typeTextOf(substitution, box, primitive, port),
        ),
    ),
    () => 'a type the palette does not state',
  );
  const end = (label: string, id: string, port: string) =>
    Option.match(
      Array.findFirst(placed, ({ box }) => box.id === id),
      {
        onNone: () => [],
        onSome: ({ box }) => [
          styled(h.p.key(`${label}:label`), styles.fieldLabel).children(label),
          styled(
            Button(h, {
              element: h.button.key(label),
              onPress: EditorMessage.ClickedEntity({ entity: { _tag: 'Box', id } }),
            }),
            common.row,
            styles.linkRow,
          ).children(
            chip(h, box),
            styled(h.span, common.cut).children(nameOf(placed, id)),
            styled(h.span, common.quiet, common.keep).children(`: ${port}`),
          ),
        ],
      },
    );
  return [
    back(h),
    styled(h.h2.key('title'), common.title).children('Wire'),
    styled(h.p.key('kind'), common.kind).children(wireNameOf(placed, wire)),
    styled(h.p.key('carried'), common.clamped)
      .attr('title', carried)
      .children('Carries ', styled(h.code, styles.typedInput).children(carried)),
    problemsOf(model)
      .filter((refusal) => refusal.box === wire.to.box && refusal.port === wire.to.port)
      .map((refusal, index) =>
        styled(h.p.key(`problem:${index}`), common.problem).children(refusal.message),
      ),
    styled(h.h3.key('ends'), common.subheading).children('Ends'),
    end('From', wire.from.box, wire.from.port),
    end('To', wire.to.box, wire.to.port),
    styled(h.div.key('actions'), styles.actions).children(
      styled(
        Button(h, {
          element: h.button.key('delete'),
          onPress: EditorMessage.ClickedRemoveWire({ box: wire.to.box, port: wire.to.port }),
        }).attrs({
          'aria-label': `Delete the wire ${wireNameOf(placed, wire)}`,
          title: `Delete (${keysOf.delete})`,
        }),
        common.button,
        styles.danger,
      ).children('Delete'),
    ),
  ];
});

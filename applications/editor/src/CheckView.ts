import * as stylex from '@stylexjs/stylex';
import { Option } from 'effect';
import { Button } from 'effect/ui/kit';

import { EditorDef, EditorMessage, type EditorModel, isStale } from '#src/EditorDefinition';
import * as Glyph from '#src/Glyph';
import { styled } from '#src/Styled';
import { common, icon, keysOf } from '#src/ViewParts';

/** The styles of the chip of the check. Every length and color comes from `stylex.env`, which the Vite config works out with Falkara Presentation. */
const styles = stylex.create({
  // The chip of the check, a ghost on its cluster, which says how the last check stands: nothing under it at rest, so that the edge of the cluster is the one line of the bar and Run its one fill, and under the pointer a film of the text, thicker while it is pressed, which darkens the raised surface in the light scheme and lightens it in the dark, as the wash is as light as the raised surface in the dark; in the danger where Lean found problems, as the warning tells them besides the color.
  chip: {
    backgroundColor: {
      default: 'transparent',
      ':hover': `color-mix(in oklch, ${stylex.env.color.text} 8%, transparent)`,
      ':active': `color-mix(in oklch, ${stylex.env.color.text} 12%, transparent)`,
    },
    fontVariantNumeric: 'tabular-nums',
  },
  chipProblem: {
    color: stylex.env.color.danger,
  },
  // No problems, while it is the result of the design as it stands, in the green of what Lean has proved, the one green of the editor, with its tick besides the color.
  chipProved: {
    color: stylex.env.color.proved,
  },
  // A result of an earlier design: a dot at the end of the chip, so that it reads as no longer current by a shape besides its title.
  staleDot: {
    flexShrink: 0,
    width: 6,
    height: 6,
    borderRadius: '50%',
    backgroundColor: 'currentColor',
    opacity: 0.6,
  },
});

/** Says how the last check of the design stands, as the status of the canvas announces it: checking or running, accepted, and run where it was, refused with the count of the refusals, failed with the reason, or changed since; nothing while the design was never checked. */
export const checkStatusOf = (model: EditorModel): Option.Option<string> =>
  model.check === null
    ? Option.none()
    : model.check._tag === 'Checking'
      ? Option.some(model.check.run ? 'Running the design.' : 'Checking the design with Lean.')
      : isStale(model)
        ? Option.some('Changed since the last check.')
        : model.check._tag === 'Failed'
          ? Option.some(`The check failed: ${model.check.reason}`)
          : model.check.diagnostics.accepted
            ? Option.some(
                model.check.outputs === null
                  ? 'Lean accepts the design.'
                  : 'Lean accepts the design, and its program ran.',
              )
            : Option.some(
                `Lean refuses the design: ${model.check.diagnostics.refusals.length} ${model.check.diagnostics.refusals.length === 1 ? 'refusal' : 'refusals'}.`,
              );

/**
 * The chip of the check, which says how the last check of the design stands and is its one control. A check of a typical design takes Lean about two seconds once it is warm and ten as it starts, far more than a check after every change could take without lagging the person, so the check runs only when asked, and the chip keeps its last result: Check while the design was never checked; the work going on while it is checked; No problems where Lean accepts it, in the green of what is proved while it is the result of the design as it stands; the count of the problems where Lean refuses it, in the danger with the warning, which steps through them; and Check failed where no answer came. Where the design changed since that result, the chip keeps saying it, with a dot that marks it as of an earlier design, and checks again.
 */
export const checkChip = EditorDef.fragment((h, model: EditorModel) => {
  const stale = isStale(model);
  const again = `Check again (${keysOf.check})`;
  const changed = 'The design changed since this result.';
  const [label, glyph, title, message, problem] =
    model.check?._tag === 'Checking'
      ? (['Checking…', null, 'Lean is checking the design', null, false] as const)
      : model.check?._tag === 'Checked' && model.check.diagnostics.refusals.length > 0
        ? ([
            `${model.check.diagnostics.refusals.length} ${model.check.diagnostics.refusals.length === 1 ? 'problem' : 'problems'}`,
            Glyph.controls.warning,
            stale ? `${changed} ${again}` : 'Step to the next problem',
            stale ? EditorMessage.ClickedCheck() : EditorMessage.ClickedProblems(),
            true,
          ] as const)
        : model.check?._tag === 'Checked'
          ? ([
              'No problems',
              Glyph.controls.check,
              stale ? `${changed} ${again}` : `Lean accepts the design. ${again}`,
              EditorMessage.ClickedCheck(),
              false,
            ] as const)
          : model.check?._tag === 'Failed'
            ? ([
                'Check failed',
                Glyph.controls.warning,
                `${model.check.reason} ${again}`,
                EditorMessage.ClickedCheck(),
                true,
              ] as const)
            : ([
                'Check',
                Glyph.controls.check,
                `Check the design with Lean (${keysOf.check})`,
                EditorMessage.ClickedCheck(),
                false,
              ] as const);
  return styled(
    Button(h, {
      props: { disabled: message === null, focusableWhenDisabled: true },
      onPress: message ?? EditorMessage.ClickedCheck(),
    }).attrs({ title, 'aria-keyshortcuts': 'Shift+Meta+Enter Shift+Control+Enter' }),
    common.button,
    common.square,
    styles.chip,
    common.snug,
    problem && styles.chipProblem,
    model.check?._tag === 'Checked' &&
      model.check.diagnostics.refusals.length === 0 &&
      !stale &&
      styles.chipProved,
  ).children(
    glyph === null ? styled(h.span.attr('aria-hidden', 'true'), common.spinner) : icon(h, glyph),
    label,
    stale && model.check?._tag !== 'Checking'
      ? [
          styled(
            h.span.key('changed').attrs({ role: 'img', 'aria-label': changed }),
            styles.staleDot,
          ),
        ]
      : [],
  );
});

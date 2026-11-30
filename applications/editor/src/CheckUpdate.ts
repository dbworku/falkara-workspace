import { Command } from '@effect/ui';
import { Effect, Option, Schema } from 'effect';
import { HttpClient, HttpClientRequest, HttpClientResponse } from 'effect/http';

import { withProblem, withToast } from '#src/Changes';
import * as Design from '#src/Design';
import * as Diagnostics from '#src/Diagnostics';
import { EditorDef, EditorMessage } from '#src/EditorDefinition';
import * as Palette from '#src/Palette';
import * as Run from '#src/Run';

/** The Command that has a checker check a design, and run its program where it is to: it posts the design file to `/design/check`, which the checker answers with the diagnostics of the design, or to `/design/run`, which the development server answers with the diagnostics and the first elements of every stream of the program, and says what came back, or why nothing did. The design goes by a name, the name of its file without its extensions where that is a name the checker takes, a letter and then letters, digits and underscores, 64 at most, so that its diagnostics name it as its file does. It reaches the checker through the HTTP client of Effect, so that a test gives it diagnostics of its own. */
export class CheckDesign extends Command.Service<CheckDesign>()('editor/CheckDesign', {
  args: { design: Design.Design, run: Schema.Boolean, file: Schema.NullOr(Schema.String) },
  success: EditorMessage,
}) {
  /** The Command over the HTTP client of Effect, whose answer must have a status of success and be the answer of the development server or the diagnostics alone, as the checker of production answers, which give no outputs. */
  static readonly layer = this.toLayer(
    Effect.gen(function* () {
      const client = (yield* HttpClient.HttpClient).pipe(HttpClient.filterStatusOk);
      return ({ design, run, file }) =>
        Schema.encodeEffect(Design.DesignJson)(design).pipe(
          Effect.flatMap((json) =>
            client.execute(
              HttpClientRequest.post(run ? '/design/run' : '/design/check').pipe(
                HttpClientRequest.bodyText(json, 'application/json'),
                (request) =>
                  Option.match(
                    Option.filter(Option.fromNullishOr(file?.split('.')[0]), (name) =>
                      /^[A-Za-z][A-Za-z0-9_]{0,63}$/.test(name),
                    ),
                    {
                      onNone: () => request,
                      onSome: (name) => HttpClientRequest.setUrlParam(request, 'name', name),
                    },
                  ),
              ),
            ),
          ),
          Effect.flatMap(HttpClientResponse.schemaBodyJson(Diagnostics.Answered)),
          Effect.matchEffect({
            onSuccess: (answer) =>
              'diagnostics' in answer
                ? Effect.succeed(EditorMessage.SucceededCheckDesign(answer))
                : // The checker of production gives the run of a diagram it accepts, which the editor runs where the design is to run, and checks against the kernel of Lean.
                  Option.match(
                    Option.filter(Option.fromNullishOr(answer.run), () => run),
                    {
                      onNone: () =>
                        Effect.succeed(
                          EditorMessage.SucceededCheckDesign({
                            diagnostics: answer,
                            outputs: null,
                          }),
                        ),
                      onSome: (given) =>
                        Run.run(design, given).pipe(
                          Effect.match({
                            onSuccess: (outputs) =>
                              EditorMessage.SucceededCheckDesign({
                                diagnostics: answer,
                                outputs: Run.outputsOf(design, outputs),
                              }),
                            onFailure: (fault) =>
                              EditorMessage.FaultedRunDesign({
                                diagnostics: answer,
                                fault: fault.reason,
                              }),
                          }),
                        ),
                    },
                  ),
            onFailure: (error) =>
              Effect.succeed(EditorMessage.FailedCheckDesign({ reason: error.message })),
          }),
        );
    }),
  );

  /** The Command over diagnostics and outputs given in place of the checker and the program, which it answers every design with, the outputs only where the design is run, for a test. */
  static readonly layerTest = (
    diagnostics: Diagnostics.Diagnostics,
    outputs: Diagnostics.Outputs = {},
  ) =>
    this.toLayer(({ run }) =>
      Effect.succeed(
        EditorMessage.SucceededCheckDesign({ diagnostics, outputs: run ? outputs : null }),
      ),
    );

  /** The Command over diagnostics given in place of the checker, whose every run is at fault for a reason, as a run that differs from the kernel of Lean is, for a test. */
  static readonly layerFaulted = (diagnostics: Diagnostics.Diagnostics, fault: string) =>
    this.toLayer(({ run }) =>
      Effect.succeed(
        run
          ? EditorMessage.FaultedRunDesign({ diagnostics, fault })
          : EditorMessage.SucceededCheckDesign({ diagnostics, outputs: null }),
      ),
    );
}

/** The update of the check: a check or a run asked for and stopped, its outcome, its problems stepped through, and what the checker offers. */
export const checkUpdate = {
  // The run is given up: its request is interrupted, and the check it was making forgotten.
  ClickedStop: EditorDef.update('ClickedStop', ($) =>
    $.model.check?._tag !== 'Checking'
      ? $.model
      : $.evolve({ check: null, ...withToast($.model, 'success', 'Stopped the run.') }).run(
          Command.interrupt(CheckDesign),
        ),
  ),
  ClickedProblems: EditorDef.update('ClickedProblems', ($) => withProblem($.model)),
  // The design as it stands goes to the checker; a check still running is left to finish, as the button waits for it.
  ClickedCheck: EditorDef.update('ClickedCheck', ($) =>
    $.model.check?._tag === 'Checking'
      ? $.model
      : $.evolve({ check: { _tag: 'Checking', design: $.model.design, run: false } }).run(
          CheckDesign.make({
            design: $.model.design,
            run: false,
            file: $.model.file?.name ?? null,
          }),
        ),
  ),
  // The design as it stands goes to the checker and its program runs where Lean accepts it; a check still running is left to finish, as the button waits for it, and a design with no box has nothing to run.
  ClickedRun: EditorDef.update('ClickedRun', ($) =>
    $.model.check?._tag === 'Checking' || $.model.design.boxes.length === 0
      ? $.model
      : $.evolve({ check: { _tag: 'Checking', design: $.model.design, run: true } }).run(
          CheckDesign.make({
            design: $.model.design,
            run: true,
            file: $.model.file?.name ?? null,
          }),
        ),
  ),
  // The outcome belongs to the design being checked, the one check that runs at a time; no problem is stepped to yet. A run says how it went in a notification: that the program ran, or that Lean refuses the design, with the action that steps to its problems.
  SucceededCheckDesign: EditorDef.update('SucceededCheckDesign', ($, { diagnostics, outputs }) =>
    $.model.check?._tag !== 'Checking'
      ? $.model
      : $.evolve({
          check: { _tag: 'Checked', design: $.model.check.design, diagnostics, outputs },
          problem: null,
          ...(!$.model.check.run
            ? {}
            : diagnostics.accepted
              ? withToast(
                  $.model,
                  'success',
                  'Ran the design. The inspector shows what every stream gave.',
                )
              : withToast(
                  $.model,
                  'error',
                  `Lean refuses the design: ${diagnostics.refusals.length} ${diagnostics.refusals.length === 1 ? 'problem' : 'problems'}.`,
                  'problems',
                )),
        }),
  ),
  // A run that differs from the kernel of Lean is a fault of the program: the diagnostics stand, as Lean accepts the design, and no output is shown, only the fault in a notification that stays.
  FaultedRunDesign: EditorDef.update('FaultedRunDesign', ($, { diagnostics, fault }) =>
    $.model.check?._tag !== 'Checking'
      ? $.model
      : $.evolve({
          check: { _tag: 'Checked', design: $.model.check.design, diagnostics, outputs: null },
          problem: null,
          ...withToast($.model, 'error', `The program of the design is at fault: ${fault}`),
        }),
  ),
  FailedCheckDesign: EditorDef.update('FailedCheckDesign', ($, { reason }) =>
    $.model.check?._tag !== 'Checking'
      ? $.model
      : $.evolve({
          check: { _tag: 'Failed', design: $.model.check.design, reason },
          ...withToast(
            $.model,
            'error',
            `The ${$.model.check.run ? 'run' : 'check'} failed: ${reason}`,
          ),
        }),
  ),
  // The editor offers what the checker offers where the checker holds the image the palette was written from; a checker of another image checks against another theory, so the editor offers nothing of it and says why in a notification that stays.
  AnsweredCapabilities: EditorDef.update('AnsweredCapabilities', ($, { offer }) =>
    offer === null
      ? $.evolve({ capabilities: null })
      : offer.image === Palette.image
        ? $.evolve({ capabilities: offer })
        : $.evolve({
            capabilities: null,
            ...withToast(
              $.model,
              'error',
              `The checker holds another image of the theory, ${offer.image}, than the palette was written from, ${Palette.image}, so the design cannot be checked until the two are deployed together.`,
            ),
          }),
  ),
};

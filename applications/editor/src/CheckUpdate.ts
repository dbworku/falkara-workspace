import { Command } from '@effect/ui';
import { HtmlFiles } from '@effect/ui/html';
import { Effect, Option, Schema } from 'effect';
import { HttpClient, HttpClientRequest, HttpClientResponse } from 'effect/http';

import { withProblem, withToast } from '#src/Changes';
import * as Design from '#src/Design';
import * as Diagnostics from '#src/Diagnostics';
import {
  EditorDef,
  EditorMessage,
  type EditorModel,
  isProgramOffered,
} from '#src/EditorDefinition';
import * as Palette from '#src/Palette';
import * as Run from '#src/Run';

/** The post of the JSON text of a design file to a path of the checker, under `?name=` the name of the file without its extensions where that is a name the checker takes, a letter and then letters, digits and underscores, 64 at most, so that the checker names the design as its file does. */
const postOf = (path: string, json: string, file: string | null) =>
  HttpClientRequest.post(path).pipe(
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
  );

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
            client.execute(postOf(run ? '/design/run' : '/design/check', json, file)),
          ),
          Effect.flatMap(HttpClientResponse.schemaBodyJson(Diagnostics.Answered)),
          Effect.map((answer) =>
            'diagnostics' in answer ? answer : { diagnostics: answer, outputs: null },
          ),
          Effect.matchEffect({
            // Both checkers give the run of a diagram that Lean accepts, which the editor runs where the design is to run, checks against the kernel of Lean, and adds the outputs of its output boxes to those of the program, which gives a box of a diagram no stream.
            onSuccess: ({ diagnostics, outputs }) =>
              Option.match(
                Option.filter(Option.fromNullishOr(diagnostics.run), () => run),
                {
                  onNone: () =>
                    Effect.succeed(EditorMessage.SucceededCheckDesign({ diagnostics, outputs })),
                  onSome: (given) =>
                    Run.run(design, given).pipe(
                      Effect.match({
                        onSuccess: (ran) =>
                          EditorMessage.SucceededCheckDesign({
                            diagnostics,
                            outputs: { ...outputs, ...Run.outputsOf(design, ran) },
                          }),
                        onFailure: (fault) =>
                          EditorMessage.FaultedRunDesign({ diagnostics, fault: fault.reason }),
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

/** The Command that has a checker give the program of a design and the test of the program: it posts the design file to `/design/program`, named as a check names it, and gives the browser the program and its test to keep as `<module>.ts` and `<module>.test.ts`, which the browser saves where the person keeps downloads; or says why the checker gave none, the diagnostics where it answers 422, as Lean refuses the design. It reaches the checker through the HTTP client of Effect, so that a test gives it answers of its own. */
export class ExportProgram extends Command.Service<ExportProgram>()('editor/ExportProgram', {
  args: { design: Design.Design, file: Schema.NullOr(Schema.String) },
  success: EditorMessage,
}) {
  /** The Command over the HTTP client of Effect and the downloads of the browser. */
  static readonly layer = this.toLayer(
    Effect.gen(function* () {
      const client = yield* HttpClient.HttpClient;
      return ({ design, file }: { design: Design.Design; file: string | null }) =>
        Schema.encodeEffect(Design.DesignJson)(design).pipe(
          Effect.flatMap((json) => client.execute(postOf('/design/program', json, file))),
          Effect.flatMap((response) =>
            response.status === 422
              ? HttpClientResponse.schemaBodyJson(Diagnostics.ProgramRefused)(response).pipe(
                  Effect.map(({ diagnostics }): EditorMessage =>
                    EditorMessage.RefusedExportProgram({ diagnostics }),
                  ),
                )
              : HttpClientResponse.filterStatusOk(response).pipe(
                  Effect.flatMap(HttpClientResponse.schemaBodyJson(Diagnostics.Program)),
                  Effect.flatMap(({ module, program, test }) => {
                    const files = [
                      new File([program], `${module}.ts`, { type: 'text/typescript' }),
                      ...(test === null
                        ? []
                        : [new File([test], `${module}.test.ts`, { type: 'text/typescript' })]),
                    ];
                    return Effect.forEach(files, (exported) => HtmlFiles.download(exported), {
                      discard: true,
                    }).pipe(
                      Effect.as<EditorMessage>(
                        EditorMessage.ExportedProgram({ files: files.map(({ name }) => name) }),
                      ),
                    );
                  }),
                ),
          ),
          Effect.catch((error) =>
            Effect.succeed<EditorMessage>(
              EditorMessage.FailedExportProgram({ reason: error.message }),
            ),
          ),
        );
    }),
  );

  /** The Command over a message given in place of the checker, which it answers every design with, for a test. */
  static readonly layerTest = (message: EditorMessage) =>
    this.toLayer(() => Effect.succeed(message));
}

/** What the notification of an export that runs says. */
const exportingText = 'Exporting the program. Lean checks the design first.';

/** The model without the notification of an export that runs, which its outcome takes the place of. */
const exported = (model: EditorModel): EditorModel => ({
  ...model,
  toasts: model.toasts.filter((toast) => toast.text !== exportingText),
});

/** The update of the check: a check or a run asked for and stopped, its outcome, its problems stepped through, the program exported, and what the checker offers. */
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
  // The design as it stands goes to the checker for its program, the menu closes, and a notification says at once that the export runs, as Lean checks the design first, which takes seconds; a design with no box has no program, a checker that gives none is not asked, and an export still running is left to finish.
  ClickedExport: EditorDef.update('ClickedExport', ($) =>
    !isProgramOffered($.model) || $.model.design.boxes.length === 0 || $.model.exporting
      ? $.evolve({ fileMenu: false })
      : $.evolve({
          fileMenu: false,
          exporting: true,
          ...withToast($.model, 'success', exportingText),
        }).run(ExportProgram.make({ design: $.model.design, file: $.model.file?.name ?? null })),
  ),
  ExportedProgram: EditorDef.update('ExportedProgram', ($, { files }) =>
    $.evolve({
      exporting: false,
      ...withToast(exported($.model), 'success', `Exported ${files.join(' and ')}.`),
    }),
  ),
  // A design Lean refuses has no program: its diagnostics stand as a check of the design as it stands would give them, unless a check runs, and the notification steps to the problems.
  RefusedExportProgram: EditorDef.update('RefusedExportProgram', ($, { diagnostics }) =>
    $.evolve({
      exporting: false,
      ...($.model.check?._tag === 'Checking'
        ? {}
        : {
            check: {
              _tag: 'Checked' as const,
              design: $.model.design,
              diagnostics,
              outputs: null,
            },
            problem: null,
          }),
      ...withToast(
        exported($.model),
        'error',
        `Lean gives the design no program: ${diagnostics.refusals.length} ${diagnostics.refusals.length === 1 ? 'problem' : 'problems'}.`,
        'problems',
      ),
    }),
  ),
  FailedExportProgram: EditorDef.update('FailedExportProgram', ($, { reason }) =>
    $.evolve({
      exporting: false,
      ...withToast(exported($.model), 'error', `The export failed: ${reason}`),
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

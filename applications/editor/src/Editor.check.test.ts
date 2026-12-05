// @vitest-environment happy-dom
import { Clipboard } from '@effect/platform-browser';
import { afterEach, describe, expect, it } from '@effect/vitest';
import { Effect, Layer, Option, Rational, Schema } from 'effect';
import { HttpClient, HttpClientResponse } from 'effect/http';
import { Component } from 'effect/ui';
import { HtmlLocator, HtmlScene, ssr } from 'effect/ui/html/testing';
import { Locator, Story, TestHost } from 'effect/ui/testing';

import * as Capabilities from '#src/Capabilities';
import { CheckDesign, ExportProgram } from '#src/CheckUpdate';
import * as Design from '#src/Design';
import * as Diagnostics from '#src/Diagnostics';
import { Editor, EditorNoDeps } from '#src/Editor';
import { EditorMessage, diagnosticsOf, isFlowing, isStale } from '#src/EditorDefinition';
import { CopyDesign } from '#src/FileUpdate';
import * as Palette from '#src/Palette';
import { Repositories } from '#src/Repositories';
import { schemeKey } from '#src/Scheme';
import { sourceLayer } from '#src/SourceUpdate';
import { Stars } from '#src/Stars';
import { localStorage } from '#src/Storage';

import accumulatorDiagnostics from '../designs/Accumulator.wiring.diagnostics.json';
import accumulatorFile from '../designs/Accumulator.wiring.json';

/** What the development server offers: it checks and runs a design, elaborates the texts of Lean, and holds the image the palette was written from. */
const development: Capabilities.Offer = {
  check: true,
  run: true,
  expert: true,
  image: Palette.image,
};

/** What the checker of production offers: it checks a design and gives the run of a diagram with the values the kernel computed, which the editor runs, elaborates no text of Lean, and holds the image the palette was written from. */
const production: Capabilities.Offer = { ...development, expert: false };

/** The answer of the checker to the request of the editor as it starts, which a Scene gives in place of the Subscription that asks for it. */
const answered = (offer: Capabilities.Offer | null) =>
  EditorMessage.AnsweredCapabilities({ offer });

/** The status of the canvas, which counts the boxes and the wires and says how the last check of the design stands. */
const canvasStatus = Locator.inside(
  HtmlLocator.role('region', { name: 'Canvas' }),
  Locator.attr('role', 'status'),
);

/** The inspector, which shows what Lean says of the selected box and its texts in Lean and Effect. */
const inspector = HtmlLocator.role('complementary', { name: 'Inspector' });

/** What the program `design` writes of a design Lean accepts: a Mealy machine and the machine that maps its outputs, `box-1` and `box-2`, each with its type and its term. */
const accepted: Diagnostics.Diagnostics = {
  design: 'Editor',
  accepted: true,
  refusals: [],
  types: { 'box-1': 'MealyMachine Rat Rat', 'box-2': 'MealyMachine Rat Rat' },
  terms: {
    'box-1': {
      lean: '⟨Rat, TypeCat.ofHom fun state => TypeCat.ofHom fun input => (state + input, state + input)⟩',
      effect:
        'MealyMachine.make({ structure: (state: Rational.Rational) => (input: Rational.Rational) => ({ output: Rational.sum(state, input), next: Rational.sum(state, input) }) })',
      binding: 'box1',
    },
    'box-2': {
      lean: 'MealyMachine.mapOutput box1 fun total => total * 2',
      effect:
        'MealyMachine.mapOutput(box1, (total: Rational.Rational) => Rational.multiply(total, Rational.fromBigInt(2n)))',
      binding: 'box2',
    },
  },
};

/** What the program `design` writes of two Mealy machines in series, `box-3`, whose second wire carries a machine the port does not take. */
const wireMismatch: Diagnostics.Diagnostics = {
  design: 'Editor',
  accepted: false,
  refusals: [
    {
      kind: 'wireMismatch',
      box: 'box-3',
      port: 'second',
      message:
        'The wire into `second` of `box-3` carries `MealyMachine String Rat`, and the port takes `MealyMachine Rat ?Output`.',
    },
  ],
  types: { 'box-1': 'MealyMachine Rat Rat', 'box-2': 'MealyMachine String Rat' },
  terms: {},
};

/** What the program `design` writes of a Mealy machine, `box-1`, whose structure is no function of a state and an input. */
const parameterType: Diagnostics.Diagnostics = {
  design: 'Editor',
  accepted: false,
  refusals: [
    {
      kind: 'parameterType',
      box: 'box-1',
      parameter: 'structure',
      message:
        'The text of `structure` of `box-1` does not elaborate at `?State → ?Input → ?Output × ?State`: the function takes one argument.',
    },
  ],
  types: {},
  terms: {},
};

/** What the program `design` writes of the machine that maps the outputs of a machine, `box-1`, with no machine wired into it. */
const missingInput: Diagnostics.Diagnostics = {
  design: 'Editor',
  accepted: false,
  refusals: [
    {
      kind: 'missingInput',
      box: 'box-1',
      port: 'machine',
      message: 'The input `machine` of `box-1` takes no wire.',
    },
  ],
  types: {},
  terms: {},
};

/** Gives what the Command answers over its test layer, which answers every design with the same diagnostics. */
const checkedWith = (diagnostics: Diagnostics.Diagnostics) =>
  CheckDesign.make({ design: Design.empty, run: false, file: null }).effect.pipe(
    Effect.provide(CheckDesign.layerTest(diagnostics)),
  );

describe('update', () => {
  it.effect(
    'checks the design with Lean and keeps the diagnostics while nothing Lean reads changes',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story
          .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
          .send(
            EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.mapOutput', pointer: false }),
          )
          .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'machine', pointer: false }))
          .send(EditorMessage.ClickedInput({ box: 'box-2', port: 'machine' }));

        story.send(EditorMessage.ClickedCheck()).expectExact(CheckDesign);
        expect(story.model.check).toStrictEqual({
          _tag: 'Checking',
          design: story.model.design,
          run: false,
        });
        expect(diagnosticsOf(story.model)).toStrictEqual(Option.none());

        story.resolve(CheckDesign, yield* checkedWith(accepted));
        expect(diagnosticsOf(story.model)).toStrictEqual(Option.some(accepted));

        // A box moved changes nothing Lean reads.
        story.send(EditorMessage.PressedBoxArrow({ id: 'box-1', key: 'ArrowRight', shift: false }));
        expect(isStale(story.model)).toBe(false);

        story
          .send(EditorMessage.ClickedBox({ id: 'box-1', shift: false }))
          .send(
            EditorMessage.UpdatedDraft({ key: 'parameter:box-1:structure', value: 'fun x => x' }),
          )
          .send(EditorMessage.SubmittedDraft());
        expect(isStale(story.model)).toBe(true);
        expect(diagnosticsOf(story.model)).toStrictEqual(Option.none());
      }),
  );

  it.effect('keeps why a check failed, with the design it was to check', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});

      story
        .send(EditorMessage.ClickedCheck())
        .resolve(
          CheckDesign,
          EditorMessage.FailedCheckDesign({ reason: 'Transport: the server is down' }),
        );

      expect(story.model.check).toStrictEqual({
        _tag: 'Failed',
        design: Design.empty,
        reason: 'Transport: the server is down',
      });
    }),
  );

  it.effect('runs the design and keeps the outputs of its program with the diagnostics', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      const message = yield* CheckDesign.make({
        design: Design.empty,
        run: true,
        file: null,
      }).effect.pipe(Effect.provide(CheckDesign.layerTest(accepted, { 'box-2': ['2', '8'] })));

      // A design with no box has nothing to run.
      story.send(EditorMessage.ClickedRun()).expectNone();
      story.send(
        EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }),
      );
      const design = story.model.design;

      story.send(EditorMessage.ClickedRun()).expectExact(CheckDesign);
      expect(story.model.check).toStrictEqual({ _tag: 'Checking', design, run: true });
      story.resolve(CheckDesign, message);

      expect(story.model.check).toStrictEqual({
        _tag: 'Checked',
        design,
        diagnostics: accepted,
        outputs: { 'box-2': ['2', '8'] },
      });
      expect(story.model.toasts.map(({ text }) => text)).toStrictEqual([
        'Ran the design. The inspector shows what every stream gave.',
      ]);
    }),
  );

  it.effect(
    'keeps the diagnostics of a run at fault and shows the fault alone, never an output',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story.send(EditorMessage.ClickedPrimitive({ primitive: 'Operation.add', pointer: false }));
        const design = story.model.design;

        story
          .send(EditorMessage.ClickedRun())
          .resolve(
            CheckDesign,
            EditorMessage.FaultedRunDesign({ diagnostics: accepted, fault: 'It differs.' }),
          );

        expect(story.model.check).toStrictEqual({
          _tag: 'Checked',
          design,
          diagnostics: accepted,
          outputs: null,
        });
        expect(story.model.toasts.map(({ text }) => text)).toStrictEqual([
          'The program of the design is at fault: It differs.',
        ]);
      }),
  );
});

describe('signals', () => {
  it.effect(
    'offers Check and Run where the checker of the image of the palette answers, and says when it holds another',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        const offer = { check: true, run: true, expert: false, image: Palette.image };

        story.send(EditorMessage.AnsweredCapabilities({ offer: null }));
        expect([story.model.capabilities, story.model.toasts]).toStrictEqual([null, []]);

        story.send(EditorMessage.AnsweredCapabilities({ offer }));
        expect(story.model.capabilities).toStrictEqual(offer);

        story.send(EditorMessage.AnsweredCapabilities({ offer: { ...offer, image: 'another' } }));
        expect(story.model.capabilities).toBeNull();
        expect(story.model.toasts.map(({ kind }) => kind)).toStrictEqual(['error']);
      }),
  );
});

describe('run of a diagram', () => {
  // Runs the diagram `Accumulator` as a checker answers it, with the answer given, whose run holds the outputs of the kernel of Lean or others.
  const runWith = (answer: unknown) =>
    Effect.gen(function* () {
      const design = yield* Schema.decodeUnknownEffect(Design.Design)(accumulatorFile);
      return yield* CheckDesign.make({
        design,
        run: true,
        file: 'Accumulator.wiring.json',
      }).effect.pipe(
        Effect.provide(
          CheckDesign.layer.pipe(
            Layer.provide(
              Layer.succeed(
                HttpClient.HttpClient,
                HttpClient.make((request) =>
                  Effect.succeed(
                    HttpClientResponse.fromWeb(
                      request,
                      new Response(JSON.stringify(answer), {
                        headers: { 'content-type': 'application/json' },
                      }),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      );
    });

  it.effect(
    'runs the term the checker gives by Falkara Simulation and shows the outputs where they are those of the kernel of Lean',
    () =>
      Effect.gen(function* () {
        const message = yield* runWith(accumulatorDiagnostics);
        const diagnostics = yield* Schema.decodeUnknownEffect(Diagnostics.Diagnostics)(
          accumulatorDiagnostics,
        );

        expect(message).toStrictEqual(
          EditorMessage.SucceededCheckDesign({
            diagnostics,
            outputs: { 'box-4': ['1', '3', '5', '7', '9'] },
          }),
        );
      }),
  );

  it.effect(
    'runs the term that the development server gives as well and adds the outputs of the output boxes to those of the program',
    () =>
      Effect.gen(function* () {
        const message = yield* runWith({
          diagnostics: accumulatorDiagnostics,
          outputs: { 'box-3': ['0'] },
        });
        const diagnostics = yield* Schema.decodeUnknownEffect(Diagnostics.Diagnostics)(
          accumulatorDiagnostics,
        );

        expect(message).toStrictEqual(
          EditorMessage.SucceededCheckDesign({
            diagnostics,
            outputs: { 'box-3': ['0'], 'box-4': ['1', '3', '5', '7', '9'] },
          }),
        );
      }),
  );

  it.effect('says the program is at fault where its outputs differ from those of the kernel', () =>
    Effect.gen(function* () {
      const message = yield* runWith({
        ...accumulatorDiagnostics,
        run: {
          ...accumulatorDiagnostics.run,
          outputs: [
            { numerator: '1', denominator: '1' },
            { numerator: '4', denominator: '1' },
          ],
        },
      });

      expect(message._tag).toBe('FaultedRunDesign');
      expect(message._tag === 'FaultedRunDesign' ? message.fault : '').toBe(
        'The program gives another value than the kernel of Lean at output 2, so the editor shows none of its outputs.',
      );
    }),
  );
});

describe('view', () => {
  it.effect(
    'shows the definition and the signature of the primitive of the selected box, and no term before a check',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {})).fireDocument('keydown', {
          key: 'Escape',
        });

        scene
          .subscription('capabilities', answered(development))
          .click(HtmlLocator.role('button', { name: 'Series' }))
          .expect(HtmlLocator.role('group', { name: 'Definition of Series in Lean' }))
          .toHaveText(/^def MealyMachine\.series \{Input Middle Output : Type u\}/)
          .expect(HtmlLocator.role('group', { name: 'Signature of Series in Effect' }))
          .toHaveText(/^export interface Series \{/)
          .expect(Locator.inside(inspector, Locator.text('Not checked yet.')))
          .toHaveCount(1);
      }),
  );

  it.effect(
    'shows what an output box gave in a run of production without texts of Lean or Effect, and says why a leaf has no term',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {})).fireDocument('keydown', {
          key: 'Escape',
        });
        const diagnostics = yield* Schema.decodeUnknownEffect(Diagnostics.Diagnostics)(
          accumulatorDiagnostics,
        );
        const message = yield* CheckDesign.make({
          design: Design.empty,
          run: true,
          file: null,
        }).effect.pipe(
          Effect.provide(
            CheckDesign.layerTest({ ...diagnostics, terms: {} }, { 'box-1': ['1', '3', '5'] }),
          ),
        );

        scene
          .subscription('capabilities', answered(production))
          .click(HtmlLocator.role('button', { name: 'Output' }))
          .click(HtmlLocator.role('button', { name: 'Add' }))
          .click(HtmlLocator.role('button', { name: 'Run' }))
          .resolve(CheckDesign, message)
          .click(HtmlLocator.role('group', { name: 'Output 1' }))
          .expect(HtmlLocator.role('group', { name: 'Outputs of Output 1 in Effect' }))
          .toHaveText('1, 3, 5')
          .expect(Locator.inside(inspector, Locator.text('Lean and Effect')))
          .toHaveCount(0)
          .click(HtmlLocator.role('group', { name: 'Add 2' }))
          .expect(
            Locator.inside(
              inspector,
              Locator.text(
                'Lean checked the diagram as one machine, which gives this box no term of its own.',
              ),
            ),
          )
          .toHaveCount(1);
      }),
  );

  it.effect(
    'runs the design, announces that its program ran, and shows the outputs of the selected box',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {})).fireDocument('keydown', {
          key: 'Escape',
        });
        const message = yield* CheckDesign.make({
          design: Design.empty,
          run: true,
          file: null,
        }).effect.pipe(
          Effect.provide(CheckDesign.layerTest(accepted, { 'box-2': ['2', '8', '18'] })),
        );
        scene
          .subscription('capabilities', answered(development))
          .click(HtmlLocator.role('button', { name: 'Mealy machine' }))
          .click(HtmlLocator.role('button', { name: 'Map output' }))
          .click(HtmlLocator.role('button', { name: 'Output machine of Mealy machine 1' }))
          .click(HtmlLocator.role('button', { name: 'Input machine of Map output 2' }));

        scene
          .click(HtmlLocator.role('button', { name: 'Run' }))
          .expectExact(CheckDesign)
          .expect(canvasStatus)
          .toHaveText('Running the design.')
          // While it runs, the run is the button that stops it, and the chip of the check waits.
          .expect(HtmlLocator.role('button', { name: 'Stop' }))
          .toExist()
          .expect(HtmlLocator.role('button', { name: 'Checking…' }))
          .toHaveAttribute('aria-disabled', 'true')
          .resolve(CheckDesign, message)
          .expect(canvasStatus)
          .toHaveText('Lean accepts the design, and its program ran.')
          .expect(HtmlLocator.role('button', { name: 'No problems' }))
          .toExist()
          .expect(
            Locator.inside(
              HtmlLocator.role('region', { name: 'Notifications' }),
              Locator.text('Ran the design. The inspector shows what every stream gave.'),
            ),
          )
          .toExist()
          .click(HtmlLocator.role('group', { name: 'Map output 2' }))
          .expect(HtmlLocator.role('group', { name: 'Outputs of Map output 2 in Effect' }))
          .toHaveText('2, 8, 18')
          .click(HtmlLocator.role('group', { name: 'Mealy machine 1' }))
          .expect(HtmlLocator.role('group', { name: 'Outputs of Mealy machine 1 in Effect' }))
          .toHaveCount(0);
      }),
  );

  it.effect(
    'announces that Lean accepts the design and shows the checked term and expression of the selected box',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {})).fireDocument('keydown', {
          key: 'Escape',
        });
        const message = yield* checkedWith(accepted);
        scene
          .subscription('capabilities', answered(development))
          .click(HtmlLocator.role('button', { name: 'Mealy machine' }))
          .click(HtmlLocator.role('button', { name: 'Map output' }))
          .click(HtmlLocator.role('button', { name: 'Output machine of Mealy machine 1' }))
          .click(HtmlLocator.role('button', { name: 'Input machine of Map output 2' }));

        scene
          .click(HtmlLocator.role('button', { name: 'Check' }))
          .expectExact(CheckDesign)
          .expect(canvasStatus)
          .toHaveText('Checking the design with Lean.')
          .expect(HtmlLocator.role('button', { name: 'Checking…' }))
          .toHaveAttribute('aria-disabled', 'true')
          .resolve(CheckDesign, message)
          .expect(canvasStatus)
          .toHaveText('Lean accepts the design.')
          .expect(HtmlLocator.role('button', { name: 'No problems' }))
          .toExist()
          .click(HtmlLocator.role('group', { name: 'Map output 2' }))
          .expect(Locator.inside(inspector, Locator.text('Type: MealyMachine Rat Rat')))
          .toExist()
          .expect(HtmlLocator.role('group', { name: 'Checked term of Map output 2 in Lean' }))
          .toHaveText('MealyMachine.mapOutput box1 fun total => total * 2')
          .expect(HtmlLocator.role('group', { name: 'Expression of Map output 2 in Effect' }))
          .toHaveText(
            'MealyMachine.mapOutput(box1, (total: Rational.Rational) => Rational.multiply(total, Rational.fromBigInt(2n)))',
          );
      }),
  );

  it.effect(
    'keeps the check through a move of a box, and says the design changed since once a parameter is written',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {})).fireDocument('keydown', {
          key: 'Escape',
        });
        const message = yield* checkedWith(accepted);
        scene
          .subscription('capabilities', answered(development))
          .click(HtmlLocator.role('button', { name: 'Mealy machine' }))
          .click(HtmlLocator.role('button', { name: 'Map output' }))
          .click(HtmlLocator.role('button', { name: 'Output machine of Mealy machine 1' }))
          .click(HtmlLocator.role('button', { name: 'Input machine of Map output 2' }))
          .click(HtmlLocator.role('button', { name: 'Check' }))
          .resolve(CheckDesign, message);

        scene
          .click(HtmlLocator.role('group', { name: 'Mealy machine 1' }))
          .keydown(HtmlLocator.role('group', { name: 'Mealy machine 1' }), 'ArrowRight')
          .expect(canvasStatus)
          .toHaveText('Lean accepts the design.')
          .expect(HtmlLocator.role('group', { name: 'Checked term of Mealy machine 1 in Lean' }))
          .toExist()
          .type(HtmlLocator.role('textbox', { name: 'structure' }), 'fun x => x')
          // The text written is no change of the design until Enter takes it.
          .expect(canvasStatus)
          .toHaveText('Lean accepts the design.')
          .keydown(HtmlLocator.role('textbox', { name: 'structure' }), 'Enter')
          .expect(canvasStatus)
          .toHaveText('Changed since the last check.')
          .expect(Locator.inside(inspector, Locator.text('Changed since the last check.')))
          .toHaveCount(1)
          .expect(HtmlLocator.role('group', { name: 'Checked term of Mealy machine 1 in Lean' }))
          .toBeAbsent();
      }),
  );

  it.effect(
    'marks a wire whose types Lean refuses, and the box it enters, and says why beside the input',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {})).fireDocument('keydown', {
          key: 'Escape',
        });
        const message = yield* checkedWith(wireMismatch);
        const refusal = wireMismatch.refusals[0]?.message ?? '';
        scene
          .subscription('capabilities', answered(development))
          .click(HtmlLocator.role('button', { name: 'Mealy machine' }))
          .click(HtmlLocator.role('button', { name: 'Mealy machine' }))
          .click(HtmlLocator.role('button', { name: 'Series' }))
          .click(HtmlLocator.role('button', { name: 'Output machine of Mealy machine 1' }))
          .click(HtmlLocator.role('button', { name: 'Input first of Series 3' }))
          .click(HtmlLocator.role('button', { name: 'Output machine of Mealy machine 2' }))
          .click(HtmlLocator.role('button', { name: 'Input second of Series 3' }));

        scene
          .click(HtmlLocator.role('button', { name: 'Check' }))
          .resolve(CheckDesign, message)
          .expect(canvasStatus)
          .toHaveText('Lean refuses the design: 1 refusal.')
          .expect(HtmlLocator.role('group', { name: 'Series 3' }))
          .toHaveAttribute('aria-description', refusal)
          .expect(HtmlLocator.role('group', { name: 'Mealy machine 2' }))
          .toHaveAttribute('aria-description', false)
          .click(HtmlLocator.role('group', { name: 'Series 3' }))
          .expect(Locator.inside(inspector, Locator.text(refusal)))
          .toExist();
      }),
  );

  it.effect('marks a parameter Lean refuses as invalid, and says why beside its field', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {})).fireDocument('keydown', { key: 'Escape' });
      const message = yield* checkedWith(parameterType);
      const refusal = parameterType.refusals[0]?.message ?? '';
      scene
        .subscription('capabilities', answered(development))
        .click(HtmlLocator.role('button', { name: 'Mealy machine' }))
        .type(HtmlLocator.role('textbox', { name: 'structure' }), 'fun x => x');

      scene
        .click(HtmlLocator.role('button', { name: 'Check' }))
        .resolve(CheckDesign, message)
        .expect(canvasStatus)
        .toHaveText('Lean refuses the design: 1 refusal.')
        .expect(HtmlLocator.role('group', { name: 'Mealy machine 1' }))
        .toHaveAttribute('aria-description', refusal)
        .expect(HtmlLocator.role('textbox', { name: 'structure' }))
        .toHaveAttribute('aria-invalid', 'true')
        .expect(Locator.inside(inspector, Locator.text(refusal)))
        .toExist();
    }),
  );

  it.effect('marks a box with an input Lean finds no wire in, and says why beside the input', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {})).fireDocument('keydown', { key: 'Escape' });
      const message = yield* checkedWith(missingInput);
      const refusal = missingInput.refusals[0]?.message ?? '';
      scene
        .subscription('capabilities', answered(development))
        .click(HtmlLocator.role('button', { name: 'Map output' }));

      scene
        .click(HtmlLocator.role('button', { name: 'Check' }))
        .resolve(CheckDesign, message)
        .expect(canvasStatus)
        .toHaveText('Lean refuses the design: 1 refusal.')
        .expect(HtmlLocator.role('group', { name: 'Map output 1' }))
        .toHaveAttribute('aria-description', refusal)
        .expect(Locator.inside(inspector, Locator.text(refusal)))
        .toExist();
    }),
  );

  it.effect('says why a check brought back no diagnostics', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {})).fireDocument('keydown', { key: 'Escape' });

      scene
        .subscription('capabilities', answered(production))
        // The clusters come in with the first box.
        .click(HtmlLocator.role('button', { name: 'Add' }))
        .click(HtmlLocator.role('button', { name: 'Check' }))
        .resolve(
          CheckDesign,
          EditorMessage.FailedCheckDesign({ reason: 'Transport: the server is down' }),
        )
        .expect(canvasStatus)
        .toHaveText('The check failed: Transport: the server is down');
    }),
  );
});

describe('flow of the wires', () => {
  it.effect(
    'lets the signals flow while the design runs and while what it gave stands, not after a check',
    () =>
      Effect.gen(function* () {
        const design = yield* Schema.decodeUnknownEffect(Design.Design)(accumulatorFile);
        const story = yield* Story.make(Editor, {});
        story
          .send(EditorMessage.AnsweredCapabilities({ offer: production }))
          .send(EditorMessage.OpenedDesign({ name: 'Accumulator.wiring.json', design }));
        expect(isFlowing(story.model)).toBe(false);

        story.send(EditorMessage.ClickedCheck()).expectExact(CheckDesign);
        expect(isFlowing(story.model)).toBe(false);
        story.resolve(CheckDesign, yield* checkedWith(accepted));
        expect(isFlowing(story.model)).toBe(false);

        story.send(EditorMessage.ClickedRun()).expectExact(CheckDesign);
        expect(isFlowing(story.model)).toBe(true);
        story.resolve(
          CheckDesign,
          EditorMessage.SucceededCheckDesign({
            diagnostics: accepted,
            outputs: { 'box-4': ['1'] },
          }),
        );
        expect(isFlowing(story.model)).toBe(true);

        // A change that Lean reads stops the flow, as what the run gave no longer stands.
        story.send(EditorMessage.ClickedClear());
        expect(isFlowing(story.model)).toBe(false);
      }),
  );
});

describe('export of the program', () => {
  /** A Story of the editor beside a checker that offers what it is given, with the design `Accumulator` on the canvas under its file. */
  const exporting = (offer: Capabilities.Offer) =>
    Effect.gen(function* () {
      const design = yield* Schema.decodeUnknownEffect(Design.Design)(accumulatorFile);
      const story = yield* Story.make(Editor, {});
      return story
        .send(EditorMessage.AnsweredCapabilities({ offer }))
        .send(EditorMessage.OpenedDesign({ name: 'Accumulator.wiring.json', design }));
    });

  it.effect('has the checker give the program where it offers programs, and closes the menu', () =>
    Effect.gen(function* () {
      const story = yield* exporting({ ...production, program: true });
      story.send(EditorMessage.ClickedExport()).expectExact(ExportProgram);
      expect(story.model.fileMenu).toBe(false);
      expect(story.model.exporting).toBe(true);
      expect(story.model.toasts.map(({ text }) => text)).toContain(
        'Exporting the program. Lean checks the design first.',
      );

      // An export that runs is left to finish: the one export stays the one pending.
      story
        .keepPending(ExportProgram)
        .send(EditorMessage.ClickedExport())
        .expectExact(ExportProgram);

      story.resolve(
        ExportProgram,
        EditorMessage.ExportedProgram({
          files: ['Accumulator.wiring.ts', 'Accumulator.wiring.test.ts'],
        }),
      );
      expect(story.model.exporting).toBe(false);
      // The outcome takes the place of the notification that the export runs.
      expect(story.model.toasts.map(({ kind, text }) => [kind, text])).toStrictEqual([
        ['success', 'Opened Accumulator.wiring.json.'],
        ['success', 'Exported Accumulator.wiring.ts and Accumulator.wiring.test.ts.'],
      ]);
    }),
  );

  it.effect('asks no checker that gives no program, nor for a design with no box', () =>
    Effect.gen(function* () {
      const offered = yield* exporting(production);
      offered.send(EditorMessage.ClickedExport()).expectExact();

      const empty = yield* Story.make(Editor, {});
      empty
        .send(EditorMessage.AnsweredCapabilities({ offer: { ...production, program: true } }))
        .send(EditorMessage.ClickedExport())
        .expectExact();
    }),
  );

  it.effect(
    'shows the problems of a design that Lean gives no program, as a check would show them',
    () =>
      Effect.gen(function* () {
        const story = yield* exporting({ ...production, program: true });
        story
          .send(EditorMessage.ClickedExport())
          .resolve(
            ExportProgram,
            EditorMessage.RefusedExportProgram({ diagnostics: missingInput }),
          );
        expect(diagnosticsOf(story.model)).toStrictEqual(Option.some(missingInput));
        expect(story.model.toasts.map(({ kind, text }) => [kind, text])).toContainEqual([
          'error',
          'Lean gives the design no program: 1 problem.',
        ]);
      }),
  );

  // Answers the export of `Accumulator` with a status and a body, as a checker answers it.
  const exportWith = (status: number, body: unknown) =>
    Effect.gen(function* () {
      const design = yield* Schema.decodeUnknownEffect(Design.Design)(accumulatorFile);
      return yield* ExportProgram.make({ design, file: 'Accumulator.wiring.json' }).effect.pipe(
        Effect.provide(
          ExportProgram.layer.pipe(
            Layer.provide(
              Layer.succeed(
                HttpClient.HttpClient,
                HttpClient.make((request) =>
                  Effect.succeed(
                    HttpClientResponse.fromWeb(
                      request,
                      new Response(JSON.stringify(body), {
                        status,
                        headers: { 'content-type': 'application/json' },
                      }),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      );
    });

  it.effect('reads the diagnostics of a design that the checker gives no program, with 422', () =>
    Effect.gen(function* () {
      expect(
        yield* exportWith(422, { _tag: 'ProgramRefused', diagnostics: missingInput }),
      ).toStrictEqual(EditorMessage.RefusedExportProgram({ diagnostics: missingInput }));
    }),
  );

  it.effect('says why the export failed where the checker answers neither', () =>
    Effect.gen(function* () {
      const message = yield* exportWith(503, { _tag: 'CheckerUnavailable', reason: 'down' });
      expect(message._tag).toBe('FailedExportProgram');
    }),
  );
});

describe('CheckDesign', () => {
  it.effect(
    'posts the design file by the name of its file and reads the diagnostics the server answers',
    () =>
      Effect.gen(function* () {
        const posted: Array<{ method: string; url: string; body: string }> = [];

        const message = yield* CheckDesign.make({
          design: Design.empty,
          run: false,
          file: 'Twice.wiring.json',
        }).effect.pipe(
          Effect.provide(
            CheckDesign.layer.pipe(
              Layer.provide(
                Layer.succeed(
                  HttpClient.HttpClient,
                  HttpClient.make((request, url) =>
                    Effect.sync(() => {
                      posted.push({
                        method: request.method,
                        url: `${url.pathname}${url.search}`,
                        body:
                          request.body._tag === 'Uint8Array'
                            ? new TextDecoder().decode(request.body.body)
                            : '',
                      });
                      return HttpClientResponse.fromWeb(
                        request,
                        new Response(JSON.stringify({ diagnostics: accepted, outputs: null }), {
                          headers: { 'content-type': 'application/json' },
                        }),
                      );
                    }),
                  ),
                ),
              ),
            ),
          ),
        );

        expect(message).toStrictEqual(
          EditorMessage.SucceededCheckDesign({ diagnostics: accepted, outputs: null }),
        );
        expect(posted).toStrictEqual([
          {
            method: 'POST',
            url: '/design/check?name=Twice',
            body: '{\n  "boxes": [],\n  "wires": []\n}',
          },
        ]);
      }),
  );

  it.effect(
    'reads the diagnostics alone that the checker of production answers, with the run of a diagram, and names no design whose file has no name it takes',
    () =>
      Effect.gen(function* () {
        const posted: Array<string> = [];
        const ran: Diagnostics.Diagnostics = {
          ...accepted,
          terms: {},
          run: {
            term: { _tag: 'Feedback', body: { _tag: 'Box', id: 'box-4' } },
            state: {
              _tag: 'Pair',
              first: { _tag: 'Box', id: 'box-4' },
              second: { _tag: 'Delay', id: 'box-2' },
            },
            inputs: ['box-1'],
            outputs: [Rational.fromBigInt(1n), Rational.makeUnsafe(-3n, 2n)],
          },
        };

        const message = yield* CheckDesign.make({
          design: Design.empty,
          run: false,
          file: '1st design.json',
        }).effect.pipe(
          Effect.provide(
            CheckDesign.layer.pipe(
              Layer.provide(
                Layer.succeed(
                  HttpClient.HttpClient,
                  HttpClient.make((request, url) =>
                    Effect.sync(() => {
                      posted.push(`${url.pathname}${url.search}`);
                      return HttpClientResponse.fromWeb(
                        request,
                        new Response(
                          JSON.stringify({
                            ...ran,
                            run: {
                              term: ran.run?.term,
                              state: ran.run?.state,
                              inputs: ['box-1'],
                              outputs: [
                                { numerator: '1', denominator: '1' },
                                { numerator: '-3', denominator: '2' },
                              ],
                            },
                          }),
                          { headers: { 'content-type': 'application/json' } },
                        ),
                      );
                    }),
                  ),
                ),
              ),
            ),
          ),
        );

        expect(message).toStrictEqual(
          EditorMessage.SucceededCheckDesign({ diagnostics: ran, outputs: null }),
        );
        expect(posted).toStrictEqual(['/design/check']);
      }),
  );

  it.effect('posts a design to be run and reads the outputs the server answers', () =>
    Effect.gen(function* () {
      const posted: Array<string> = [];

      const message = yield* CheckDesign.make({
        design: Design.empty,
        run: true,
        file: null,
      }).effect.pipe(
        Effect.provide(
          CheckDesign.layer.pipe(
            Layer.provide(
              Layer.succeed(
                HttpClient.HttpClient,
                HttpClient.make((request, url) =>
                  Effect.sync(() => {
                    posted.push(url.pathname);
                    return HttpClientResponse.fromWeb(
                      request,
                      new Response(
                        JSON.stringify({ diagnostics: accepted, outputs: { 'box-2': ['2', '8'] } }),
                        { headers: { 'content-type': 'application/json' } },
                      ),
                    );
                  }),
                ),
              ),
            ),
          ),
        ),
      );

      expect(message).toStrictEqual(
        EditorMessage.SucceededCheckDesign({
          diagnostics: accepted,
          outputs: { 'box-2': ['2', '8'] },
        }),
      );
      expect(posted).toStrictEqual(['/design/run']);
    }),
  );

  it.effect('says why when the development server answers with a failure', () =>
    Effect.gen(function* () {
      const message = yield* CheckDesign.make({
        design: Design.empty,
        run: false,
        file: null,
      }).effect.pipe(
        Effect.provide(
          CheckDesign.layer.pipe(
            Layer.provide(
              Layer.succeed(
                HttpClient.HttpClient,
                HttpClient.make((request) =>
                  Effect.succeed(
                    HttpClientResponse.fromWeb(
                      request,
                      new Response('Expected the program design to exit with 0', { status: 500 }),
                    ),
                  ),
                ),
              ),
            ),
          ),
        ),
      );

      expect(message._tag).toBe('FailedCheckDesign');
    }),
  );

  it.effect('says why when the development server answers with no diagnostics', () =>
    Effect.gen(function* () {
      const message = yield* CheckDesign.make({
        design: Design.empty,
        run: false,
        file: null,
      }).effect.pipe(
        Effect.provide(
          CheckDesign.layer.pipe(
            Layer.provide(
              Layer.succeed(
                HttpClient.HttpClient,
                HttpClient.make((request) =>
                  Effect.succeed(
                    HttpClientResponse.fromWeb(request, new Response('{"design":"Editor"}')),
                  ),
                ),
              ),
            ),
          ),
        ),
      );

      expect(message._tag).toBe('FailedCheckDesign');
    }),
  );
});

describe('color scheme', () => {
  // The key-value store of the browser starts empty in every test and is emptied after it, so that no test reads the choice of another.
  afterEach(() => {
    globalThis.localStorage.clear();
  });

  it.effect.each(['light', 'dark'] as const)(
    'offers Run in production and shows a run at fault as a fault alone, in the %s scheme',
    (scheme) =>
      Effect.gen(function* () {
        globalThis.localStorage.setItem(schemeKey, scheme);
        const rendered = yield* ssr(
          EditorNoDeps.pipe(
            Component.provide(
              Layer.mergeAll(
                CheckDesign.layerFaulted(accepted, 'It differs.'),
                ExportProgram.layerTest(EditorMessage.ExportedProgram({ files: [] })),
                Capabilities.Capabilities.layerTest(Option.some(production)),
                CopyDesign.layer.pipe(Layer.provide(Clipboard.layer)),
                localStorage,
                sourceLayer.pipe(Layer.provideMerge(Repositories.layerNone)),
                Stars.layerTest([]),
              ),
            ),
          ),
          {},
          { static: true },
        );
        yield* TestHost.settle;
        const click = (name: string) =>
          Effect.gen(function* () {
            [...rendered.container.querySelectorAll<HTMLElement>('button')]
              .find(
                (button) =>
                  button.getAttribute('aria-label') === name ||
                  (button.getAttribute('aria-label') === null && button.textContent === name),
              )
              ?.click();
            yield* TestHost.settle;
          });

        yield* Effect.forEach(['Add', 'Run'], click, { discard: true });

        expect(rendered.document.documentElement.getAttribute('data-scheme')).toBe(scheme);
        expect(rendered.container.textContent).toContain(
          'The program of the design is at fault: It differs.',
        );
        expect(rendered.container.textContent).not.toContain('Ran the design.');
      }).pipe(Effect.provide(TestHost.layer())),
  );

  it.effect.each(
    (['light', 'dark'] as const).flatMap((scheme) => [
      {
        scheme,
        kind: 'wireMismatch',
        diagnostics: wireMismatch,
        clicks: [
          'Mealy machine',
          'Mealy machine',
          'Series',
          'Output machine of Mealy machine 1',
          'Input first of Series 3',
          'Output machine of Mealy machine 2',
          'Input second of Series 3',
        ],
        refused: 'Series 3',
        status: 'Lean refuses the design: 1 refusal.',
      },
      {
        scheme,
        kind: 'parameterType',
        diagnostics: parameterType,
        clicks: ['Mealy machine'],
        refused: 'Mealy machine 1',
        status: 'Lean refuses the design: 1 refusal.',
      },
      {
        scheme,
        kind: 'missingInput',
        diagnostics: missingInput,
        clicks: ['Map output'],
        refused: 'Map output 1',
        status: 'Lean refuses the design: 1 refusal.',
      },
    ]),
  )(
    'draws what Lean refuses of a design, $kind, in the $scheme scheme',
    ({ scheme, diagnostics, clicks, refused, status }) =>
      Effect.gen(function* () {
        globalThis.localStorage.setItem(schemeKey, scheme);
        const rendered = yield* ssr(
          EditorNoDeps.pipe(
            Component.provide(
              Layer.mergeAll(
                CheckDesign.layerTest(diagnostics),
                ExportProgram.layerTest(EditorMessage.ExportedProgram({ files: [] })),
                Capabilities.Capabilities.layerTest(Option.some(development)),
                CopyDesign.layer.pipe(Layer.provide(Clipboard.layer)),
                localStorage,
                sourceLayer.pipe(Layer.provideMerge(Repositories.layerNone)),
                Stars.layerTest([]),
              ),
            ),
          ),
          {},
          { static: true },
        );
        yield* TestHost.settle;
        // Clicks the button of the document that its text or its label names, and lets the editor settle.
        const click = (name: string) =>
          Effect.gen(function* () {
            [...rendered.container.querySelectorAll<HTMLElement>('button')]
              .find(
                (button) =>
                  button.getAttribute('aria-label') === name ||
                  (button.getAttribute('aria-label') === null && button.textContent === name),
              )
              ?.click();
            yield* TestHost.settle;
          });

        yield* Effect.forEach([...clicks, 'Check'], click, { discard: true });
        // The box Lean refuses, which a click selects, so that the inspector shows it.
        const box = rendered.container.querySelector<HTMLElement>(
          `[role="group"][aria-label="${refused}"]`,
        );
        box?.click();
        yield* TestHost.settle;

        expect(rendered.document.documentElement.getAttribute('data-scheme')).toBe(scheme);
        expect(
          rendered.container.querySelector('[aria-label="Canvas"] [role="status"]')?.textContent,
        ).toBe(status);
        expect(box?.getAttribute('aria-description')).toBe(diagnostics.refusals[0]?.message);
        expect(rendered.container.querySelector('[aria-label="Inspector"]')?.textContent).toContain(
          diagnostics.refusals[0]?.message,
        );
        // The two machines of the series are edged alike and the series in the danger, and the wire Lean refuses is drawn otherwise than the one it does not, over the bands of the ground under both, which are alike.
        expect(
          new Set(
            [
              ...rendered.container.querySelectorAll(
                '[aria-label="Canvas"] [role="group"][tabindex]',
              ),
            ].map((drawn) => drawn.getAttribute('class')),
          ).size,
        ).toBe(clicks.length === 1 ? 1 : 2);
        expect(
          new Set(
            [
              ...rendered.container.querySelectorAll(
                '[aria-label="Canvas"] svg[width="1"] path:not([pointer-events])',
              ),
            ].map((wire) => wire.getAttribute('class')),
          ).size,
        ).toBe(clicks.length === 1 ? 0 : 3);
      }).pipe(Effect.provide(TestHost.layer())),
  );

  it.effect.each(
    (['light', 'dark'] as const).flatMap((scheme) => [
      {
        scheme,
        kind: 'no checker',
        offer: Option.none(),
        controls: [],
        notice: false,
        expert: false,
      },
      {
        scheme,
        kind: 'a checker of another image',
        offer: Option.some({ ...production, image: 'another' }),
        controls: [],
        notice: true,
        expert: false,
      },
      {
        scheme,
        kind: 'the checker of production',
        offer: Option.some(production),
        controls: ['Check', 'Run'],
        notice: false,
        expert: false,
      },
      {
        scheme,
        kind: 'the development server',
        offer: Option.some(development),
        controls: ['Check', 'Run'],
        notice: false,
        expert: true,
      },
    ]),
  )(
    'offers what $kind offers, in the $scheme scheme',
    ({ scheme, offer, controls, notice, expert }) =>
      Effect.gen(function* () {
        globalThis.localStorage.setItem(schemeKey, scheme);
        const rendered = yield* ssr(
          EditorNoDeps.pipe(
            Component.provide(
              Layer.mergeAll(
                CheckDesign.layerTest(accepted),
                ExportProgram.layerTest(EditorMessage.ExportedProgram({ files: [] })),
                Capabilities.Capabilities.layerTest(offer),
                CopyDesign.layer.pipe(Layer.provide(Clipboard.layer)),
                localStorage,
                sourceLayer.pipe(Layer.provideMerge(Repositories.layerNone)),
                Stars.layerTest([]),
              ),
            ),
          ),
          {},
          { static: true },
        );
        yield* TestHost.settle;
        // The texts of the buttons of the document.
        const buttons = [...rendered.container.querySelectorAll<HTMLElement>('button')].map(
          (button) => button.textContent,
        );

        expect(rendered.document.documentElement.getAttribute('data-scheme')).toBe(scheme);
        expect(buttons.filter((text) => text === 'Check' || text === 'Run')).toStrictEqual(
          controls,
        );
        expect(
          rendered.container
            .querySelector('[aria-label="Notifications"]')
            ?.textContent?.includes('The checker holds another image of the theory') ?? false,
        ).toBe(notice);
        // The palette offers the plumbing and the boxes the checker of production takes everywhere, and every primitive where the checker elaborates Lean.
        expect([buttons.includes('Add'), buttons.includes('Delay')]).toStrictEqual([true, true]);
        expect(buttons.includes('Mealy machine')).toBe(expert);
      }).pipe(Effect.provide(TestHost.layer())),
  );

  it.effect.each([
    { scheme: 'light', offer: production, labels: ['Numerator', 'Denominator'] },
    { scheme: 'dark', offer: production, labels: ['Numerator', 'Denominator'] },
    {
      scheme: 'light',
      offer: development,
      labels: ['Numerator', 'Denominator', 'initial in Lean'],
    },
    { scheme: 'dark', offer: development, labels: ['Numerator', 'Denominator', 'initial in Lean'] },
  ] as const)(
    'writes the initial value of a delay in the fields of a rational number, in the $scheme scheme, a text of Lean beside them only where the checker elaborates one: $labels',
    ({ scheme, offer, labels }) =>
      Effect.gen(function* () {
        globalThis.localStorage.setItem(schemeKey, scheme);
        const rendered = yield* ssr(
          EditorNoDeps.pipe(
            Component.provide(
              Layer.mergeAll(
                CheckDesign.layerTest(accepted),
                ExportProgram.layerTest(EditorMessage.ExportedProgram({ files: [] })),
                Capabilities.Capabilities.layerTest(Option.some(offer)),
                CopyDesign.layer.pipe(Layer.provide(Clipboard.layer)),
                localStorage,
                sourceLayer.pipe(Layer.provideMerge(Repositories.layerNone)),
                Stars.layerTest([]),
              ),
            ),
          ),
          {},
          { static: true },
        );
        yield* TestHost.settle;
        ['Delay', 'Add'].forEach((title) =>
          [...rendered.container.querySelectorAll<HTMLElement>('button')]
            .find((button) => button.textContent === title)
            ?.click(),
        );
        yield* TestHost.settle;
        // The wire from the delay into the sum gives the delay its type, and the delay is selected again.
        rendered.container
          .querySelector<HTMLElement>('[aria-label="Output output of Delay 1"]')
          ?.click();
        yield* TestHost.settle;
        rendered.container
          .querySelector<HTMLElement>('[aria-label="Input first of Add 2"]')
          ?.click();
        yield* TestHost.settle;
        [...rendered.container.querySelectorAll<HTMLElement>('[role="treeitem"]')]
          .find((item) => item.textContent?.startsWith('Delay 1'))
          ?.click();
        yield* TestHost.settle;
        // The settings of the box, from the name of the parameter to the coordinates.
        const inspector = rendered.container.querySelector('[aria-label="Inspector"]');

        expect(rendered.document.documentElement.getAttribute('data-scheme')).toBe(scheme);
        expect(inspector?.querySelector('fieldset legend')?.textContent).toBe('initial');
        expect(
          [...(inspector?.querySelectorAll('label') ?? [])]
            .map((label) => label.textContent)
            .filter((text) => text !== 'Name' && text !== 'X' && text !== 'Y'),
        ).toStrictEqual(labels);
      }).pipe(Effect.provide(TestHost.layer())),
  );

  it.effect.each([
    {
      scheme: 'light',
      offer: production,
      title: 'Add',
      ports: ['Input first', 'Input second', 'Output output'],
    },
    {
      scheme: 'dark',
      offer: production,
      title: 'Add',
      ports: ['Input first', 'Input second', 'Output output'],
    },
    { scheme: 'light', offer: development, title: 'Of function', ports: ['Output machine'] },
    { scheme: 'dark', offer: development, title: 'Of function', ports: ['Output machine'] },
  ] as const)(
    'gives a box placed before any box of the plumbing the ports of a box of signals where every design is a diagram of signals, and a box of a machine its machine where the checker elaborates Lean, in the $scheme scheme: $title, $ports',
    ({ scheme, offer, title, ports }) =>
      Effect.gen(function* () {
        globalThis.localStorage.setItem(schemeKey, scheme);
        const rendered = yield* ssr(
          EditorNoDeps.pipe(
            Component.provide(
              Layer.mergeAll(
                CheckDesign.layerTest(accepted),
                ExportProgram.layerTest(EditorMessage.ExportedProgram({ files: [] })),
                Capabilities.Capabilities.layerTest(Option.some(offer)),
                CopyDesign.layer.pipe(Layer.provide(Clipboard.layer)),
                localStorage,
                sourceLayer.pipe(Layer.provideMerge(Repositories.layerNone)),
                Stars.layerTest([]),
              ),
            ),
          ),
          {},
          { static: true },
        );
        yield* TestHost.settle;
        [...rendered.container.querySelectorAll<HTMLElement>('button')]
          .find((button) => button.textContent === title)
          ?.click();
        yield* TestHost.settle;
        // The ports of the selected box, as the inspector lists them, each by its side and its name.
        const inspector = rendered.container.querySelector('[aria-label="Inspector"]');

        expect(rendered.document.documentElement.getAttribute('data-scheme')).toBe(scheme);
        expect(
          [...(inspector?.querySelectorAll('span') ?? [])]
            .map((span) => span.textContent)
            .filter((text) => /^(?:Input|Output) /.test(text)),
        ).toStrictEqual(ports);
      }).pipe(Effect.provide(TestHost.layer())),
  );
});

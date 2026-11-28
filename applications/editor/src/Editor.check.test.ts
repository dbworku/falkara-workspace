// @vitest-environment happy-dom
import { Clipboard } from '@effect/platform-browser';
import { Component } from '@effect/ui';
import { HtmlLocator, HtmlScene, ssr } from '@effect/ui/html/testing';
import { Locator, Story, TestHost } from '@effect/ui/testing';
import { afterEach, describe, expect, it } from '@effect/vitest';
import { Effect, Layer, Option } from 'effect';
import { HttpClient, HttpClientResponse } from 'effect/http';

import * as Design from '#src/Design';
import type * as Diagnostics from '#src/Diagnostics';
import { CheckDesign, CopyDesign, Editor, EditorNoDeps } from '#src/Editor';
import { EditorMessage, diagnosticsOf, isStale } from '#src/EditorDefinition';
import { schemeKey } from '#src/Scheme';
import { localStorage } from '#src/Storage';

/** The status of the canvas, which counts the boxes and the wires and says how the last check of the design stands. */
const canvasStatus = Locator.inside(
  HtmlLocator.role('region', { name: 'Canvas' }),
  Locator.attr('role', 'status'),
);

/** The inspector, which shows what Lean says of the selected box and its texts in Lean and Effect. */
const inspector = HtmlLocator.role('complementary', { name: 'Inspector' });

/** What the translator writes of a design Lean accepts: a Mealy machine and the machine that maps its outputs, `box-1` and `box-2`, each with its type and its term. */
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

/** What the translator writes of two Mealy machines in series, `box-3`, whose second wire carries a machine the port does not take. */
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

/** What the translator writes of a Mealy machine, `box-1`, whose structure is no function of a state and an input. */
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

/** What the translator writes of the machine that maps the outputs of a machine, `box-1`, with no machine wired into it. */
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
  CheckDesign.make({ design: Design.empty, run: false }).effect.pipe(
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
      const message = yield* CheckDesign.make({ design: Design.empty, run: true }).effect.pipe(
        Effect.provide(CheckDesign.layerTest(accepted, { 'box-2': ['2', '8'] })),
      );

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
});

describe('view', () => {
  it.effect(
    'shows the definition and the signature of the primitive of the selected box, and no term before a check',
    () =>
      Effect.gen(function* () {
        const scene = yield* HtmlScene.make(Editor, {});

        scene
          .click(HtmlLocator.role('button', { name: 'Series' }))
          .expect(HtmlLocator.role('group', { name: 'Definition of Series in Lean' }))
          .toHaveText(/^def MealyMachine\.series \{Input Middle Output : Type u\}/)
          .expect(HtmlLocator.role('group', { name: 'Signature of Series in Effect' }))
          .toHaveText(/^export interface Series \{/)
          .expect(Locator.inside(inspector, Locator.text('Not checked yet.')))
          .toHaveCount(2);
      }),
  );

  it.effect(
    'runs the design, announces that its program ran, and shows the outputs of the selected box',
    () =>
      Effect.gen(function* () {
        const scene = yield* HtmlScene.make(Editor, {});
        const message = yield* CheckDesign.make({ design: Design.empty, run: true }).effect.pipe(
          Effect.provide(CheckDesign.layerTest(accepted, { 'box-2': ['2', '8', '18'] })),
        );
        scene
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
        const scene = yield* HtmlScene.make(Editor, {});
        const message = yield* checkedWith(accepted);
        scene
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
        const scene = yield* HtmlScene.make(Editor, {});
        const message = yield* checkedWith(accepted);
        scene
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
          .toHaveCount(2)
          .expect(HtmlLocator.role('group', { name: 'Checked term of Mealy machine 1 in Lean' }))
          .toBeAbsent();
      }),
  );

  it.effect(
    'marks a wire whose types Lean refuses, and the box it enters, and says why beside the input',
    () =>
      Effect.gen(function* () {
        const scene = yield* HtmlScene.make(Editor, {});
        const message = yield* checkedWith(wireMismatch);
        const refusal = wireMismatch.refusals[0]?.message ?? '';
        scene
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
      const scene = yield* HtmlScene.make(Editor, {});
      const message = yield* checkedWith(parameterType);
      const refusal = parameterType.refusals[0]?.message ?? '';
      scene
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
      const scene = yield* HtmlScene.make(Editor, {});
      const message = yield* checkedWith(missingInput);
      const refusal = missingInput.refusals[0]?.message ?? '';
      scene.click(HtmlLocator.role('button', { name: 'Map output' }));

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
      const scene = yield* HtmlScene.make(Editor, {});

      scene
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

describe('CheckDesign', () => {
  it.effect('posts the design file and reads the diagnostics the server answers', () =>
    Effect.gen(function* () {
      const posted: Array<{ method: string; url: string; body: string }> = [];

      const message = yield* CheckDesign.make({ design: Design.empty, run: false }).effect.pipe(
        Effect.provide(
          CheckDesign.layer.pipe(
            Layer.provide(
              Layer.succeed(
                HttpClient.HttpClient,
                HttpClient.make((request, url) =>
                  Effect.sync(() => {
                    posted.push({
                      method: request.method,
                      url: url.pathname,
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
        { method: 'POST', url: '/design/check', body: '{\n  "boxes": [],\n  "wires": []\n}' },
      ]);
    }),
  );

  it.effect('posts a design to be run and reads the outputs the server answers', () =>
    Effect.gen(function* () {
      const posted: Array<string> = [];

      const message = yield* CheckDesign.make({ design: Design.empty, run: true }).effect.pipe(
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
      const message = yield* CheckDesign.make({ design: Design.empty, run: false }).effect.pipe(
        Effect.provide(
          CheckDesign.layer.pipe(
            Layer.provide(
              Layer.succeed(
                HttpClient.HttpClient,
                HttpClient.make((request) =>
                  Effect.succeed(
                    HttpClientResponse.fromWeb(
                      request,
                      new Response('Expected the translator to exit with 0', { status: 500 }),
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
      const message = yield* CheckDesign.make({ design: Design.empty, run: false }).effect.pipe(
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
                CopyDesign.layer.pipe(Layer.provide(Clipboard.layer)),
                localStorage,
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
});

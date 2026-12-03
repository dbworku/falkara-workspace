// @vitest-environment happy-dom
import { HtmlCommand, HtmlFiles } from '@effect/ui/html';
import { HtmlLocator, HtmlScene, ssr } from '@effect/ui/html/testing';
import { Locator, Story, TestHost } from '@effect/ui/testing';
import { afterEach, describe, expect, it } from '@effect/vitest';
import { Effect, Exit, Rational, Schema } from 'effect';

import * as Design from '#src/Design';
import { Editor } from '#src/Editor';
import { EditorMessage } from '#src/EditorDefinition';
import * as Examples from '#src/Examples';
import { CopyDesign, OpenDesign } from '#src/FileUpdate';
import * as Palette from '#src/Palette';
import { schemeKey } from '#src/Scheme';

import accumulatorFile from '../designs/Accumulator.wiring.json';
import twiceFile from '../designs/Twice.wiring.json';

/** A design file as a person keeps it: a Mealy machine wired into the machine that maps its outputs, numbered `box-1` and `box-5`, as after three boxes were deleted. */
const wired: Design.Design = {
  boxes: [
    {
      id: 'box-1',
      primitive: 'MealyMachine.make',
      position: { x: 32, y: 32 },
      parameters: { structure: 'fun (state input : Rat) => (state + input, state + input)' },
    },
    {
      id: 'box-5',
      primitive: 'MealyMachine.mapOutput',
      position: { x: 320, y: 32 },
      parameters: { f: 'fun total => total * 2' },
    },
  ],
  wires: [{ from: { box: 'box-1', port: 'machine' }, to: { box: 'box-5', port: 'machine' } }],
};

/** The file the person chooses, which holds the design `wired` as the editor writes it. */
const wiredFile = new File([JSON.stringify(wired, null, 2)], 'Wired.design.json', {
  type: 'application/json',
});

/** The name of the design file in the header of the inspector. */
const fileName = (name: string) =>
  Locator.inside(
    HtmlLocator.role('complementary', { name: 'Inspector' }),
    HtmlLocator.role('heading', { name }),
  );

/** The notifications over the canvas, which say how the last opening or copy went. */
const notifications = HtmlLocator.role('region', { name: 'Notifications' });

/** The dot of the header that marks changes no file keeps. */
const unsaved = HtmlLocator.role('img', { name: 'Unsaved changes' });

describe('OpenDesign', () => {
  it.effect('opens a file that holds a design whose wires unify', () =>
    Effect.gen(function* () {
      const message = yield* OpenDesign.make({ file: wiredFile, expert: true }).effect;

      expect(message).toStrictEqual(
        EditorMessage.OpenedDesign({ name: 'Wired.design.json', design: wired }),
      );
    }),
  );

  it.effect('refuses a file that holds no JSON', () =>
    Effect.gen(function* () {
      const file = new File(['{"boxes":'], 'Broken.design.json');

      const message = yield* OpenDesign.make({ file, expert: true }).effect;

      expect(message).toStrictEqual(
        EditorMessage.RefusedDesign({
          name: 'Broken.design.json',
          reason: 'The file holds no design: Expected a valid JSON string',
        }),
      );
    }),
  );

  it.effect('refuses a file whose wire joins no box of the design', () =>
    Effect.gen(function* () {
      const file = new File(
        [JSON.stringify({ boxes: [], wires: [wired.wires[0]] })],
        'Unjoined.design.json',
      );

      const message = yield* OpenDesign.make({ file, expert: true }).effect;

      expect(message).toStrictEqual(
        EditorMessage.RefusedDesign({
          name: 'Unjoined.design.json',
          reason:
            'The file holds no design: A wire joins a box that the design lacks\n  at ["wires"]',
        }),
      );
    }),
  );

  it.effect('refuses a file whose wire does not unify, as the editor never draws one', () =>
    Effect.gen(function* () {
      const file = new File(
        [
          JSON.stringify({
            boxes: [
              {
                id: 'box-1',
                primitive: 'MealyMachine.behavior',
                position: { x: 0, y: 0 },
                parameters: { state: '0', inputs: "Stream'.const 1" },
              },
              wired.boxes[1],
            ],
            wires: [
              { from: { box: 'box-1', port: 'behavior' }, to: { box: 'box-5', port: 'machine' } },
            ],
          }),
        ],
        'Mismatched.design.json',
      );

      const message = yield* OpenDesign.make({ file, expert: true }).effect;

      expect(message).toStrictEqual(
        EditorMessage.RefusedDesign({
          name: 'Mismatched.design.json',
          reason:
            'The wire from behavior of box-1 into machine of box-5 does not unify: the output gives Stream ?box-1.Output, and the input takes MealyMachine ?box-5.Input ?box-5.Output ?box-5.State.',
        }),
      );
    }),
  );

  it.effect.each([
    { name: 'Accumulator.wiring.json', json: accumulatorFile },
    { name: 'Twice.wiring.json', json: twiceFile },
  ])(
    'opens the diagram of signals $name of the program `design`, with the values of its parameters',
    ({ name, json }) =>
      Effect.gen(function* () {
        const design = Schema.decodeUnknownExit(Design.Design)(json);

        const message = yield* OpenDesign.make({
          file: new File([JSON.stringify(json)], name, { type: 'application/json' }),
          expert: true,
        }).effect;

        expect(
          Exit.map(design, (decoded) => EditorMessage.OpenedDesign({ name, design: decoded })),
        ).toStrictEqual(Exit.succeed(message));
        expect(
          Exit.map(design, (decoded) => decoded.boxes.find((box) => box.id === 'box-2')?.values),
        ).toStrictEqual(Exit.succeed({ initial: Rational.fromBigInt(0n) }));
      }),
  );

  it.effect('refuses a diagram of signals whose loop runs through no delay', () =>
    Effect.gen(function* () {
      const file = new File(
        [
          JSON.stringify({
            boxes: accumulatorFile.boxes,
            wires: [
              ...accumulatorFile.wires.filter((wire) => wire.to.port !== 'second'),
              { from: { box: 'box-4', port: 'output' }, to: { box: 'box-3', port: 'second' } },
            ],
          }),
        ],
        'Looped.wiring.json',
      );

      const message = yield* OpenDesign.make({ file, expert: true }).effect;

      expect(message).toStrictEqual(
        EditorMessage.RefusedDesign({
          name: 'Looped.wiring.json',
          reason:
            'The wire from output of box-4 into second of box-3 closes a loop through no delay.',
        }),
      );
    }),
  );
});

describe('update', () => {
  it.effect(
    'opens the file chosen in place of the design, from the origin, and numbers the next box after those of the file',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        const opened = yield* OpenDesign.make({ file: wiredFile, expert: true }).effect;
        story
          .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
          .send(EditorMessage.PressedCanvasArrow({ key: 'ArrowLeft' }));

        story
          .send(EditorMessage.ClickedOpen())
          .expectExact(HtmlFiles.Pick)
          .resolve(HtmlFiles.Pick, { opened: true, files: [wiredFile] })
          .expectExact(OpenDesign)
          .resolve(OpenDesign, opened);

        expect(story.model.design).toStrictEqual(wired);
        expect(story.model.selected).toBeNull();
        expect(story.model.view).toStrictEqual({ x: 0, y: 0, zoom: 1 });
        expect(story.model.file).toStrictEqual({ name: 'Wired.design.json', design: wired });
        story.send(
          EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }),
        );
        expect(story.model.design.boxes.map((box) => box.id)).toStrictEqual([
          'box-1',
          'box-5',
          'box-6',
        ]);
      }),
  );

  it.effect('reads nothing when the picker is dismissed', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});

      story
        .send(EditorMessage.ClickedOpen())
        .resolve(HtmlFiles.Pick, { opened: true, files: [] })
        .expectNone();

      expect(story.model.design).toStrictEqual(Design.empty);
      expect(story.model.file).toBeNull();
    }),
  );

  it.effect('keeps the design on the canvas when the file is refused', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story.send(
        EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }),
      );
      const design = story.model.design;

      story
        .send(EditorMessage.ClickedOpen())
        .resolve(HtmlFiles.Pick, { opened: true, files: [wiredFile] })
        .resolve(
          OpenDesign,
          EditorMessage.RefusedDesign({ name: 'Wired.design.json', reason: 'A reason.' }),
        );

      expect(story.model.design).toStrictEqual(design);
      expect(story.model.file).toBeNull();
      expect(story.model.toasts.map(({ kind, text }) => ({ kind, text }))).toStrictEqual([
        { kind: 'error', text: 'Could not open Wired.design.json. A reason.' },
      ]);
    }),
  );
});

describe('view', () => {
  it.effect(
    'names the file opened from its menu in the header, and marks the changes it does not keep',
    () =>
      Effect.gen(function* () {
        const scene = yield* HtmlScene.make(Editor, {});
        const opened = yield* OpenDesign.make({ file: wiredFile, expert: true }).effect;

        scene
          .subscription(
            'capabilities',
            EditorMessage.AnsweredCapabilities({
              offer: { check: true, run: true, expert: true, image: Palette.image },
            }),
          )
          .expect(fileName('Untitled design'))
          .toExist()
          .click(HtmlLocator.role('button', { name: 'File' }))
          .resolve(HtmlCommand.Focus, { found: true })
          .click(HtmlLocator.role('menuitem', { name: /^Open…/ }))
          .expectExact(HtmlFiles.Pick)
          .resolve(HtmlFiles.Pick, { opened: true, files: [wiredFile] })
          .resolve(OpenDesign, opened)
          .expect(fileName('Wired.design.json'))
          .toExist()
          .expect(Locator.inside(notifications, Locator.text('Opened Wired.design.json.')))
          .toExist()
          .expect(HtmlLocator.role('group', { name: 'Map output 5' }))
          .toExist()
          .expect(unsaved)
          .toHaveCount(0)
          .click(HtmlLocator.role('button', { name: 'Mealy machine' }))
          .expect(unsaved)
          .toHaveCount(1);
      }),
  );

  it.effect('says in a notification what was copied, and why a file was refused', () =>
    Effect.gen(function* () {
      const scene = yield* HtmlScene.make(Editor, {});

      scene
        .click(HtmlLocator.role('button', { name: 'File' }))
        .resolve(HtmlCommand.Focus, { found: true })
        .click(HtmlLocator.role('menuitem', { name: 'Copy as JSON' }))
        .resolve(
          CopyDesign,
          EditorMessage.SucceededCopyDesign({ json: '{\n  "boxes": [],\n  "wires": []\n}' }),
        )
        .expect(Locator.inside(notifications, Locator.text('Copied the design file as JSON.')))
        .toExist()
        .fireDocument('keydown', { key: 'o', meta: true })
        .resolve(HtmlFiles.Pick, { opened: true, files: [wiredFile] })
        .resolve(
          OpenDesign,
          EditorMessage.RefusedDesign({
            name: 'Wired.design.json',
            reason: 'The browser could not read the file.',
          }),
        )
        .expect(
          Locator.inside(
            notifications,
            Locator.text('Could not open Wired.design.json. The browser could not read the file.'),
          ),
        )
        .toExist();
    }),
  );
});

describe('examples', () => {
  // The key-value store of the browser starts empty in every test and is emptied after it, so that no test reads the choice of another.
  afterEach(() => {
    globalThis.localStorage.clear();
  });

  it.effect.each(Examples.examples)(
    'opens the example $title as its file, named by it, in one step of the history',
    ({ name, text }) =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});

        story.send(EditorMessage.ChoseExample({ name }));

        expect(Exit.succeed(story.model.design)).toStrictEqual(Design.fromJson(text));
        expect(story.model.file).toStrictEqual({ name, design: story.model.design });
        expect(story.model.history).toStrictEqual({ past: [Design.empty], future: [] });
        expect(story.model.toasts.map(({ kind, text }) => ({ kind, text }))).toStrictEqual([
          { kind: 'success', text: `Opened ${name}.` },
        ]);
      }),
  );

  it.effect('lists the examples in the menu of the file, and opens the one chosen', () =>
    Effect.gen(function* () {
      const scene = yield* HtmlScene.make(Editor, {});

      scene
        .click(HtmlLocator.role('button', { name: 'File' }))
        .resolve(HtmlCommand.Focus, { found: true })
        .expect(HtmlLocator.role('menuitem', { name: 'Accumulator' }))
        .toExist()
        .expect(HtmlLocator.role('menuitem', { name: 'Threshold' }))
        .toExist()
        .click(HtmlLocator.role('menuitem', { name: 'Twice' }))
        .expect(fileName('Twice.wiring.json'))
        .toExist()
        .expect(Locator.inside(notifications, Locator.text('Opened Twice.wiring.json.')))
        .toExist();
    }),
  );

  it.effect('offers the examples on the empty canvas, and opens the one chosen', () =>
    Effect.gen(function* () {
      const scene = yield* HtmlScene.make(Editor, {});
      const examples = HtmlLocator.role('group', { name: 'Examples' });

      scene
        .expect(Locator.inside(examples, HtmlLocator.role('button', { name: 'Accumulator' })))
        .toHaveAttribute('title', Examples.examples[0]?.description ?? '')
        .click(Locator.inside(examples, HtmlLocator.role('button', { name: 'Threshold' })))
        .expect(fileName('Threshold.wiring.json'))
        .toExist()
        .expect(examples)
        .toHaveCount(0);
    }),
  );

  it.effect.each([
    { stored: 'light', scheme: 'light' },
    { stored: 'dark', scheme: 'dark' },
  ])('offers every example on the empty canvas in the $scheme scheme', ({ stored, scheme }) =>
    Effect.gen(function* () {
      globalThis.localStorage.setItem(schemeKey, stored);

      const rendered = yield* ssr(Editor, {}, { static: true });
      yield* TestHost.settle;

      expect(rendered.document.documentElement.getAttribute('data-scheme')).toBe(scheme);
      expect(
        [
          ...rendered.container.querySelectorAll(
            '[aria-label="Canvas"] [aria-label="Examples"] button',
          ),
        ].map((button) => [button.textContent, button.getAttribute('title')]),
      ).toStrictEqual(Examples.examples.map(({ title, description }) => [title, description]));
    }).pipe(Effect.provide(TestHost.layer())),
  );
});

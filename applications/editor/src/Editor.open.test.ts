import { afterEach, describe, expect, it } from '@effect/vitest';
import { Effect, Exit, Option, Rational, Schema } from 'effect';
// @vitest-environment happy-dom
import { HtmlCommand, HtmlFiles } from 'effect/ui/html';
import { HtmlLocator, HtmlScene, ssr } from 'effect/ui/html/testing';
import { Locator, Story, TestHost } from 'effect/ui/testing';

import * as Design from '#src/Design';
import { Editor } from '#src/Editor';
import { EditorMessage } from '#src/EditorDefinition';
import * as Examples from '#src/Examples';
import { CopyDesign, OpenDesign } from '#src/FileUpdate';
import * as Geometry from '#src/Geometry';
import * as Palette from '#src/Palette';
import { schemeKey } from '#src/Scheme';
import { unit } from '#src/StartView';
import { ModeRadioGroup } from '#src/ViewParts';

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

/** The answer of the development server, which checks and runs a design, so that Check and Run have keys to hear. */
const development = EditorMessage.AnsweredCapabilities({
  offer: { check: true, run: true, expert: true, image: Palette.image },
});

/** The event of a switch of the mode that picks a mode, as the radio group of the kit emits it. */
const pickedOf = (mode: Palette.Mode) => ({ _tag: 'Picked' as const, value: mode });

/** The card of an example on the empty canvas, by the name of its file, named by its title and its description. */
const cardOf = (name: string) =>
  HtmlLocator.role('button', {
    name: Option.match(Examples.named(name), { onNone: () => name, onSome: Examples.labelOf }),
  });

/** The card Blank of the start screen in a mode. */
const blank = (mode: string) =>
  HtmlLocator.role('button', { name: `Blank: An empty canvas in ${mode}` });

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
        const scene = (yield* HtmlScene.make(Editor, {})).fireDocument('keydown', {
          key: 'Escape',
        });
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
        .fireDocument('keydown', { key: 'Escape' })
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
  it('lays the start screen out on the grid of the canvas, its unit a step of that grid', () => {
    expect(unit).toBe(Geometry.gridStep);
  });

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
        .fireDocument('keydown', { key: 'Escape' })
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

  it('gives every example one mode, the examples of each mode from the simplest, and the design its file holds', () => {
    expect(Examples.ofMode('signals').map(({ title }) => title)).toStrictEqual([
      'Accumulator',
      'Twice',
      'Threshold',
    ]);
    expect(Examples.ofMode('circuits').map(({ title }) => title)).toStrictEqual(['Parity']);
    expect(
      Palette.modes
        .flatMap(({ mode }) => Examples.ofMode(mode))
        .map(({ name }) => name)
        .toSorted(),
    ).toStrictEqual(Examples.examples.map(({ name }) => name).toSorted());
    for (const example of Examples.examples) {
      expect(Exit.succeed(example.design)).toStrictEqual(Design.fromJson(example.text));
      expect(example.thumbnail.boxes).toHaveLength(example.design.boxes.length);
      expect(example.thumbnail.wires).toHaveLength(example.design.wires.length);
    }
  });

  it.effect(
    'offers one row of the mode, Blank and then its examples, each with its size, what it computes and its run, and opens the one chosen',
    () =>
      Effect.gen(function* () {
        const scene = yield* HtmlScene.make(Editor, {});
        const examples = HtmlLocator.role('group', { name: 'Starting points in Signals' });
        const accumulator = Option.getOrThrow(Examples.named('Accumulator.wiring.json'));

        scene
          .expect(Locator.inside(examples, HtmlLocator.role('button')))
          .toHaveCount(1 + Examples.ofMode('signals').length)
          .expect(Locator.inside(examples, blank('Signals')))
          .toExist()
          // Blank invites rather than instructs, with no keys under its words.
          .expect(
            Locator.text('Unleash your creativity or just wander around. No pressure!', {
              exact: true,
            }),
          )
          .toExist()
          .expect(Locator.text('Double-click', { exact: true }))
          .toHaveCount(0)
          .expect(Locator.inside(examples, cardOf('Accumulator.wiring.json')))
          .toHaveAttribute('title', accumulator.description)
          .expect(Locator.text('4 boxes', { exact: true }))
          .toHaveCount(0)
          .expect(Locator.text('A running total', { exact: true }))
          .toExist()
          .expect(Locator.text('→', { exact: true }))
          .toHaveCount(Examples.ofMode('signals').length)
          .expect(HtmlLocator.role('button', { name: 'Start your own' }))
          .toHaveCount(0);
      }),
  );

  it.effect('opens the example chosen', () =>
    Effect.gen(function* () {
      const scene = yield* HtmlScene.make(Editor, {});
      const examples = HtmlLocator.role('group', { name: 'Starting points in Signals' });

      scene
        .expect(Locator.inside(examples, cardOf('Accumulator.wiring.json')))
        .toExist()
        .click(Locator.inside(examples, cardOf('Threshold.wiring.json')))
        .expect(fileName('Threshold.wiring.json'))
        .toExist()
        .expect(examples)
        .toHaveCount(0);
    }),
  );

  it.effect(
    'leaves the start screen by Blank for a blank canvas in the mode chosen, its clusters in place, its hints in its middle until the first box',
    () =>
      Effect.gen(function* () {
        const scene = yield* HtmlScene.make(Editor, {});
        const examples = HtmlLocator.role('group', { name: 'Starting points in Circuits' });
        const hints = Locator.text('to add a box');
        const zoomIn = HtmlLocator.role('button', { name: 'Zoom in' });

        scene
          .expect(zoomIn)
          .toHaveCount(0)
          .expect(hints)
          .toHaveCount(0)
          .childEmit(ModeRadioGroup, 'startMode', pickedOf('circuits'))
          .click(blank('Circuits'))
          .resolve(HtmlCommand.Focus, { found: true })
          .expect(examples)
          .toHaveCount(0)
          .expect(zoomIn)
          .toExist()
          .expect(hints)
          .toExist()
          .expect(
            Locator.inside(
              HtmlLocator.role('complementary', { name: 'Palette' }),
              HtmlLocator.role('radio', { name: 'Circuits' }),
            ),
          )
          .toHaveAttribute('aria-checked', 'true')
          .click(HtmlLocator.role('button', { name: 'And' }))
          .expect(hints)
          .toHaveCount(0);
      }),
  );

  // What Signals is, in its segment, and what Accumulator computes and its run, as the room of a window sheds them: at 1200 by 720 pixels, about the smallest window the start screen is made for, all of it; on a window too narrow for the slider with two lines, the segments show their names alone.
  it.effect.each([
    { width: 1200, height: 720, summaries: 1, lines: 1 },
    { width: 1200, height: 540, summaries: 1, lines: 0 },
    { width: 540, height: 800, summaries: 0, lines: 1 },
  ])(
    'sheds the text of the start screen in a window $width by $height pixels, the diagrams shrinking first, what the examples compute and their runs last, and the second lines of the slider on a narrow window',
    ({ width, height, summaries, lines }) =>
      Effect.gen(function* () {
        const scene = yield* HtmlScene.make(Editor, {});

        // The browser tells the size of the window through a Subscription, which a Scene runs not, so the test gives it.
        scene
          .subscription('window', EditorMessage.ResizedWindow({ width, height }))
          .expect(cardOf('Accumulator.wiring.json'))
          .toExist()
          .expect(Locator.text('A running total', { exact: true }))
          .toHaveCount(lines)
          .expect(Locator.text('→', { exact: true }))
          .toHaveCount(lines * Examples.ofMode('signals').length)
          .expect(Locator.text(Palette.modes[0]?.summary ?? '', { exact: true }))
          .toHaveCount(summaries)
          .expect(Locator.text(Palette.modes[0]?.description ?? '', { exact: true }))
          .toHaveCount(0);
      }),
  );

  it.effect('leaves the start screen by Escape as by Blank', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      expect(story.model.started).toBe(false);

      story.send(EditorMessage.PressedEscape());

      expect(story.model.started).toBe(true);
      expect(story.model.design).toStrictEqual(Design.empty);
    }),
  );

  it.effect(
    'brings the start screen back by New design, the design empty and untitled in one step of the history, and leaves it by any change of the design',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story.send(EditorMessage.ChoseExample({ name: 'Twice.wiring.json' }));
        expect(story.model.started).toBe(true);
        const design = story.model.design;

        story
          .send(EditorMessage.ChoseFileItem({ item: 'new' }))
          .resolve(HtmlCommand.Focus, { found: true });

        expect(story.model.design).toStrictEqual(Design.empty);
        expect(story.model.file).toBeNull();
        expect(story.model.started).toBe(false);
        expect(story.model.history.past.at(-1)).toStrictEqual(design);
        story.send(EditorMessage.PressedUndo());
        expect(story.model.design).toStrictEqual(design);
        expect(story.model.started).toBe(true);
      }),
  );

  it.effect('restores the blank canvas the person left, as a reload returns to it', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      const { design, view, mode, collapsed, pinned, paletteWidth, rail } = story.model;

      story.send(
        EditorMessage.RestoredSession({
          design,
          view,
          mode,
          collapsed,
          pinned,
          paletteWidth,
          rail,
          inspectorWidth: story.model.inspectorWidth,
          inspectorFolded: false,
          file: null,
          started: true,
          connections: [],
          recent: [],
        }),
      );

      expect(story.model.started).toBe(true);
    }),
  );

  it.effect(
    'agrees on the mode between the cards of the start screen and the switch of the palette, the palette away while the start screen shows, and offers the examples of the mode chosen',
    () =>
      Effect.gen(function* () {
        const scene = yield* HtmlScene.make(Editor, {});
        const start = Locator.attr('data-start-screen');
        const palette = HtmlLocator.role('complementary', { name: 'Palette' });
        const circuitsOf = (place: typeof start) =>
          Locator.inside(place, HtmlLocator.role('radio', { name: 'Circuits' }));
        const signalsOf = (place: typeof start) =>
          Locator.inside(place, HtmlLocator.role('radio', { name: 'Signals' }));
        const parity = cardOf('Parity.wiring.json');

        // A scene runs no update of a child, so the switch picking a mode is the event it emits. The start screen is the one switch while it shows, the palette waiting beyond its edge; New design brings it back after a mode chosen in the palette.
        scene
          .expect(palette)
          .toHaveCount(0)
          .childEmit(ModeRadioGroup, 'startMode', pickedOf('circuits'))
          .expect(circuitsOf(start))
          .toHaveAttribute('aria-checked', 'true')
          .expect(parity)
          .toExist()
          .fireDocument('keydown', { key: 'Escape' })
          .expect(circuitsOf(palette))
          .toHaveAttribute('aria-checked', 'true')
          .childEmit(ModeRadioGroup, 'mode', pickedOf('signals'))
          .click(HtmlLocator.role('button', { name: 'File' }))
          .resolve(HtmlCommand.Focus, { found: true })
          .click(HtmlLocator.role('menuitem', { name: 'New design' }))
          .resolve(HtmlCommand.Focus, { found: true })
          .expect(signalsOf(start))
          .toHaveAttribute('aria-checked', 'true')
          .expect(parity)
          .toHaveCount(0);
      }),
  );

  it.effect(
    'draws neither panel nor cluster on the start screen, only its top row and cards, and the panels and the clusters once it is left, until New design brings it back',
    () =>
      Effect.gen(function* () {
        const scene = yield* HtmlScene.make(Editor, {});
        const palette = HtmlLocator.role('complementary', { name: 'Palette' });
        const inspector = HtmlLocator.role('complementary', { name: 'Inspector' });
        const zoomIn = HtmlLocator.role('button', { name: 'Zoom in' });
        const menu = HtmlLocator.role('button', { name: 'Theme' });

        scene
          .expect(palette)
          .toHaveCount(0)
          .expect(inspector)
          .toHaveCount(0)
          .expect(zoomIn)
          .toHaveCount(0)
          .expect(HtmlLocator.role('region', { name: 'Canvas' }))
          .toHaveCount(0)
          .expect(menu)
          .toExist()
          .click(blank('Signals'))
          .resolve(HtmlCommand.Focus, { found: true })
          .expect(palette)
          .toExist()
          .expect(inspector)
          .toExist()
          .expect(zoomIn)
          .toExist()
          .expect(menu)
          .toHaveCount(0)
          .click(HtmlLocator.role('button', { name: 'File' }))
          .resolve(HtmlCommand.Focus, { found: true })
          .click(HtmlLocator.role('menuitem', { name: 'New design' }))
          .resolve(HtmlCommand.Focus, { found: true })
          .expect(palette)
          .toHaveCount(0)
          .expect(menu)
          .toExist();
      }),
  );

  it.effect(
    'opens the theme from the top row of the start screen, a menu of no other item than the theme, a component of its own that a scene draws not, and the sheet of the keys from its question mark',
    () =>
      Effect.gen(function* () {
        const scene = yield* HtmlScene.make(Editor, {});
        scene
          .expect(HtmlLocator.role('button', { name: 'Theme' }))
          .toHaveAttribute('title', 'Theme: System, Light or Dark')
          .click(HtmlLocator.role('button', { name: 'Theme' }))
          .resolve(HtmlCommand.Focus, { found: true })
          .expect(HtmlLocator.role('menu', { name: 'Theme' }))
          .toExist()
          .expect(
            Locator.inside(
              HtmlLocator.role('menu', { name: 'Theme' }),
              HtmlLocator.role('menuitem'),
            ),
          )
          .toHaveCount(0)
          .click(HtmlLocator.role('button', { name: 'Keyboard shortcuts' }))
          .expect(HtmlLocator.role('dialog', { name: 'Keyboard shortcuts' }))
          .toExist();
      }),
  );

  it.effect.each([
    { key: 'b', meta: true },
    { key: 'B', meta: true, shift: true },
    { key: '/' },
    { key: 'k', meta: true },
    { key: 'z', meta: true },
    { key: 'z', meta: true, shift: true },
    { key: '=', meta: true },
    { key: '-' },
    { key: 'Enter', meta: true },
    { key: 'Enter', meta: true, shift: true },
    { key: 's', meta: true },
  ])('hears nothing of $key on the start screen, as what it acts on is not there', (pressed) =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
      scene.fireDocument('keydown', pressed).expectIgnored();
    }),
  );

  it.effect(
    'answers the question by Left and Right on the start screen where nothing has focus, stopping at either end, and leaves them to a card that has it',
    () =>
      Effect.gen(function* () {
        const scene = yield* HtmlScene.make(Editor, {});
        const checked = (title: string) =>
          Locator.inside(
            Locator.attr('data-start-screen'),
            HtmlLocator.role('radio', { name: title }),
          );

        scene
          .fireDocument('keydown', { key: 'ArrowRight' })
          .expect(checked('Circuits'))
          .toHaveAttribute('aria-checked', 'true')
          .fireDocument('keydown', { key: 'ArrowRight' })
          .expect(checked('Circuits'))
          .toHaveAttribute('aria-checked', 'true')
          .fireDocument('keydown', { key: 'ArrowLeft' })
          .expect(checked('Signals'))
          .toHaveAttribute('aria-checked', 'true')
          .keydown(blank('Signals'), 'ArrowRight')
          .expect(checked('Signals'))
          .toHaveAttribute('aria-checked', 'true');
      }),
  );

  it.effect('opens the sheet of the keys by ? on the start screen', () =>
    Effect.gen(function* () {
      const scene = yield* HtmlScene.make(Editor, {});
      scene
        .fireDocument('keydown', { key: '?' })
        .expect(HtmlLocator.role('dialog', { name: 'Keyboard shortcuts' }))
        .toExist();
    }),
  );

  it.effect.each([
    { stored: 'light', scheme: 'light' },
    { stored: 'dark', scheme: 'dark' },
  ])(
    'draws the start screen in the $scheme scheme, its stops of the order of focus the mode, Blank, the examples of the mode and the sources',
    ({ stored, scheme }) =>
      Effect.gen(function* () {
        globalThis.localStorage.setItem(schemeKey, stored);

        const rendered = yield* ssr(Editor, {}, { static: true });
        yield* TestHost.settle;

        expect(rendered.document.documentElement.getAttribute('data-scheme')).toBe(scheme);
        // The stops of the order of focus within the column of the start screen, in the order of the document: the one radio of the mode that takes focus, Blank, every example, and the sources.
        const column =
          rendered.container.querySelector('[data-start-screen] h2')?.parentElement?.parentElement;
        expect(
          [...(column?.querySelectorAll<HTMLElement>('button') ?? [])]
            .filter((element) => element.getAttribute('tabindex') !== '-1')
            .map((element) => element.getAttribute('aria-label') ?? element.textContent),
        ).toStrictEqual([
          'Signals',
          'Blank: An empty canvas in Signals',
          ...Examples.ofMode('signals').map(Examples.labelOf),
          'Open file',
          'Connect GitHub',
          'Connect GitLab',
        ]);
        // The palette, the inspector, the canvas and the clusters wait under the start screen, inert, and the panels hidden from assistive technology; its top row names the editor and has the button of its menu.
        for (const label of ['Palette', 'Inspector', 'Canvas', 'Navigation'])
          expect(
            rendered.container.querySelector(`[aria-label="${label}"]`)?.closest('[inert]'),
          ).not.toBe(null);
        for (const label of ['Palette', 'Inspector'])
          expect(
            rendered.container
              .querySelector(`[aria-label="${label}"]`)
              ?.closest('[data-away][aria-hidden="true"]'),
          ).not.toBe(null);
        expect(rendered.container.querySelector('[data-start-screen] p > span')?.textContent).toBe(
          'Falkara Workspace',
        );
        for (const label of ['Theme', 'Keyboard shortcuts'])
          expect(
            rendered.container.querySelector(`[data-start-screen] button[aria-label="${label}"]`),
          ).not.toBe(null);
        const row = rendered.container.querySelector('[aria-label="Starting points in Signals"]');
        // The row has no label drawn over it, its name for assistive technology alone.
        expect(rendered.container.querySelector('[data-start-screen]')?.textContent).not.toContain(
          'Start in',
        );
        expect(row?.querySelector('svg')?.getAttribute('aria-hidden')).toBe('true');
        // The question as the one headline, the chosen mode checked, and the miniatures marked where they start and end.
        expect(
          [...rendered.container.querySelectorAll('[data-start-screen] h2')].map(
            (headline) => headline.textContent,
          ),
        ).toStrictEqual(['What are you building?']);
        expect(rendered.container.querySelector('[data-start-screen] h2 em')?.textContent).toBe(
          'building',
        );
        expect(
          rendered.container
            .querySelector('[data-start-screen] [role="radio"][aria-checked="true"]')
            ?.getAttribute('aria-label'),
        ).toBe('Signals');
        // No sentence lies under the slider: each segment explains itself, its name in the serif of the question over what it is, and its sentence its title and its accessible description.
        expect(rendered.container.querySelectorAll('[data-start-screen] h2 ~ div p')).toHaveLength(
          0,
        );
        expect(
          [...rendered.container.querySelectorAll('[data-start-screen] [role="radio"]')].map(
            (segment) => [segment.textContent, segment.getAttribute('title')],
          ),
        ).toStrictEqual(
          Palette.modes.map(({ title, summary, description }) => [
            `${title}${summary}`,
            description,
          ]),
        );
        expect(
          [...(row?.querySelectorAll('svg text') ?? [])].map((mark) => mark.textContent).sort(),
        ).toStrictEqual(
          Examples.ofMode('signals')
            .flatMap((example) => example.thumbnail.boxes)
            .flatMap((box) => (box.input ? ['in'] : box.output ? ['out'] : []))
            .sort(),
        );
        // The prerendered document shows the plain ground, as the living background loads only after the first paint.
        expect(rendered.container.querySelectorAll('[data-start-screen] canvas')).toHaveLength(0);
      }).pipe(Effect.provide(TestHost.layer())),
  );
});

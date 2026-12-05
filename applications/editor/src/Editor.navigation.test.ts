import { afterEach, describe, expect, it } from '@effect/vitest';
import { Effect, Option } from 'effect';
// @vitest-environment happy-dom
import { HtmlCommand } from 'effect/ui/html';
import { HtmlLocator, HtmlScene, ssr } from 'effect/ui/html/testing';
import { Locator, Story, TestHost } from 'effect/ui/testing';

import * as Design from '#src/Design';
import { Editor } from '#src/Editor';
import { EditorMessage, boundsOfBox, middleOf, roomOf } from '#src/EditorDefinition';
import * as Examples from '#src/Examples';
import * as Geometry from '#src/Geometry';
import * as Palette from '#src/Palette';
import { schemeKey } from '#src/Scheme';

/** The answer of the development server to the editor as it starts, which a Story and a Scene give in place of the Subscription that asks for it: it checks and runs a design and elaborates the texts of Lean, so that the palette offers every primitive. */
const development = EditorMessage.AnsweredCapabilities({
  offer: { check: true, run: true, expert: true, image: Palette.image },
});

/** The canvas panel as a measurement gives it, 960 by 640 CSS pixels, with its top left corner at a place in the viewport. */
const canvasAt = (x: number, y: number) => ({
  x,
  y,
  width: 960,
  height: 640,
  top: y,
  left: x,
  right: x + 960,
  bottom: y + 640,
});

describe('update', () => {
  it.effect(
    'undoes and redoes every insert as one step, and a parameter written letter by letter and taken as one',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        const key = 'parameter:box-2:structure';

        story
          .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
          .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
          .send(EditorMessage.UpdatedDraft({ key, value: 'f' }))
          .send(EditorMessage.UpdatedDraft({ key, value: 'fu' }))
          .send(EditorMessage.UpdatedDraft({ key, value: 'fun' }));
        // The draft is no change of the design until it is taken.
        expect(story.model.history.past).toHaveLength(2);
        story.send(EditorMessage.SubmittedDraft());
        expect(story.model.history.past).toHaveLength(3);

        story.send(EditorMessage.PressedUndo());
        expect(story.model.design.boxes.map((box) => box.parameters['structure'])).toStrictEqual([
          '',
          '',
        ]);
        story.send(EditorMessage.PressedUndo());
        expect(story.model.design.boxes).toHaveLength(1);
        story.send(EditorMessage.PressedRedo()).send(EditorMessage.PressedRedo());
        expect(story.model.design.boxes.at(-1)?.parameters).toStrictEqual({ structure: 'fun' });
        expect(story.model.history.future).toStrictEqual([]);
        // A redo after a new change has nothing to go forward to.
        story
          .send(EditorMessage.PressedUndo())
          .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
          .send(EditorMessage.PressedRedo());
        expect(story.model.design.boxes).toHaveLength(3);
      }),
  );

  it.effect(
    'zooms in and out by the levels about the middle of the free canvas, and back to the size of the canvas',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});

        story
          .send(EditorMessage.ClickedZoom({ direction: 'in' }))
          .expectExact(HtmlCommand.Measure)
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)));
        expect(story.model.view.zoom).toBe(1.1);
        // The middle of the free canvas, between the palette and the inspector, lies over the same point of the canvas.
        const middle = middleOf(story.model, canvasAt(300, 100));
        expect((middle.x - story.model.view.x) / story.model.view.zoom).toBeCloseTo(middle.x);
        expect((middle.y - story.model.view.y) / story.model.view.zoom).toBeCloseTo(middle.y);

        story
          .send(EditorMessage.PressedZoom({ direction: 'out' }))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)))
          .send(EditorMessage.PressedZoom({ direction: 'out' }))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)));
        expect(story.model.view.zoom).toBe(0.9);

        story
          .send(EditorMessage.ClickedZoom({ direction: 'reset' }))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)));
        expect(story.model.view.zoom).toBe(1);
        expect(story.model.view.x).toBeCloseTo(0);
        expect(story.model.view.y).toBeCloseTo(0);
      }),
  );

  it.effect('zooms no farther than the smallest and the largest level', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});

      Geometry.zoomLevels.forEach(() => {
        story
          .send(EditorMessage.ClickedZoom({ direction: 'in' }))
          .resolve(HtmlCommand.Measure, Option.none());
      });
      expect(story.model.view.zoom).toBe(Geometry.maximumZoom);

      Geometry.zoomLevels.forEach(() => {
        story
          .send(EditorMessage.ClickedZoom({ direction: 'out' }))
          .resolve(HtmlCommand.Measure, Option.none());
      });
      expect(story.model.view.zoom).toBe(Geometry.minimumZoom);
    }),
  );

  it.effect(
    'folds the inspector and then the palette where the free canvas between them would be too narrow, unfolds them as the window gives room, and keeps the person’s own unfold until the window changes',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        // A palette of 256 and an inspector of 320 leave 1000 - 280 - 344 = 376 pixels, too few, and with the inspector as its rail 632, enough.
        story.send(EditorMessage.ResizedCanvas({ x: 0, y: 0, width: 1000, height: 800 }));
        expect([story.model.inspectorFolded, story.model.rail]).toStrictEqual([true, false]);

        // Too narrow for the palette as well.
        story.send(EditorMessage.ResizedCanvas({ x: 0, y: 0, width: 700, height: 800 }));
        expect([story.model.inspectorFolded, story.model.rail]).toStrictEqual([true, true]);

        // The person unfolds the inspector, which holds while the window stays.
        story.send(EditorMessage.ToggledInspector());
        expect(story.model.inspectorFolded).toBe(false);

        // A wide window unfolds the palette the window folded; the inspector the person unfolded stays unfolded.
        story.send(EditorMessage.ResizedCanvas({ x: 0, y: 0, width: 1440, height: 900 }));
        expect([story.model.inspectorFolded, story.model.rail]).toStrictEqual([false, false]);
        expect(story.model.windowFolded).toStrictEqual({ palette: false, inspector: false });
      }),
  );

  it.effect('never folds a panel the person folded back open', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story
        .send(EditorMessage.ToggledRail())
        .send(EditorMessage.ResizedCanvas({ x: 0, y: 0, width: 1440, height: 900 }));

      expect(story.model.rail).toBe(true);
    }),
  );

  it.effect(
    'fits the view to the panel as it is measured, not as the browser last told of it, as right after a panel folds',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story
          .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
          .send(EditorMessage.ResizedCanvas({ x: 200, y: 0, width: 400, height: 640 }));

        story
          .send(EditorMessage.ChoseZoom({ choice: 'fit' }))
          .expectExact(HtmlCommand.Measure)
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(200, 0)));

        // The box placed, as the first is, at the first offset.
        const bounds = boundsOfBox({
          id: 'box-1',
          primitive: 'MealyMachine.make',
          position: { x: Geometry.firstBoxOffset, y: Geometry.firstBoxOffset },
          parameters: { structure: '' },
        });
        expect(story.model.view).toStrictEqual(
          Geometry.fit(bounds, roomOf(story.model, canvasAt(200, 0)), 1),
        );
        expect(story.model.view).not.toStrictEqual(
          Geometry.fit(bounds, roomOf(story.model, { width: 400, height: 640 }), 1),
        );
        expect(story.model.panel).toStrictEqual({ x: 200, y: 0, width: 960, height: 640 });
      }),
  );
});

describe('view', () => {
  it.effect('returns to the start screen by the wordmark at the top of the palette', () =>
    Effect.gen(function* () {
      const scene = yield* HtmlScene.make(Editor, {});

      scene
        .fireDocument('keydown', { key: 'Escape' })
        .expect(HtmlLocator.role('heading', { name: 'What are you building?' }))
        .toBeAbsent()
        .expect(HtmlLocator.role('button', { name: 'Falkara Workspace: Back to start' }))
        .toHaveText('Falkara Workspace')
        .click(HtmlLocator.role('button', { name: 'Falkara Workspace: Back to start' }))
        .resolve(HtmlCommand.Focus, { found: true })
        .expect(HtmlLocator.role('heading', { name: 'What are you building?' }))
        .toExist();
    }),
  );

  it.effect(
    'zooms by its buttons, and by keys anywhere but in a field, and hears Escape only while there is something to give up',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);

        scene
          // Escape leaves the start screen, and on the blank canvas has nothing to give up.
          .fireDocument('keydown', { key: 'Escape' })
          .expect(HtmlLocator.role('button', { name: 'Zoom in' }))
          .toExist()
          .fireDocument('keydown', { key: 'Escape' })
          .expectIgnored()
          .click(HtmlLocator.role('button', { name: 'Mealy machine' }))
          .click(HtmlLocator.role('button', { name: 'Zoom in' }))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)))
          .expect(HtmlLocator.role('button', { name: 'Zoom 110%' }))
          .toHaveText('110%')
          .fireDocument('keydown', { key: '-' })
          .expectDefaultPrevented()
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)))
          .expect(HtmlLocator.role('button', { name: 'Zoom 100%' }))
          .toExist()
          .fireDocument('keydown', { key: '=', meta: true })
          .expectDefaultPrevented()
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)))
          .expect(HtmlLocator.role('button', { name: 'Zoom 110%' }))
          .toExist()
          .fireDocument('keydown', { key: '-', editable: true })
          .expectIgnored();
      }),
  );
});

describe('clear', () => {
  // The key-value store of the browser starts empty in every test and is emptied after it, so that no test reads the choice of another.
  afterEach(() => {
    globalThis.localStorage.clear();
  });

  it.effect(
    'clears every box and wire in one step, which undo brings back exactly, the file keeping its name and the design its package',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story
          .send(EditorMessage.ChoseExample({ name: 'Accumulator.wiring.json' }))
          .send(EditorMessage.ClickedEntity({ entity: { _tag: 'Box', id: 'box-3' } }))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(0, 0)));
        expect(story.model.selected).toStrictEqual({ _tag: 'Box', id: 'box-3' });
        const design = story.model.design;

        story.send(EditorMessage.ClickedClear());

        expect(story.model.design).toStrictEqual({
          ...Design.empty,
          package: { name: 'accumulator', kind: 'library' },
        });
        expect(story.model.selected).toBeNull();
        expect(story.model.check).toBeNull();
        expect(story.model.file?.name).toBe('Accumulator.wiring.json');
        expect(story.model.history.past).toStrictEqual([Design.empty, design]);
        expect(story.model.toasts.at(-1)).toMatchObject({
          kind: 'success',
          text: 'Cleared the canvas.',
          action: 'undo',
        });
        story.send(EditorMessage.PressedUndo());
        expect(story.model.design).toStrictEqual(design);
      }),
  );

  it.effect('undoes the clear by the action of its notification, which goes', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story
        .send(EditorMessage.ChoseExample({ name: 'Threshold.wiring.json' }))
        .send(EditorMessage.ClickedClear());
      const design = story.model.history.past.at(-1);
      const toast = story.model.toasts.at(-1);

      story.send(EditorMessage.ClickedToastAction({ id: toast?.id ?? 0 }));

      expect(story.model.design).toStrictEqual(design);
      expect(story.model.toasts.map(({ text }) => text)).toStrictEqual([
        'Opened Threshold.wiring.json.',
      ]);
    }),
  );

  it.effect('does nothing while the canvas holds no box', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});

      story.send(EditorMessage.ClickedClear());

      expect(story.model.design).toStrictEqual(Design.empty);
      expect(story.model.history.past).toStrictEqual([]);
      expect(story.model.toasts).toStrictEqual([]);
    }),
  );

  it.effect(
    'is away with the clusters on the start screen, and clears from the navigation and the menu of the file to a blank canvas',
    () =>
      Effect.gen(function* () {
        const scene = yield* HtmlScene.make(Editor, {});
        const clear = HtmlLocator.role('button', { name: 'Clear canvas' });
        const examples = HtmlLocator.role('group', { name: 'Starting points in Signals' });

        scene
          .expect(clear)
          .toHaveCount(0)
          .click(
            Locator.inside(
              examples,
              HtmlLocator.role('button', {
                name: Examples.labelOf(Option.getOrThrow(Examples.named('Twice.wiring.json'))),
              }),
            ),
          )
          .expect(clear)
          .toHaveAttributes({ 'aria-disabled': false, title: 'Clear canvas' })
          .click(clear)
          // A clear leaves a blank canvas, its clusters in place, the start screen away.
          .expect(examples)
          .toHaveCount(0)
          .expect(clear)
          .toHaveAttributes({ 'aria-disabled': 'true' })
          .expect(Locator.text('to add a box'))
          .toExist()
          .expect(HtmlLocator.role('img', { name: 'Unsaved changes' }))
          .toHaveCount(1)
          .click(
            Locator.inside(
              HtmlLocator.role('region', { name: 'Notifications' }),
              HtmlLocator.role('button', { name: 'Undo' }),
            ),
          )
          .expect(Locator.text('to add a box'))
          .toHaveCount(0)
          .click(HtmlLocator.role('button', { name: 'File' }))
          .resolve(HtmlCommand.Focus, { found: true })
          .click(HtmlLocator.role('menuitem', { name: 'Clear canvas' }))
          .resolve(HtmlCommand.Focus, { found: true })
          .expect(examples)
          .toHaveCount(0)
          .expect(Locator.text('to add a box'))
          .toExist();
      }),
  );

  it.effect.each([
    { stored: 'light', scheme: 'light' },
    { stored: 'dark', scheme: 'dark' },
  ])('draws the control in the navigation in the $scheme scheme', ({ stored, scheme }) =>
    Effect.gen(function* () {
      globalThis.localStorage.setItem(schemeKey, stored);

      const rendered = yield* ssr(Editor, {}, { static: true });
      yield* TestHost.settle;

      expect(rendered.document.documentElement.getAttribute('data-scheme')).toBe(scheme);
      expect(
        rendered.container
          .querySelector('[aria-label="Navigation"] button[aria-label="Clear canvas"]')
          ?.getAttribute('aria-disabled'),
      ).toBe('true');
      // On the empty canvas the clusters are away, inert, so that neither the pointer, focus nor assistive technology finds them.
      expect(
        rendered.container.querySelector('[aria-label="Navigation"]')?.closest('[inert]'),
      ).not.toBe(null);
    }).pipe(Effect.provide(TestHost.layer())),
  );
});

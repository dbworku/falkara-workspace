import { describe, expect, it } from '@effect/vitest';
import { Effect, Option } from 'effect';
import { HtmlCommand } from 'effect/ui/html';
import { HtmlLocator, HtmlScene } from 'effect/ui/html/testing';
import { Locator, Story } from 'effect/ui/testing';

import { Editor } from '#src/Editor';
import { EditorMessage, aimedOf, pointerOf, selectedBoxesOf } from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';
import * as Palette from '#src/Palette';

/** The answer of the development server to the editor as it starts, which a Story and a Scene give in place of the Subscription that asks for it: it checks and runs a design and elaborates the texts of Lean, so that the palette offers every primitive. */
const development = EditorMessage.AnsweredCapabilities({
  offer: { check: true, run: true, expert: true, image: Palette.image },
});

/** The status of the canvas, which counts the boxes and the wires or says what wire is being drawn; the inspector has a status of its own, for the copy of the design file. */
const canvasStatus = Locator.inside(
  HtmlLocator.role('region', { name: 'Canvas' }),
  Locator.attr('role', 'status'),
);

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
    'pans the view as far as the pointer goes from where it pressed the canvas, and keeps the selection through the click that ends the pan',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story.send(
          EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }),
        );

        story
          .send(
            EditorMessage.PressedCanvas({
              pointer: 1,
              x: 100,
              y: 100,
              button: 0,
              touch: true,
              shift: false,
            }),
          )
          .send(EditorMessage.MovedCanvas({ pointer: 1, x: 160, y: 140 }))
          .send(EditorMessage.ReleasedCanvas({ pointer: 1 }));
        expect(story.model.view).toStrictEqual({ x: 60, y: 40, zoom: 1 });
        expect(story.model.panning).toBe(null);

        story.send(EditorMessage.ClickedCanvas());
        expect(story.model.selected).toStrictEqual({ _tag: 'Box', id: 'box-1' });

        story.send(EditorMessage.ClickedCanvas());
        expect(story.model.selected).toBe(null);
      }),
  );

  it.effect('ignores a pointer that moves the canvas while no press on it lasts', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});

      story
        .send(EditorMessage.MovedCanvas({ pointer: 1, x: 160, y: 140 }))
        .send(
          EditorMessage.PressedCanvas({
            pointer: 1,
            x: 100,
            y: 100,
            button: 0,
            touch: true,
            shift: false,
          }),
        )
        .send(EditorMessage.MovedCanvas({ pointer: 2, x: 160, y: 140 }));

      expect(story.model.view).toStrictEqual({ x: 0, y: 0, zoom: 1 });
    }),
  );

  it.effect('pans the view by a step for an arrow key, as a page scrolls', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});

      story
        .send(EditorMessage.PressedCanvasArrow({ key: 'ArrowRight' }))
        .send(EditorMessage.PressedCanvasArrow({ key: 'ArrowDown' }))
        .send(EditorMessage.PressedCanvasArrow({ key: 'ArrowDown' }));

      expect(story.model.view).toStrictEqual({
        x: -Geometry.panStep,
        y: -2 * Geometry.panStep,
        zoom: 1,
      });
    }),
  );

  it.effect(
    'places, drops, drags and wires boxes left of and above the origin, at the smallest and the largest zoom',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        // Zoomed out as far as the levels go, about the corner of the panel, which has the origin in it.
        Geometry.zoomLevels.forEach(() => {
          story
            .send(EditorMessage.ClickedZoom({ direction: 'out' }))
            .resolve(HtmlCommand.Measure, Option.none());
        });
        expect(story.model.view).toStrictEqual({ x: 0, y: 0, zoom: Geometry.minimumZoom });

        // Released at the corner of the panel, the first box lies left of and above the origin.
        story
          .send(EditorMessage.PressedPrimitive({ primitive: 'MealyMachine.make', x: -100, y: 0 }))
          .send(EditorMessage.MovedPrimitive({ x: 0, y: 0 }))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(0, 0)))
          .send(EditorMessage.ReleasedPrimitive({ x: 0, y: 0 }))
          .send(
            EditorMessage.PressedPrimitive({ primitive: 'MealyMachine.mapOutput', x: -100, y: 0 }),
          )
          .send(EditorMessage.MovedPrimitive({ x: 100, y: 50 }))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(0, 0)))
          .send(EditorMessage.ReleasedPrimitive({ x: 100, y: 50 }));
        expect(story.model.design.boxes.map((box) => box.position)).toStrictEqual([
          Geometry.attract({ x: -Geometry.boxWidth / 2, y: -Geometry.headerHeight / 2 }),
          Geometry.attract({
            x: 100 / Geometry.minimumZoom - Geometry.boxWidth / 2,
            y: 50 / Geometry.minimumZoom - Geometry.headerHeight / 2,
          }),
        ]);
        expect(story.model.design.boxes[0]?.position.x).toBeLessThan(0);

        // The point of the canvas at 320, 230 lies over the input port of box-2, at 80, 57.5 in a panel at 300, 100.
        story
          .send(EditorMessage.PressedOutput({ box: 'box-1', port: 'machine', x: 700, y: 400 }))
          .send(EditorMessage.MovedWire({ x: 380, y: 157.5 }))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)));
        expect(pointerOf(story.model)).toStrictEqual(Option.some({ x: 320, y: 230 }));
        expect(aimedOf(story.model)).toStrictEqual(Option.some({ box: 'box-2', port: 'machine' }));
        story.send(EditorMessage.CancelledWire());

        // Zoomed in as far as the levels go, the same point lies at 1600, 1150 in the panel.
        Geometry.zoomLevels.forEach(() => {
          story
            .send(EditorMessage.ClickedZoom({ direction: 'in' }))
            .resolve(HtmlCommand.Measure, Option.none());
        });
        expect(story.model.view).toStrictEqual({ x: 0, y: 0, zoom: Geometry.maximumZoom });
        story
          .send(EditorMessage.PressedOutput({ box: 'box-1', port: 'machine', x: 700, y: 400 }))
          .send(EditorMessage.MovedWire({ x: 1900, y: 1250 }))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)))
          .send(EditorMessage.ReleasedWire({ x: 1900, y: 1250 }));
        expect(story.model.design.wires).toStrictEqual([
          { from: { box: 'box-1', port: 'machine' }, to: { box: 'box-2', port: 'machine' } },
        ]);

        // Three steps of the grid on the canvas are fifteen on the screen; the box goes past the origin.
        const before = story.model.design.boxes[0]?.position ?? { x: 0, y: 0 };
        story
          .send(EditorMessage.PressedHeader({ id: 'box-1', x: 500, y: 300, shift: false }))
          .send(
            EditorMessage.MovedPointer({
              x: 500 - Geometry.gridStep * 3 * Geometry.maximumZoom,
              y: 300 - Geometry.gridStep * Geometry.maximumZoom,
              alt: false,
            }),
          )
          .send(EditorMessage.ReleasedPointer());
        expect(story.model.design.boxes[0]?.position).toStrictEqual({
          x: before.x - Geometry.gridStep * 3,
          y: before.y - Geometry.gridStep,
        });
      }),
  );

  it.effect(
    'zooms by two pointers about their midpoint, and pans on with the one left, deselecting nothing',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story.send(
          EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }),
        );

        story
          .send(
            EditorMessage.PressedCanvas({
              pointer: 1,
              x: 100,
              y: 100,
              button: 0,
              touch: true,
              shift: false,
            }),
          )
          .send(
            EditorMessage.PressedCanvas({
              pointer: 2,
              x: 200,
              y: 100,
              button: 0,
              touch: true,
              shift: false,
            }),
          )
          .expectExact(HtmlCommand.Measure)
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(0, 0)))
          .send(EditorMessage.MovedCanvas({ pointer: 2, x: 300, y: 100 }));
        // Twice as far apart, about the point of the canvas at 150, 100, now under their midpoint at 200, 100.
        expect(story.model.view).toStrictEqual({ x: -100, y: -100, zoom: 2 });

        story
          .send(EditorMessage.ReleasedCanvas({ pointer: 1 }))
          .send(EditorMessage.MovedCanvas({ pointer: 2, x: 310, y: 90 }))
          .send(EditorMessage.ReleasedCanvas({ pointer: 2 }))
          .send(EditorMessage.ClickedCanvas());
        expect(story.model.view).toStrictEqual({ x: -90, y: -110, zoom: 2 });
        expect(story.model.panning).toBe(null);
        expect(story.model.selected).toStrictEqual({ _tag: 'Box', id: 'box-1' });
      }),
  );

  it.effect('places, drags and wires boxes on the grid when the view is panned and zoomed', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      // The view at twice the size, with the point of the canvas at 50, 50 in the corner of the panel.
      story
        .send(
          EditorMessage.PressedCanvas({
            pointer: 1,
            x: 100,
            y: 100,
            button: 0,
            touch: true,
            shift: false,
          }),
        )
        .send(
          EditorMessage.PressedCanvas({
            pointer: 2,
            x: 200,
            y: 100,
            button: 0,
            touch: true,
            shift: false,
          }),
        )
        .resolve(HtmlCommand.Measure, Option.some(canvasAt(0, 0)))
        .send(EditorMessage.MovedCanvas({ pointer: 2, x: 300, y: 100 }))
        .send(EditorMessage.ReleasedCanvas({ pointer: 1 }))
        .send(EditorMessage.ReleasedCanvas({ pointer: 2 }));

      story
        .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
        .send(
          EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.mapOutput', pointer: false }),
        );
      expect(story.model.design.boxes.map((box) => box.position)).toStrictEqual([
        { x: 80, y: 80 },
        { x: 112, y: 112 },
      ]);

      // The pointer goes twice as far in the panel as the box on the canvas.
      story
        .send(EditorMessage.PressedHeader({ id: 'box-1', x: 500, y: 300, shift: false }))
        .send(
          EditorMessage.MovedPointer({
            x: 500 + Geometry.gridStep * 4,
            y: 300 + Geometry.gridStep * 2,
            alt: false,
          }),
        )
        .send(EditorMessage.ReleasedPointer());
      expect(story.model.design.boxes[0]?.position).toStrictEqual({
        x: 80 + Geometry.gridStep * 2,
        y: 80 + Geometry.gridStep,
      });

      // The point of the canvas at 130, 160 lies over the input port of box-2, and in the viewport at 460, 320 for a panel at 300, 100.
      story
        .send(EditorMessage.PressedOutput({ box: 'box-1', port: 'machine', x: 700, y: 400 }))
        .send(EditorMessage.MovedWire({ x: 460, y: 320 }))
        .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)));
      expect(pointerOf(story.model)).toStrictEqual(Option.some({ x: 130, y: 160 }));
      expect(aimedOf(story.model)).toStrictEqual(Option.some({ box: 'box-2', port: 'machine' }));

      story.send(EditorMessage.ReleasedWire({ x: 460, y: 320 }));
      expect(story.model.design.wires).toStrictEqual([
        { from: { box: 'box-1', port: 'machine' }, to: { box: 'box-2', port: 'machine' } },
      ]);
    }),
  );

  it.effect('deletes the selected box on Delete pressed anywhere but on it', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story.send(
        EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }),
      );

      story
        .send(EditorMessage.PressedDelete())
        .expectExact(HtmlCommand.Focus)
        .resolve(HtmlCommand.Focus, { found: true });

      expect(story.model.design.boxes).toStrictEqual([]);
      expect(story.model.selected).toBe(null);
    }),
  );

  it.effect(
    'selects a box or a wire from the inspector, and brings it into the middle of the view only when it lies outside',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        const panel = {
          x: 0,
          y: 0,
          width: 400,
          height: 300,
          top: 0,
          left: 0,
          right: 400,
          bottom: 300,
        };
        story
          .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
          .send(EditorMessage.PressedPrimitive({ primitive: 'MealyMachine.series', x: -100, y: 0 }))
          .send(EditorMessage.MovedPrimitive({ x: 2000, y: 1200 }))
          .resolve(
            HtmlCommand.Measure,
            Option.some({ ...panel, width: 4000, height: 3000, right: 4000, bottom: 3000 }),
          )
          .send(EditorMessage.ReleasedPrimitive({ x: 2000, y: 1200 }));
        const far = story.model.design.boxes[1]?.position ?? { x: 0, y: 0 };

        story
          .send(EditorMessage.ClickedEntity({ entity: { _tag: 'Box', id: 'box-1' } }))
          .expectExact(HtmlCommand.Measure)
          .resolve(HtmlCommand.Measure, Option.some(panel));
        expect(story.model.selected).toStrictEqual({ _tag: 'Box', id: 'box-1' });
        expect(story.model.view).toStrictEqual({ x: 0, y: 0, zoom: 1 });

        // The series box is a header and two rows of ports high.
        story
          .send(EditorMessage.ClickedEntity({ entity: { _tag: 'Box', id: 'box-2' } }))
          .resolve(HtmlCommand.Measure, Option.some(panel));
        expect(story.model.view).toStrictEqual({
          x: 200 - (far.x + Geometry.boxWidth / 2),
          y: 150 - (far.y + (Geometry.headerHeight + 2 * Geometry.portHeight) / 2),
          zoom: 1,
        });

        story
          .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'machine', pointer: false }))
          .send(EditorMessage.ClickedInput({ box: 'box-2', port: 'first' }))
          .send(
            EditorMessage.ClickedEntity({
              entity: { _tag: 'Wire', to: { box: 'box-2', port: 'first' } },
            }),
          )
          .resolve(HtmlCommand.Measure, Option.none());
        expect(story.model.selected).toStrictEqual({
          _tag: 'Wire',
          to: { box: 'box-2', port: 'first' },
        });
      }),
  );

  it.effect(
    'expands a derived box into the boxes of its diagram from its context menu, which undo takes back',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story
          .send(development)
          .send(EditorMessage.ClickedPrimitive({ primitive: 'Wiring.input', pointer: false }))
          .send(
            EditorMessage.ClickedPrimitive({ primitive: 'Derived.accumulator', pointer: false }),
          )
          .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'signal', pointer: false }))
          .send(EditorMessage.ClickedInput({ box: 'box-2', port: 'input' }));
        const before = story.model.design;

        story
          .send(EditorMessage.OpenedMenu({ x: 100, y: 100, target: { _tag: 'Box', id: 'box-2' } }))
          .resolve(HtmlCommand.Focus, { found: true })
          .send(EditorMessage.ChoseMenuItem({ item: 'expand' }))
          .resolve(HtmlCommand.Focus, { found: true });
        expect(story.model.design.boxes.map((box) => box.id)).toStrictEqual([
          'box-1',
          'box-2-previous',
          'box-2-sum',
        ]);
        expect(story.model.design.wires).toContainEqual({
          from: { box: 'box-1', port: 'signal' },
          to: { box: 'box-2-sum', port: 'first' },
        });

        story.send(EditorMessage.PressedUndo());
        expect(story.model.design).toStrictEqual(before);
      }),
  );
});

describe('view', () => {
  it.effect(
    'pans by a touch or the middle button on the canvas, not by a press on a box, and by the arrow keys on the canvas',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {}))
          .fireDocument('keydown', { key: 'Escape' })
          .subscription('capabilities', development);
        scene.click(HtmlLocator.role('button', { name: 'Mealy machine' }));
        const region = HtmlLocator.role('region', { name: 'Canvas' });
        const box = HtmlLocator.role('group', { name: 'Mealy machine 1' });

        scene
          .fire(box, 'pointerdown', { button: 0, pointerId: 1, x: 100, y: 100 })
          .expectIgnored()
          .fire(region, 'pointerdown', {
            button: 0,
            pointerId: 1,
            pointerType: 'touch',
            x: 100,
            y: 100,
          })
          .fire(region, 'pointermove', { pointerId: 1, x: 140, y: 100 })
          .fire(region, 'pointerup', { pointerId: 1 })
          .fire(region, 'click', { pointerType: 'touch' })
          .expect(box)
          .toHaveAttribute('aria-current', 'true')
          // The middle button pans over a box too.
          .fire(box, 'pointerdown', { button: 1, pointerId: 2, x: 100, y: 100 })
          .fire(region, 'pointermove', { pointerId: 2, x: 100, y: 140 })
          .fire(region, 'pointerup', { pointerId: 2 })
          .expect(region)
          .toHaveAttribute('style', /--x-backgroundPosition:32px 32px/)
          .keydown(region, 'ArrowLeft')
          .expectDefaultPrevented();
      }),
  );

  it.effect(
    'selects every box a marquee touches, with those selected before where Shift is held',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story
          .send(EditorMessage.ResizedCanvas({ x: 0, y: 0, width: 960, height: 640 }))
          .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
          .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
          .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }));
        const [first, second, third] = story.model.design.boxes;
        // A press of the main button of a mouse that goes nowhere is a click, which deselects.
        const press = (shift: boolean) =>
          EditorMessage.PressedCanvas({ pointer: 1, x: 0, y: 0, button: 0, touch: false, shift });

        story.send(press(false)).send(
          EditorMessage.MovedCanvas({
            pointer: 1,
            x: (second?.position.x ?? 0) + 1,
            y: (second?.position.y ?? 0) + 1,
          }),
        );
        expect(story.model.selected).toStrictEqual({ _tag: 'Box', id: 'box-3' });
        story.send(EditorMessage.ReleasedCanvas({ pointer: 1 }));
        expect(selectedBoxesOf(story.model)).toStrictEqual(['box-1', 'box-2']);

        story
          .send(EditorMessage.ClickedCanvas())
          .send(EditorMessage.ClickedBox({ id: third?.id ?? '', shift: false }))
          .send(press(true))
          .send(
            EditorMessage.MovedCanvas({
              pointer: 1,
              x: (first?.position.x ?? 0) + 1,
              y: (first?.position.y ?? 0) + 1,
            }),
          )
          .send(EditorMessage.ReleasedCanvas({ pointer: 1 }));
        expect(selectedBoxesOf(story.model)).toStrictEqual(['box-1', 'box-3']);
      }),
  );

  it.effect(
    'selects every box of the design by the key that selects all, and nothing where none',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});

        story.send(EditorMessage.PressedSelectAll());
        expect(story.model.selected).toBeNull();
        story
          .send(EditorMessage.ClickedPrimitive({ primitive: 'Wiring.input', pointer: false }))
          .send(EditorMessage.ClickedPrimitive({ primitive: 'Operation.add', pointer: false }))
          .send(EditorMessage.ClickedPrimitive({ primitive: 'Wiring.output', pointer: false }))
          .send(EditorMessage.ClickedCanvas())
          .send(EditorMessage.PressedSelectAll());
        expect(selectedBoxesOf(story.model)).toStrictEqual(['box-1', 'box-2', 'box-3']);
      }),
  );

  it.effect(
    'draws the grid as the background of the whole panel, from the origin of the view, its dots no closer than the closest spacing',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {}))
          .fireDocument('keydown', { key: 'Escape' })
          .subscription('capabilities', development);
        const region = HtmlLocator.role('region', { name: 'Canvas' });

        scene
          .expect(region)
          .toHaveAttribute('style', /--x-backgroundSize:16px 16px/)
          .expect(region)
          .toHaveAttribute('style', /--x-backgroundPosition:-8px -8px/)
          .fire(region, 'pointerdown', {
            button: 0,
            pointerId: 1,
            pointerType: 'touch',
            x: 100,
            y: 100,
          })
          .fire(region, 'pointermove', { pointerId: 1, x: -2900, y: 3100 })
          .fire(region, 'pointerup', { pointerId: 1 })
          .expect(region)
          .toHaveAttribute('style', /--x-backgroundPosition:-3008px 2992px/)
          // The clusters come in with the first box.
          .click(HtmlLocator.role('button', { name: 'Mealy machine' }));
        // Seven levels lie below the size of the canvas itself.
        Array.from({ length: 7 }).forEach(() => {
          scene
            .click(HtmlLocator.role('button', { name: 'Zoom out' }))
            .resolve(HtmlCommand.Measure, Option.none());
        });
        // At a quarter, a step of the grid is 4 pixels on the screen, so the dot of every second line is drawn, 8 pixels apart.
        scene.expect(region).toHaveAttribute('style', /--x-backgroundSize:8px 8px/);
      }),
  );

  it.effect('deletes the selected wire by Delete anywhere but in a field', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {}))
        .fireDocument('keydown', { key: 'Escape' })
        .subscription('capabilities', development);
      scene
        .click(HtmlLocator.role('button', { name: 'Mealy machine' }))
        .click(HtmlLocator.role('button', { name: 'Map output' }))
        .click(HtmlLocator.role('button', { name: 'Output machine of Mealy machine 1' }))
        .click(HtmlLocator.role('button', { name: 'Input machine of Map output 2' }));

      scene
        .fireDocument('keydown', { key: 'Delete', editable: true })
        .expectIgnored()
        .fireDocument('keydown', { key: 'Delete' })
        .expectDefaultPrevented()
        .resolve(HtmlCommand.Focus, { found: true })
        .expect(canvasStatus)
        .toHaveText('');
    }),
  );
});

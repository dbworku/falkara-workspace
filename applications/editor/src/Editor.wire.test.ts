import { describe, expect, it } from '@effect/vitest';
import { Effect, Option } from 'effect';
import { HtmlCommand } from 'effect/ui/html';
import { HtmlLocator, HtmlScene } from 'effect/ui/html/testing';
import { Locator, Story } from 'effect/ui/testing';

import { Editor } from '#src/Editor';
import { EditorMessage, aimedOf, pointerOf, sourceOf } from '#src/EditorDefinition';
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

/** The inspector, the panel on the right. */
const inspector = HtmlLocator.role('complementary', { name: 'Inspector' });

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
  it.effect('draws a wire from an output port to an input port of another box', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story
        .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
        .send(
          EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.mapOutput', pointer: false }),
        );

      story.send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'machine', pointer: false }));
      expect(story.model.connecting).toStrictEqual({ box: 'box-1', port: 'machine' });

      story.send(EditorMessage.ClickedInput({ box: 'box-2', port: 'machine' }));
      expect(story.model.design.wires).toStrictEqual([
        { from: { box: 'box-1', port: 'machine' }, to: { box: 'box-2', port: 'machine' } },
      ]);
      expect(story.model.connecting).toBe(null);
    }),
  );

  it.effect('draws no wire into the box it leaves, nor without an output port chosen', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story.send(
        EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.mapOutput', pointer: false }),
      );

      story.send(EditorMessage.ClickedInput({ box: 'box-1', port: 'machine' }));
      expect(story.model.design.wires).toStrictEqual([]);

      story
        .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'machine', pointer: false }))
        .send(EditorMessage.ClickedInput({ box: 'box-1', port: 'machine' }));
      expect(story.model.design.wires).toStrictEqual([]);
      expect(story.model.connecting).toStrictEqual({ box: 'box-1', port: 'machine' });
    }),
  );

  it.effect(
    'refuses a wire whose types do not unify, by a click or a drag, and keeps the refusal until a wire is started anew',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story
          .send(
            EditorMessage.PressedPrimitive({ primitive: 'MealyMachine.behavior', x: -100, y: 0 }),
          )
          .send(EditorMessage.MovedPrimitive({ x: 0, y: 0 }))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(0, 0)))
          .send(EditorMessage.ReleasedPrimitive({ x: 0, y: 0 }))
          .send(
            EditorMessage.PressedPrimitive({ primitive: 'MealyMachine.mapOutput', x: -100, y: 0 }),
          )
          .send(EditorMessage.MovedPrimitive({ x: 100, y: 50 }))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(0, 0)))
          .send(EditorMessage.ReleasedPrimitive({ x: 100, y: 50 }));
        // Where a pointer over the input port of the second box lies in the viewport, the canvas panel lying at the corner of the viewport.
        const input = Geometry.inputAnchor(
          story.model.design.boxes[1]?.position ?? { x: 0, y: 0 },
          0,
        );

        story
          .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'behavior', pointer: false }))
          .send(EditorMessage.ClickedInput({ box: 'box-2', port: 'machine' }));
        expect(story.model.design.wires).toStrictEqual([]);
        expect(story.model.connecting).toBe(null);
        expect(story.model.selected).toStrictEqual({ _tag: 'Box', id: 'box-1' });
        expect(story.model.refused?.wire).toStrictEqual({
          from: { box: 'box-1', port: 'behavior' },
          to: { box: 'box-2', port: 'machine' },
        });

        story.send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'behavior', pointer: false }));
        expect(story.model.refused).toBe(null);

        story
          .send(EditorMessage.PressedEscape())
          .send(EditorMessage.PressedOutput({ box: 'box-1', port: 'behavior', x: 200, y: 100 }))
          .send(EditorMessage.MovedWire({ x: input.x + 10, y: input.y }))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(0, 0)))
          .send(EditorMessage.ReleasedWire({ x: input.x, y: input.y }))
          .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'behavior', pointer: true }));
        expect(story.model.design.wires).toStrictEqual([]);
        expect(story.model.drawing).toBe(null);
        expect(story.model.refused?.wire.to).toStrictEqual({ box: 'box-2', port: 'machine' });
      }),
  );

  it.effect('gives up the wire being drawn when its output port is clicked again', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story.send(
        EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }),
      );

      story
        .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'machine', pointer: false }))
        .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'machine', pointer: false }));

      expect(story.model.connecting).toBe(null);
    }),
  );

  it.effect('gives up the wire being drawn on Escape first, and deselects on the next', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story
        .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
        .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'machine', pointer: false }));

      story.send(EditorMessage.PressedEscape());
      expect(story.model.connecting).toBe(null);
      expect(story.model.selected).toStrictEqual({ _tag: 'Box', id: 'box-1' });

      story.send(EditorMessage.PressedEscape());
      expect(story.model.selected).toBe(null);
    }),
  );

  it.effect(
    'selects the wire it draws and a wire that is clicked, and deletes the selected wire on Delete',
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
        expect(story.model.selected).toStrictEqual({
          _tag: 'Wire',
          to: { box: 'box-2', port: 'machine' },
        });

        story
          .send(EditorMessage.ClickedCanvas())
          .send(EditorMessage.ClickedWire({ to: { box: 'box-2', port: 'machine' } }));
        expect(story.model.selected).toStrictEqual({
          _tag: 'Wire',
          to: { box: 'box-2', port: 'machine' },
        });

        story
          .send(EditorMessage.PressedDelete())
          .expectExact(HtmlCommand.Focus)
          .resolve(HtmlCommand.Focus, { found: true });
        expect(story.model.design.wires).toStrictEqual([]);
        expect(story.model.design.boxes).toHaveLength(2);
        expect(story.model.selected).toBe(null);

        story.send(EditorMessage.PressedDelete()).expectNone();
      }),
  );

  it.effect('draws a wire by a drag from an output port released over an input port', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story
        .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
        .send(
          EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.mapOutput', pointer: false }),
        );

      story
        .send(EditorMessage.PressedOutput({ box: 'box-1', port: 'machine', x: 530, y: 188 }))
        .send(EditorMessage.MovedWire({ x: 360, y: 210 }))
        .expectExact(HtmlCommand.Measure)
        .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)));
      expect(sourceOf(story.model)).toStrictEqual({ box: 'box-1', port: 'machine' });
      expect(pointerOf(story.model)).toStrictEqual(Option.some({ x: 60, y: 110 }));
      expect(aimedOf(story.model)).toStrictEqual(Option.some({ box: 'box-2', port: 'machine' }));

      story.send(EditorMessage.ReleasedWire({ x: 360, y: 210 }));
      expect(story.model.design.wires).toStrictEqual([
        { from: { box: 'box-1', port: 'machine' }, to: { box: 'box-2', port: 'machine' } },
      ]);
      expect(story.model.drawing).toBe(null);
    }),
  );

  it.effect('starts no wire by the click the pointer sends as its drag ends', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story.send(
        EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }),
      );

      story
        .send(EditorMessage.PressedOutput({ box: 'box-1', port: 'machine', x: 530, y: 188 }))
        .send(EditorMessage.MovedWire({ x: 700, y: 400 }))
        .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)))
        .send(EditorMessage.ReleasedWire({ x: 700, y: 400 }))
        // Released where no box lies, the wire opens the quick search there.
        .resolve(HtmlCommand.Focus, { found: true })
        .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'machine', pointer: true }));

      expect(story.model.quickAdd?.from).toStrictEqual({ box: 'box-1', port: 'machine' });
      expect(story.model.design.wires).toStrictEqual([]);
      expect(story.model.connecting).toBe(null);
      expect(story.model.dragged).toBe(false);
    }),
  );

  it.effect('takes a press on an output port that goes nowhere for the click it is', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story.send(
        EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }),
      );

      story
        .send(EditorMessage.PressedOutput({ box: 'box-1', port: 'machine', x: 530, y: 188 }))
        .send(EditorMessage.MovedWire({ x: 531, y: 189 }))
        .expectNone()
        .send(EditorMessage.ReleasedWire({ x: 531, y: 189 }));
      expect(sourceOf(story.model)).toBe(null);

      story.send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'machine', pointer: true }));
      expect(story.model.connecting).toStrictEqual({ box: 'box-1', port: 'machine' });
    }),
  );

  it.effect(
    'draws no wire by a drag into the box it leaves, nor onto a box without the canvas measured',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story
          .send(
            EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.mapOutput', pointer: false }),
          )
          .send(
            EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.mapOutput', pointer: false }),
          );

        story
          .send(EditorMessage.PressedOutput({ box: 'box-1', port: 'machine', x: 530, y: 188 }))
          .send(EditorMessage.MovedWire({ x: 340, y: 190 }))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)))
          .send(EditorMessage.ReleasedWire({ x: 340, y: 190 }));
        expect(story.model.design.wires).toStrictEqual([]);

        story
          .send(EditorMessage.PressedOutput({ box: 'box-1', port: 'machine', x: 530, y: 188 }))
          .send(EditorMessage.MovedWire({ x: 360, y: 210 }))
          .resolve(HtmlCommand.Measure, Option.none())
          .send(EditorMessage.ReleasedWire({ x: 360, y: 210 }));
        expect(story.model.design.wires).toStrictEqual([]);
      }),
  );

  it.effect('gives up a dragged wire on Escape and when the browser takes the press over', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story.send(
        EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }),
      );

      story
        .send(EditorMessage.PressedOutput({ box: 'box-1', port: 'machine', x: 530, y: 188 }))
        .send(EditorMessage.MovedWire({ x: 700, y: 400 }))
        .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)))
        .send(EditorMessage.PressedEscape());
      expect(story.model.drawing).toBe(null);
      expect(story.model.selected).toStrictEqual({ _tag: 'Box', id: 'box-1' });

      story
        .send(EditorMessage.PressedOutput({ box: 'box-1', port: 'machine', x: 530, y: 188 }))
        .send(EditorMessage.CancelledWire());
      expect(story.model.drawing).toBe(null);
    }),
  );
});

describe('signals', () => {
  it.effect('takes a loop of signals through a delay, and refuses one through no delay', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});

      story
        .send(EditorMessage.ClickedPrimitive({ primitive: 'Operation.add', pointer: false }))
        .send(EditorMessage.ClickedPrimitive({ primitive: 'Wiring.delay', pointer: false }))
        .send(EditorMessage.ClickedPrimitive({ primitive: 'Operation.add', pointer: false }))
        .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'output', pointer: false }))
        .send(EditorMessage.ClickedInput({ box: 'box-2', port: 'input' }))
        .send(EditorMessage.ClickedOutput({ box: 'box-2', port: 'output', pointer: false }))
        .send(EditorMessage.ClickedInput({ box: 'box-1', port: 'first' }));

      expect(story.model.design.wires).toHaveLength(2);
      expect(story.model.refused).toBeNull();

      story
        .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'output', pointer: false }))
        .send(EditorMessage.ClickedInput({ box: 'box-3', port: 'first' }));

      expect(story.model.refused).toBeNull();

      story
        .send(EditorMessage.ClickedOutput({ box: 'box-3', port: 'output', pointer: false }))
        .send(EditorMessage.ClickedInput({ box: 'box-1', port: 'second' }));

      expect(story.model.refused?._tag).toBe('Loop');
      expect(story.model.design.wires).toHaveLength(3);
    }),
  );
});

describe('view', () => {
  it.effect(
    'draws a wire that follows the pointer dragged from an output port, and ends it on an input port',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {}))
          .fireDocument('keydown', { key: 'Escape' })
          .subscription('capabilities', development);
        scene
          .click(HtmlLocator.role('button', { name: 'Mealy machine' }))
          .click(HtmlLocator.role('button', { name: 'Map output' }));
        const output = HtmlLocator.role('button', { name: 'Output machine of Mealy machine 1' });

        scene
          .fire(output, 'pointerdown', { button: 0, x: 530, y: 188 })
          .fire(output, 'pointermove', { x: 600, y: 300 })
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)))
          .expect(Locator.inside(Locator.attr('width', '1'), Locator.tag('path')))
          .toHaveAttribute('d', /240 80 .* 300 200$/)
          .expect(canvasStatus)
          .toHaveText(/^Drawing a wire from machine of Mealy machine 1\./)
          .expect(HtmlLocator.role('button', { name: 'Input machine of Map output 2' }))
          .toHaveAttribute('aria-disabled', false)
          .fire(output, 'pointermove', { x: 360, y: 210 })
          .expect(Locator.inside(Locator.attr('width', '1'), Locator.tag('path')))
          .toHaveAttribute('d', /240 80 .* 64 112$/)
          .fire(output, 'pointerup', { x: 360, y: 210 })
          // The click the browser sends to the port that held the pointer as the press ends.
          .fire(output, 'click', { pointerType: 'mouse' })
          .expect(
            HtmlLocator.role('button', {
              name: 'Input machine of Map output 2, wired from machine of Mealy machine 1',
            }),
          )
          .toExist()
          .expect(canvasStatus)
          .toHaveText('');
      }),
  );

  it.effect('draws a wire between two boxes by their ports, and names it on the input port', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {}))
        .fireDocument('keydown', { key: 'Escape' })
        .subscription('capabilities', development);
      scene
        .click(HtmlLocator.role('button', { name: 'Mealy machine' }))
        .click(HtmlLocator.role('button', { name: 'Map output' }));

      scene
        .click(HtmlLocator.role('button', { name: 'Output machine of Mealy machine 1' }))
        .expect(HtmlLocator.role('button', { name: 'Output machine of Mealy machine 1' }))
        .toHaveAttribute('aria-pressed', 'true')
        .expect(canvasStatus)
        .toHaveText(/^Drawing a wire from machine of Mealy machine 1\./)
        .click(HtmlLocator.role('button', { name: 'Input machine of Map output 2' }))
        .expect(
          HtmlLocator.role('button', {
            name: 'Input machine of Map output 2, wired from machine of Mealy machine 1',
          }),
        )
        .toExist()
        // The band that parts the wire where it crosses another, the wire as it is seen, and the wider path under the pointer that selects it.
        .expect(Locator.inside(Locator.attr('width', '1'), Locator.tag('path')))
        .toHaveCount(3)
        .expect(canvasStatus)
        .toHaveText('');
    }),
  );

  it.effect('selects a wire by a click on it, and removes it from the inspector', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {}))
        .fireDocument('keydown', { key: 'Escape' })
        .subscription('capabilities', development);
      scene
        .click(HtmlLocator.role('button', { name: 'Mealy machine' }))
        .click(HtmlLocator.role('button', { name: 'Map output' }))
        .click(HtmlLocator.role('button', { name: 'Output machine of Mealy machine 1' }))
        .click(HtmlLocator.role('button', { name: 'Input machine of Map output 2' }))
        .click(canvasStatus);
      const target = Locator.attr('pointer-events', 'stroke');

      scene
        .fire(target, 'pointerdown', { button: 0, pointerId: 1, x: 100, y: 100 })
        .expectIgnored()
        .click(target)
        .expect(HtmlLocator.role('heading', { name: 'Wire' }))
        .toExist()
        .expect(Locator.inside(inspector, Locator.text('Mealy machine 1 → Map output 2: machine')))
        .toExist()
        .click(
          HtmlLocator.role('button', {
            name: 'Delete the wire Mealy machine 1 → Map output 2: machine',
          }),
        )
        .expectExact(HtmlCommand.Focus)
        .resolve(HtmlCommand.Focus, { found: true })
        .expect(Locator.inside(Locator.attr('width', '1'), Locator.tag('path')))
        .toHaveCount(0)
        .expect(Locator.text('2 boxes, 0 wires'))
        .toExist();
    }),
  );

  it.effect('draws no wire whose types do not unify, and announces and shows why', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {}))
        .fireDocument('keydown', { key: 'Escape' })
        .subscription('capabilities', development);
      const refusal =
        'Refused the wire from behavior of Behavior 2 into machine of Map output 3: the output gives Stream ?box-1.Output, and the input takes MealyMachine ?box-3.Input ?box-3.Output ?box-3.State.';
      scene
        .click(HtmlLocator.role('button', { name: 'Mealy machine' }))
        .click(HtmlLocator.role('button', { name: 'Behavior' }))
        .click(HtmlLocator.role('button', { name: 'Map output' }))
        .click(HtmlLocator.role('button', { name: 'Output machine of Mealy machine 1' }))
        .click(HtmlLocator.role('button', { name: 'Input machine of Behavior 2' }));

      scene
        .expect(HtmlLocator.role('button', { name: 'Output behavior of Behavior 2' }))
        .toHaveAttribute('title', 'Stream ?box-1.Output')
        .click(HtmlLocator.role('button', { name: 'Output behavior of Behavior 2' }))
        .click(HtmlLocator.role('button', { name: 'Input machine of Map output 3' }))
        .expect(canvasStatus)
        .toHaveText(refusal)
        .expect(HtmlLocator.role('button', { name: 'Input machine of Map output 3' }))
        .toHaveAttribute('title', 'MealyMachine ?box-3.Input ?box-3.Output ?box-3.State')
        // The one wire drawn, its band, as it is seen and as the pointer selects it.
        .expect(Locator.inside(Locator.attr('width', '1'), Locator.tag('path')))
        .toHaveCount(3)
        .expect(
          Locator.inside(
            HtmlLocator.role('region', { name: 'Notifications' }),
            Locator.text(refusal),
          ),
        )
        .toExist()
        .click(HtmlLocator.role('button', { name: 'Output behavior of Behavior 2' }))
        .fireDocument('keydown', { key: 'Escape' })
        .expect(canvasStatus)
        .toHaveText('');
    }),
  );

  it.effect('keeps an input port focusable and inert while no wire is drawn', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {}))
        .fireDocument('keydown', { key: 'Escape' })
        .subscription('capabilities', development);
      scene.click(HtmlLocator.role('button', { name: 'Map output' }));

      scene
        .expect(HtmlLocator.role('button', { name: 'Input machine of Map output 1' }))
        .toHaveAttributes({ 'aria-disabled': 'true', disabled: false });
    }),
  );

  it.effect(
    'offers the input ports of the other boxes while a wire is drawn, not those of its own',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {}))
          .fireDocument('keydown', { key: 'Escape' })
          .subscription('capabilities', development);
        scene
          .click(HtmlLocator.role('button', { name: 'Map output' }))
          .click(HtmlLocator.role('button', { name: 'Map input' }));

        scene
          .click(HtmlLocator.role('button', { name: 'Output machine of Map output 1' }))
          .expect(HtmlLocator.role('button', { name: 'Input machine of Map input 2' }))
          .toHaveAttribute('aria-disabled', false)
          .expect(HtmlLocator.role('button', { name: 'Input machine of Map output 1' }))
          .toHaveAttribute('aria-disabled', 'true');
      }),
  );

  it.effect('gives up the wire being drawn on Escape, wherever focus is', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {}))
        .fireDocument('keydown', { key: 'Escape' })
        .subscription('capabilities', development);
      scene
        .click(HtmlLocator.role('button', { name: 'Mealy machine' }))
        .click(HtmlLocator.role('button', { name: 'Output machine of Mealy machine 1' }));

      scene.fireDocument('keydown', { key: 'Escape' }).expect(canvasStatus).toHaveText('');
    }),
  );
});

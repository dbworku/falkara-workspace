import { describe, expect, it } from '@effect/vitest';
import { Effect } from 'effect';
import { HtmlCommand } from 'effect/ui/html';
import { HtmlLocator, HtmlScene } from 'effect/ui/html/testing';
import { Locator, Story } from 'effect/ui/testing';

import { Editor } from '#src/Editor';
import { EditorMessage } from '#src/EditorDefinition';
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

describe('update', () => {
  it('draws a dragged box to the grid, clinging near a line and reaching halfway between two', () => {
    expect(
      Geometry.attract({ x: Geometry.gridStep * 3 + 2, y: -Geometry.gridStep - 3 }),
    ).toStrictEqual({ x: Geometry.gridStep * 3, y: -Geometry.gridStep });
    expect(Geometry.attractCoordinate(Geometry.gridStep * 2.5)).toBe(Geometry.gridStep * 2.5);
    expect(Geometry.attractCoordinate(-0.4)).toBe(0);
  });

  it.effect(
    'selects a box by a click and by focus, and deselects it by a click on the canvas',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story
          .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
          .send(
            EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.series', pointer: false }),
          );

        story.send(EditorMessage.ClickedBox({ id: 'box-1', shift: false }));
        expect(story.model.selected).toStrictEqual({ _tag: 'Box', id: 'box-1' });

        story.send(EditorMessage.FocusedBox({ id: 'box-2' }));
        expect(story.model.selected).toStrictEqual({ _tag: 'Box', id: 'box-2' });

        story.send(EditorMessage.ClickedCanvas());
        expect(story.model.selected).toBe(null);
      }),
  );

  it.effect(
    'moves a box by a step of the grid for an arrow key, past the origin too, as the canvas has no edge',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story.send(
          EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }),
        );

        story
          .send(EditorMessage.PressedBoxArrow({ id: 'box-1', key: 'ArrowRight', shift: false }))
          .send(EditorMessage.PressedBoxArrow({ id: 'box-1', key: 'ArrowDown', shift: false }));
        expect(story.model.design.boxes[0]?.position).toStrictEqual({
          x: Geometry.firstBoxOffset + Geometry.gridStep,
          y: Geometry.firstBoxOffset + Geometry.gridStep,
        });

        Array.from({ length: 8 }).forEach(() => {
          story
            .send(EditorMessage.PressedBoxArrow({ id: 'box-1', key: 'ArrowLeft', shift: false }))
            .send(EditorMessage.PressedBoxArrow({ id: 'box-1', key: 'ArrowUp', shift: false }));
        });
        expect(story.model.design.boxes[0]?.position).toStrictEqual({
          x: Geometry.firstBoxOffset - 7 * Geometry.gridStep,
          y: Geometry.firstBoxOffset - 7 * Geometry.gridStep,
        });
      }),
  );

  it.effect(
    'drags a box as far as the pointer goes from where it pressed the header, drawn to the grid',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story.send(
          EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }),
        );

        story
          .send(EditorMessage.PressedHeader({ id: 'box-1', x: 500, y: 300, shift: false }))
          .send(
            EditorMessage.MovedPointer({
              x: 500 + Geometry.gridStep * 2.4,
              y: 300 - Geometry.gridStep * 0.6,
              alt: false,
            }),
          )
          .send(EditorMessage.ReleasedPointer());

        expect(story.model.design.boxes[0]?.position).toStrictEqual(
          Geometry.attract({
            x: Geometry.firstBoxOffset + Geometry.gridStep * 2.4,
            y: Geometry.firstBoxOffset - Geometry.gridStep * 0.6,
          }),
        );
        expect(story.model.dragging).toBe(null);
      }),
  );

  it.effect('puts a box back where it lay when the browser takes the drag over', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story.send(
        EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }),
      );

      story
        .send(EditorMessage.PressedHeader({ id: 'box-1', x: 500, y: 300, shift: false }))
        .send(EditorMessage.MovedPointer({ x: 540, y: 290, alt: false }))
        .send(EditorMessage.CancelledPointer());

      expect(story.model.design.boxes[0]?.position).toStrictEqual({
        x: Geometry.firstBoxOffset,
        y: Geometry.firstBoxOffset,
      });
    }),
  );

  it.effect('ignores a pointer that moves while no box is dragged', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story.send(
        EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }),
      );

      story.send(EditorMessage.MovedPointer({ x: 540, y: 290, alt: false }));

      expect(story.model.design.boxes[0]?.position).toStrictEqual({
        x: Geometry.firstBoxOffset,
        y: Geometry.firstBoxOffset,
      });
    }),
  );

  it.effect('deletes a box with its wires on Delete, and moves focus to the canvas', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story
        .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
        .send(
          EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.mapOutput', pointer: false }),
        )
        .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'machine', pointer: false }))
        .send(EditorMessage.ClickedInput({ box: 'box-2', port: 'machine' }));

      story
        .send(EditorMessage.PressedBoxDelete({ id: 'box-2' }))
        .expectExact(HtmlCommand.Focus)
        .resolve(HtmlCommand.Focus, { found: true });

      expect(story.model.design.boxes.map((box) => box.id)).toStrictEqual(['box-1']);
      expect(story.model.design.wires).toStrictEqual([]);
      expect(story.model.selected).toBe(null);
    }),
  );

  it.effect('drops the selection of a wire whose box is deleted, at either end', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story
        .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
        .send(
          EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.mapOutput', pointer: false }),
        )
        .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'machine', pointer: false }))
        .send(EditorMessage.ClickedInput({ box: 'box-2', port: 'machine' }));

      story
        .send(EditorMessage.PressedBoxDelete({ id: 'box-1' }))
        .resolve(HtmlCommand.Focus, { found: true });

      expect(story.model.selected).toBe(null);
    }),
  );
});

describe('view', () => {
  it.effect('drags a box by its header, which hears the pointer move only from the press on', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {}))
        .fireDocument('keydown', { key: 'Escape' })
        .subscription('capabilities', development);
      scene.click(HtmlLocator.role('button', { name: 'Mealy machine' }));
      const header = Locator.inside(
        HtmlLocator.role('group', { name: 'Mealy machine 1' }),
        Locator.text('Mealy machine'),
      );

      // Before the press the move goes on to the canvas, which follows the pointer for a paste and moves no box.
      scene.fire(header, 'pointermove', { x: 1, y: 1 });

      scene
        .fire(header, 'pointerdown', { button: 0, x: 100, y: 100 })
        .fire(header, 'pointermove', { x: 148, y: 116 })
        .fire(header, 'pointerup')
        .expect(HtmlLocator.role('textbox', { name: 'X' }))
        .toHaveValue('80')
        .expect(HtmlLocator.role('textbox', { name: 'Y' }))
        .toHaveValue('48');
    }),
  );

  it.effect(
    'keeps a box selected on a click within it, and deselects it on a click on the canvas',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {}))
          .fireDocument('keydown', { key: 'Escape' })
          .subscription('capabilities', development);
        scene.click(HtmlLocator.role('button', { name: 'Mealy machine' }));

        scene
          .click(HtmlLocator.role('group', { name: 'Mealy machine 1' }))
          .expect(HtmlLocator.role('group', { name: 'Mealy machine 1' }))
          .toHaveAttribute('aria-current', 'true')
          .click(canvasStatus)
          .expect(HtmlLocator.role('group', { name: 'Mealy machine 1' }))
          .toHaveAttribute('aria-current', false);
      }),
  );

  it.effect('moves a box by the arrow keys without scrolling the page', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {}))
        .fireDocument('keydown', { key: 'Escape' })
        .subscription('capabilities', development);
      scene.click(HtmlLocator.role('button', { name: 'Mealy machine' }));

      scene
        .keydown(HtmlLocator.role('group', { name: 'Mealy machine 1' }), 'ArrowRight')
        .expectDefaultPrevented()
        .expect(HtmlLocator.role('textbox', { name: 'X' }))
        .toHaveValue('48');
    }),
  );

  it.effect('leaves a key that does nothing to a box to the browser', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {}))
        .fireDocument('keydown', { key: 'Escape' })
        .subscription('capabilities', development);
      scene.click(HtmlLocator.role('button', { name: 'Mealy machine' }));

      scene
        .keydown(HtmlLocator.role('group', { name: 'Mealy machine 1' }), 'a')
        .expectIgnored()
        .expectDefaultPrevented(false);
    }),
  );

  it.effect('shows every port by a handle beside its name, and names it by its label alone', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {}))
        .fireDocument('keydown', { key: 'Escape' })
        .subscription('capabilities', development);
      scene.click(HtmlLocator.role('button', { name: 'Series' }));

      scene
        .expect(
          Locator.inside(HtmlLocator.role('group', { name: 'Series 1' }), Locator.tag('span')),
        )
        // The title, and of every port its handle, the dot of the handle and its name.
        .toHaveCount(10)
        .expect(HtmlLocator.role('button', { name: 'Input first of Series 1' }))
        .toHaveText('first')
        .expect(HtmlLocator.role('button', { name: 'Output machine of Series 1' }))
        .toHaveText('machine');
    }),
  );
});

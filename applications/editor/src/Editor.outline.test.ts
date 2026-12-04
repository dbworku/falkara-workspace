import { describe, expect, it } from '@effect/vitest';
import { Effect, Option } from 'effect';
import { HtmlCommand } from 'effect/ui/html';
import { HtmlLocator, HtmlScene } from 'effect/ui/html/testing';
import { Locator, Story } from 'effect/ui/testing';

import { Editor } from '#src/Editor';
import { EditorMessage, outlineActiveOf } from '#src/EditorDefinition';
import * as Palette from '#src/Palette';

/** The answer of the development server to the editor as it starts, which a Story and a Scene give in place of the Subscription that asks for it: it checks and runs a design and elaborates the texts of Lean, so that the palette offers every primitive. */
const development = EditorMessage.AnsweredCapabilities({
  offer: { check: true, run: true, expert: true, image: Palette.image },
});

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

describe('view', () => {
  it.effect(
    'outlines the design while nothing is selected, unfolds the wires of a box, and selects what a row shows',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {}))
          .fireDocument('keydown', { key: 'Escape' })
          .subscription('capabilities', development);
        const row = (name: string | RegExp) =>
          Locator.inside(inspector, HtmlLocator.role('treeitem', { name }));
        scene
          .expect(Locator.inside(inspector, Locator.text('Nothing placed yet')))
          .toExist()
          .click(HtmlLocator.role('button', { name: 'Series' }))
          .click(HtmlLocator.role('button', { name: 'Map input' }))
          .click(HtmlLocator.role('button', { name: 'Output machine of Series 1' }))
          .click(HtmlLocator.role('button', { name: 'Input machine of Map input 2' }))
          .fireDocument('keydown', { key: 'Escape' });

        scene
          .expect(Locator.inside(inspector, Locator.text('2 boxes, 1 wire')))
          .toExist()
          .expect(row(/^Series 1/))
          .toHaveAttribute('aria-expanded', 'false')
          .click(Locator.inside(row(/^Series 1/), Locator.attr('title', 'Unfold its wires')))
          .expect(row(/^machine → Map input 2/))
          .toExist()
          .click(row(/^Series 1/))
          .expectExact(HtmlCommand.Measure)
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)))
          .expect(HtmlLocator.role('group', { name: 'Series 1' }))
          .toHaveAttribute('aria-current', 'true')
          .expect(HtmlLocator.role('textbox', { name: 'Name' }))
          .toHaveValue('Series 1')
          // The back control goes back to the outline, which kept its place.
          .click(HtmlLocator.role('button', { name: 'Outline' }))
          .expect(row(/^machine → Map input 2/))
          .toExist();
      }),
  );

  it.effect('moves within the outline by its keys, one stop of the order of focus', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story
        .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
        .send(
          EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.mapOutput', pointer: false }),
        )
        .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'machine', pointer: false }))
        .send(EditorMessage.ClickedInput({ box: 'box-2', port: 'machine' }))
        .send(EditorMessage.PressedEscape());
      // Sends a key to the outline, and resolves the focus it moves.
      const press = (key: string) => {
        story.send(EditorMessage.PressedOutlineKey({ key }));
        if (story.current.pending.length > 0) story.resolve(HtmlCommand.Focus, { found: true });
      };

      expect(outlineActiveOf(story.model)).toBe('box:box-1');
      press('ArrowRight');
      expect(story.model.expanded).toStrictEqual(['box-1']);
      press('ArrowRight');
      expect(story.model.outlineActive).toBe('wire:box-1:box-2:machine');
      press('ArrowLeft');
      expect(story.model.outlineActive).toBe('box:box-1');
      press('End');
      expect(story.model.outlineActive).toBe('box:box-2');
      press('F2');
      expect(story.model.draft).toStrictEqual({ key: 'outline:box-2', value: 'Map output 2' });
      story
        .send(EditorMessage.UpdatedDraft({ key: 'outline:box-2', value: 'Doubled' }))
        .send(EditorMessage.SubmittedDraft());
      expect(story.model.design.boxes[1]?.name).toBe('Doubled');
      story
        .send(EditorMessage.PressedOutlineKey({ key: 'Enter' }))
        .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)));
      expect(story.model.selected).toStrictEqual({ _tag: 'Box', id: 'box-2' });
    }),
  );
});

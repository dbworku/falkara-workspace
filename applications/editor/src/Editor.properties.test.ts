import { describe, expect, it } from '@effect/vitest';
import { Effect, Option, Rational } from 'effect';
import { HtmlCommand } from 'effect/ui/html';
import { HtmlLocator, HtmlScene } from 'effect/ui/html/testing';
import { Checkbox, CheckboxEvents } from 'effect/ui/kit';
import { Locator, Story } from 'effect/ui/testing';

import { Editor } from '#src/Editor';
import { EditorMessage } from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';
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

describe('update', () => {
  it.effect(
    'writes a parameter of a box as it is taken, gives a draft up on Escape, and keeps a coordinate until it is a number',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story.send(
          EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }),
        );

        story
          .send(EditorMessage.UpdatedDraft({ key: 'parameter:box-1:structure', value: 'counter' }))
          .send(EditorMessage.SubmittedDraft())
          .send(EditorMessage.UpdatedDraft({ key: 'parameter:box-1:structure', value: 'gone' }))
          .send(EditorMessage.RevertedDraft());
        expect(story.model.design.boxes[0]?.parameters).toStrictEqual({ structure: 'counter' });

        story
          .send(EditorMessage.UpdatedDraft({ key: 'x:box-1', value: 'far' }))
          .send(EditorMessage.SubmittedDraft());
        expect(story.model.draft).toStrictEqual({ key: 'x:box-1', value: 'far' });
        expect(story.model.design.boxes[0]?.position.x).toBe(Geometry.firstBoxOffset);
        story
          .send(EditorMessage.UpdatedDraft({ key: 'x:box-1', value: '96' }))
          .send(EditorMessage.SubmittedDraft())
          .send(EditorMessage.SteppedDraft({ key: 'y:box-1', delta: Geometry.largeStep }));
        expect(story.model.design.boxes[0]?.position).toStrictEqual({
          x: 96,
          y: Geometry.firstBoxOffset + Geometry.largeStep,
        });
      }),
  );

  it.effect('removes the wire named by the input port it enters', () =>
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
        .send(EditorMessage.ClickedRemoveWire({ box: 'box-2', port: 'machine' }))
        .expectExact(HtmlCommand.Focus)
        .resolve(HtmlCommand.Focus, { found: true });

      expect(story.model.design.wires).toStrictEqual([]);
      expect(story.model.selected).toBe(null);
    }),
  );
});

describe('signals', () => {
  it.effect(
    'gives a stream of inputs its values one by one, of the type its wire gives, and takes one away',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});

        story
          .send(EditorMessage.ClickedPrimitive({ primitive: 'Wiring.input', pointer: false }))
          .send(EditorMessage.ClickedPrimitive({ primitive: 'Operation.add', pointer: false }))
          .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'signal', pointer: false }))
          .send(EditorMessage.ClickedInput({ box: 'box-2', port: 'first' }))
          .send(EditorMessage.ClickedAddValue({ box: 'box-1', parameter: 'inputs' }))
          .send(EditorMessage.ClickedAddValue({ box: 'box-1', parameter: 'inputs' }))
          .send(
            EditorMessage.UpdatedDraft({
              key: 'value:box-1:inputs:opening.1.numerator',
              value: '-5',
            }),
          )
          .send(EditorMessage.SubmittedDraft())
          .send(
            EditorMessage.UpdatedDraft({ key: 'value:box-1:inputs:rest.denominator', value: '3' }),
          )
          .send(EditorMessage.SubmittedDraft());

        expect(story.model.design.boxes[0]?.values).toStrictEqual({
          inputs: {
            opening: [Rational.fromBigInt(0n), Rational.fromBigInt(-5n)],
            rest: Rational.fromBigInt(0n),
          },
        });

        story.send(
          EditorMessage.ClickedRemoveValue({ box: 'box-1', parameter: 'inputs', index: 0 }),
        );

        expect(story.model.design.boxes[0]?.values).toStrictEqual({
          inputs: { opening: [Rational.fromBigInt(-5n)], rest: Rational.fromBigInt(0n) },
        });
      }),
  );

  it.effect(
    'writes a boolean of a stream of inputs at its path, each tick one step of the history',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});

        story
          .send(EditorMessage.ClickedPrimitive({ primitive: 'Wiring.input', pointer: false }))
          .send(EditorMessage.ClickedPrimitive({ primitive: 'Operation.not', pointer: false }))
          .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'signal', pointer: false }))
          .send(EditorMessage.ClickedInput({ box: 'box-2', port: 'value' }))
          .send(EditorMessage.ClickedAddValue({ box: 'box-1', parameter: 'inputs' }))
          .send(
            EditorMessage.ToggledValue({
              box: 'box-1',
              parameter: 'inputs',
              path: ['opening', '0'],
              checked: true,
            }),
          );
        const steps = story.model.history.past.length;
        story.send(
          EditorMessage.ToggledValue({
            box: 'box-1',
            parameter: 'inputs',
            path: ['rest'],
            checked: true,
          }),
        );

        expect(story.model.design.boxes[0]?.values).toStrictEqual({
          inputs: { opening: [true], rest: true },
        });
        expect(story.model.history.past.length).toBe(steps + 1);
      }),
  );
});

describe('view', () => {
  it.effect('shows the type of every port of the selected box as the wires solve it', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {}))
        .fireDocument('keydown', { key: 'Escape' })
        .subscription('capabilities', development);
      scene
        .click(HtmlLocator.role('button', { name: 'Mealy machine' }))
        .click(HtmlLocator.role('button', { name: 'Series' }))
        .click(HtmlLocator.role('button', { name: 'Output machine of Mealy machine 1' }))
        .click(HtmlLocator.role('button', { name: 'Input second of Series 2' }))
        .fireDocument('keydown', { key: 'Escape' })
        .click(Locator.inside(inspector, HtmlLocator.role('treeitem', { name: /^Series 2/ })))
        .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)));

      scene
        .expect(
          Locator.inside(
            inspector,
            Locator.text('Input second: MealyMachine ?box-1.Input ?box-1.Output ?box-1.State'),
          ),
        )
        .toExist()
        .expect(
          Locator.inside(
            inspector,
            Locator.text(
              'Output machine: MealyMachine ?box-2.Input ?box-1.Output (?box-2.FirstState × ?box-1.State)',
            ),
          ),
        )
        .toExist();
    }),
  );

  it.effect(
    'writes a parameter of the selected box from its field as Enter takes it, and shows it in the text of the design file',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {}))
          .fireDocument('keydown', { key: 'Escape' })
          .subscription('capabilities', development);
        scene.click(HtmlLocator.role('button', { name: 'Mealy machine' }));

        scene
          .type(HtmlLocator.role('textbox', { name: 'structure' }), 'counter')
          .keydown(HtmlLocator.role('textbox', { name: 'structure' }), 'Enter')
          .expect(HtmlLocator.role('textbox', { name: 'structure' }))
          .toHaveValue('counter')
          .click(HtmlLocator.role('button', { name: 'File' }))
          .resolve(HtmlCommand.Focus, { found: true })
          .click(HtmlLocator.role('menuitem', { name: 'View JSON' }))
          .expect(HtmlLocator.role('group', { name: 'Design file' }))
          .toHaveText(/"structure": "counter"/);
      }),
  );

  it.effect(
    'writes the value of a parameter in the fields of its type, with no text of Lean beside the checker of production, and marks a field that holds no part of a value',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {}))
          .fireDocument('keydown', { key: 'Escape' })
          .subscription(
            'capabilities',
            EditorMessage.AnsweredCapabilities({
              offer: { check: true, run: true, expert: false, image: Palette.image },
            }),
          );
        const numerator = HtmlLocator.role('textbox', { name: 'Numerator' });
        const denominator = HtmlLocator.role('textbox', { name: 'Denominator' });

        scene
          .click(HtmlLocator.role('button', { name: 'Delay' }))
          .click(HtmlLocator.role('button', { name: 'Add' }))
          .click(HtmlLocator.role('button', { name: 'Output output of Delay 1' }))
          .click(HtmlLocator.role('button', { name: 'Input first of Add 2' }))
          .fireDocument('keydown', { key: 'Escape' })
          .click(Locator.inside(inspector, HtmlLocator.role('treeitem', { name: /^Delay 1/ })))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)))
          .expect(HtmlLocator.role('textbox', { name: 'initial in Lean' }))
          .toHaveCount(0)
          .expect(numerator)
          .toHaveValue('')
          .type(numerator, '6')
          .keydown(numerator, 'Enter')
          .expect(numerator)
          .toHaveValue('6')
          .expect(denominator)
          .toHaveValue('1')
          // A rational number is kept in lowest terms.
          .type(denominator, '4')
          .keydown(denominator, 'Enter')
          .expect(numerator)
          .toHaveValue('3')
          .expect(denominator)
          .toHaveValue('2')
          .type(denominator, '0')
          .keydown(denominator, 'Enter')
          .expect(denominator)
          .toHaveAttribute('aria-invalid', 'true')
          .expect(Locator.inside(inspector, Locator.text('Write a positive integer, such as 2.')))
          .toExist()
          .keydown(denominator, 'Escape')
          .click(HtmlLocator.role('button', { name: 'File' }))
          .resolve(HtmlCommand.Focus, { found: true })
          .click(HtmlLocator.role('menuitem', { name: 'View JSON' }))
          .expect(HtmlLocator.role('group', { name: 'Design file' }))
          .toHaveText(/"numerator": "3",\d+ "denominator": "2"/);
      }),
  );

  it.effect(
    'writes a boolean of a parameter with a checkbox, ticked or unticked at once, and shows it in the text of the design file',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {}))
          .fireDocument('keydown', { key: 'Escape' })
          .subscription(
            'capabilities',
            EditorMessage.AnsweredCapabilities({
              offer: { check: true, run: true, expert: false, image: Palette.image },
            }),
          );
        const initial = HtmlLocator.role('checkbox', { name: 'Initial' });

        scene
          .click(HtmlLocator.role('button', { name: 'Delay' }))
          .click(HtmlLocator.role('button', { name: 'Not' }))
          .click(HtmlLocator.role('button', { name: 'Output output of Delay 1' }))
          .click(HtmlLocator.role('button', { name: 'Input value of Not 2' }))
          .fireDocument('keydown', { key: 'Escape' })
          .click(Locator.inside(inspector, HtmlLocator.role('treeitem', { name: /^Delay 1/ })))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)))
          .expect(initial)
          .toHaveAttribute('aria-checked', 'false')
          .childEmit(Checkbox, CheckboxEvents.Toggled({ checked: true }))
          .expect(initial)
          .toHaveAttribute('aria-checked', 'true')
          .childEmit(Checkbox, CheckboxEvents.Toggled({ checked: false }))
          .expect(initial)
          .toHaveAttribute('aria-checked', 'false')
          .click(HtmlLocator.role('button', { name: 'File' }))
          .resolve(HtmlCommand.Focus, { found: true })
          .click(HtmlLocator.role('menuitem', { name: 'View JSON' }))
          .expect(HtmlLocator.role('group', { name: 'Design file' }))
          .toHaveText(/"initial": false/);
      }),
  );

  it.effect('says that a value waits for a wire to give its type', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {}))
        .fireDocument('keydown', { key: 'Escape' })
        .subscription(
          'capabilities',
          EditorMessage.AnsweredCapabilities({
            offer: { check: true, run: true, expert: false, image: Palette.image },
          }),
        );

      scene
        .click(HtmlLocator.role('button', { name: 'Delay' }))
        .expect(
          Locator.inside(inspector, Locator.text('Takes a value once a wire gives its type.')),
        )
        .toExist()
        .expect(HtmlLocator.role('textbox', { name: 'initial' }))
        .toHaveCount(0);
    }),
  );

  it.effect('deletes the selected box from the inspector and moves focus to the canvas', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {}))
        .fireDocument('keydown', { key: 'Escape' })
        .subscription('capabilities', development);
      scene.click(HtmlLocator.role('button', { name: 'Mealy machine' }));

      scene
        .click(Locator.inside(inspector, HtmlLocator.role('button', { name: 'Delete' })))
        .expectExact(HtmlCommand.Focus)
        .resolve(HtmlCommand.Focus, { found: true })
        .expect(HtmlLocator.role('group', { name: 'Mealy machine 1' }))
        .toBeAbsent();
    }),
  );
});

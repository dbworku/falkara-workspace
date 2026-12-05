import { describe, expect, it } from '@effect/vitest';
import { Effect, Option } from 'effect';
import { HtmlCommand } from 'effect/ui/html';
import { HtmlLocator, HtmlScene } from 'effect/ui/html/testing';
import { Locator, Story } from 'effect/ui/testing';

import { Editor } from '#src/Editor';
import { EditorMessage, activeOf, groupsOf, middleOf } from '#src/EditorDefinition';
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
  it.effect(
    'places a box of the chosen primitive, numbered, set off from the last, and selected',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});

        story
          .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
          .send(
            EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.series', pointer: false }),
          );

        expect(story.model.design.boxes).toStrictEqual([
          {
            id: 'box-1',
            primitive: 'MealyMachine.make',
            position: { x: Geometry.firstBoxOffset, y: Geometry.firstBoxOffset },
            parameters: { structure: '' },
          },
          {
            id: 'box-2',
            primitive: 'MealyMachine.series',
            position: {
              x: Geometry.firstBoxOffset + Geometry.nextBoxOffset,
              y: Geometry.firstBoxOffset + Geometry.nextBoxOffset,
            },
            parameters: {},
          },
        ]);
        expect(story.model.selected).toStrictEqual({ _tag: 'Box', id: 'box-2' });
      }),
  );

  it.effect('places nothing for a primitive the palette does not offer', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});

      story
        .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.unknown', pointer: false }))
        .send(EditorMessage.PressedPrimitive({ primitive: 'MealyMachine.unknown', x: 0, y: 0 }))
        .send(EditorMessage.MovedPrimitive({ x: 300, y: 200 }))
        .resolve(HtmlCommand.Measure, Option.some(canvasAt(0, 0)))
        .send(EditorMessage.ReleasedPrimitive({ x: 300, y: 200 }));

      expect(story.model.design.boxes).toStrictEqual([]);
    }),
  );

  it.effect(
    'places a primitive dragged from the palette with the middle of its header under the pointer, drawn to the grid, at every zoom',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});

        // The canvas panel lies 200 CSS pixels right of the left of the viewport, past the palette.
        story
          .send(EditorMessage.PressedPrimitive({ primitive: 'MealyMachine.series', x: 20, y: 40 }))
          .send(EditorMessage.MovedPrimitive({ x: 500, y: 196 }))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(200, 0)));
        expect(story.model.design.boxes).toStrictEqual([]);
        story
          .send(EditorMessage.ReleasedPrimitive({ x: 500, y: 196 }))
          .send(
            EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.series', pointer: true }),
          );
        expect(story.model.design.boxes).toStrictEqual([
          {
            id: 'box-1',
            primitive: 'MealyMachine.series',
            position: Geometry.attract({
              x: 300 - Geometry.boxWidth / 2,
              y: 196 - Geometry.headerHeight / 2,
            }),
            parameters: {},
          },
        ]);
        expect(story.model.selected).toStrictEqual({ _tag: 'Box', id: 'box-1' });
        expect(story.model.placing).toBeNull();

        // At twice the size, with the point of the canvas at 50, 50 in the corner of the panel.
        story
          .send(
            EditorMessage.PressedCanvas({
              pointer: 1,
              x: 300,
              y: 100,
              button: 0,
              touch: true,
              shift: false,
            }),
          )
          .send(
            EditorMessage.PressedCanvas({
              pointer: 2,
              x: 400,
              y: 100,
              button: 0,
              touch: true,
              shift: false,
            }),
          )
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(200, 0)))
          .send(EditorMessage.MovedCanvas({ pointer: 2, x: 500, y: 100 }))
          .send(EditorMessage.ReleasedCanvas({ pointer: 1 }))
          .send(EditorMessage.ReleasedCanvas({ pointer: 2 }))
          .send(EditorMessage.PressedPrimitive({ primitive: 'MealyMachine.make', x: 20, y: 40 }))
          .send(EditorMessage.MovedPrimitive({ x: 800, y: 400 }))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(200, 0)))
          .send(EditorMessage.ReleasedPrimitive({ x: 800, y: 400 }));
        expect(story.model.design.boxes[1]?.position).toStrictEqual(
          Geometry.attract({
            x: 50 + 600 / 2 - Geometry.boxWidth / 2,
            y: 50 + 400 / 2 - Geometry.headerHeight / 2,
          }),
        );
      }),
  );

  it.effect(
    'places nothing where a drag from the palette is released off the canvas, or taken over by the browser',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});

        story
          .send(EditorMessage.PressedPrimitive({ primitive: 'MealyMachine.make', x: 20, y: 40 }))
          .send(EditorMessage.MovedPrimitive({ x: 120, y: 40 }))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(200, 0)))
          .send(EditorMessage.ReleasedPrimitive({ x: 120, y: 40 }))
          .send(EditorMessage.PressedPrimitive({ primitive: 'MealyMachine.make', x: 20, y: 40 }))
          .send(EditorMessage.MovedPrimitive({ x: 500, y: 200 }))
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(200, 0)))
          .send(EditorMessage.CancelledPrimitive());

        expect(story.model.design.boxes).toStrictEqual([]);
        expect(story.model.placing).toBeNull();
      }),
  );

  it.effect(
    'places the first primitive the search shows on Enter, a pinned one before the others, and goes to the search by its key',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});

        story
          .send(development)
          .send(EditorMessage.UpdatedSearch({ search: ' MAP ' }))
          .send(EditorMessage.SubmittedSearch())
          .send(EditorMessage.ClickedPin({ primitive: 'MealyMachine.mapInput' }))
          .send(EditorMessage.SubmittedSearch())
          .send(EditorMessage.UpdatedSearch({ search: 'nothing like a box' }))
          .send(EditorMessage.SubmittedSearch());
        expect(story.model.design.boxes.map((box) => box.primitive)).toStrictEqual([
          'MealyMachine.mapOutput',
          'MealyMachine.mapInput',
        ]);

        story
          .send(EditorMessage.PressedSearchKey())
          .expectExact(HtmlCommand.Focus)
          .resolve(HtmlCommand.Focus, { found: true });
      }),
  );

  it.effect(
    'places a chosen primitive in the middle of the free canvas, never exactly on a box, and highlights it',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        const window = { x: 0, y: 0, width: 1440, height: 900 };
        story.send(EditorMessage.ResizedCanvas(window));
        // The middle of the free canvas between the panels of a window 1440 by 900, less half a Mealy machine, a header and a row of ports.
        const free = middleOf(story.model, window);
        const middle = Geometry.snap({
          x: free.x - Geometry.boxWidth / 2,
          y: free.y - (Geometry.headerHeight + Geometry.portHeight) / 2,
        });

        story
          .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
          .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }));

        expect(story.model.design.boxes.map((box) => box.position)).toStrictEqual([
          middle,
          { x: middle.x + Geometry.nextBoxOffset, y: middle.y + Geometry.nextBoxOffset },
        ]);
        expect(story.model.selected).toStrictEqual({ _tag: 'Box', id: 'box-2' });
        expect(story.model.inserted).toBe('box-2');
      }),
  );

  it.effect('cancels a drag from the palette on Escape, placing nothing', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});

      story
        .send(EditorMessage.PressedPrimitive({ primitive: 'MealyMachine.make', x: 20, y: 40 }))
        .send(EditorMessage.MovedPrimitive({ x: 500, y: 200 }))
        .resolve(HtmlCommand.Measure, Option.some(canvasAt(200, 0)))
        .send(EditorMessage.PressedEscape())
        .send(EditorMessage.ReleasedPrimitive({ x: 500, y: 200 }));

      expect(story.model.design.boxes).toStrictEqual([]);
      expect(story.model.history.past).toStrictEqual([]);
    }),
  );

  it.effect(
    'widens and narrows the palette by its edge, within its widths, and folds it to its rail',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});

        story
          .send(EditorMessage.PressedPaletteEdge({ x: 256 }))
          .send(EditorMessage.MovedPaletteEdge({ x: 300 }));
        expect(story.model.paletteWidth).toBe(Geometry.paletteWidths.initial + 44);
        story
          .send(EditorMessage.MovedPaletteEdge({ x: 2000 }))
          .send(EditorMessage.ReleasedPaletteEdge())
          .send(EditorMessage.MovedPaletteEdge({ x: 0 }));
        expect(story.model.paletteWidth).toBe(Geometry.paletteWidths.maximum);
        story.send(EditorMessage.PressedPaletteEdgeArrow({ key: 'ArrowLeft' }));
        expect(story.model.paletteWidth).toBe(Geometry.paletteWidths.maximum - Geometry.gridStep);
        story.send(EditorMessage.ToggledRail());
        expect(story.model.rail).toBe(true);
      }),
  );

  it.effect('goes from the search into the list, and clears the search on Escape', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});

      story
        .send(development)
        .send(EditorMessage.UpdatedSearch({ search: 'map' }))
        .send(EditorMessage.PressedSearchDown())
        .expectExact(HtmlCommand.Focus)
        .resolve(HtmlCommand.Focus, { found: true });
      expect(story.model.active).toBe('row:transformations:MealyMachine.mapOutput');
      story
        .send(EditorMessage.PressedSearchEscape())
        .expectExact(HtmlCommand.Focus)
        .resolve(HtmlCommand.Focus, { found: true });
      expect(story.model.search).toBe('');
    }),
  );

  it.effect('never gives the id of a deleted box to a new one', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});

      story
        .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }))
        .send(EditorMessage.ClickedDelete())
        .resolve(HtmlCommand.Focus, { found: true })
        .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }));

      expect(story.model.design.boxes.map((box) => box.id)).toStrictEqual(['box-2']);
    }),
  );

  it.effect('places a box near the top left corner of the view, wherever it is panned', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});

      story
        .send(
          EditorMessage.PressedCanvas({
            pointer: 1,
            x: 500,
            y: 500,
            button: 0,
            touch: true,
            shift: false,
          }),
        )
        .send(
          EditorMessage.MovedCanvas({
            pointer: 1,
            x: 500 - Geometry.gridStep * 20,
            y: 500 - Geometry.gridStep * 10.5,
          }),
        )
        .send(EditorMessage.ReleasedCanvas({ pointer: 1 }))
        .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }));

      expect(story.model.design.boxes[0]?.position).toStrictEqual(
        Geometry.snap({
          x: Geometry.gridStep * 20 + Geometry.firstBoxOffset,
          y: Geometry.gridStep * 10.5 + Geometry.firstBoxOffset,
        }),
      );
    }),
  );

  it.effect('offers the boxes of the mode chosen alone, and keeps every box the design holds', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story
        .send(development)
        .send(EditorMessage.ClickedPrimitive({ primitive: 'Operation.add', pointer: false }));
      expect(groupsOf(story.model).map(({ group }) => group)).toContain('field');

      story.send(EditorMessage.ChoseMode({ mode: 'circuits' }));
      expect(story.model.mode).toBe('circuits');
      expect(groupsOf(story.model).map(({ group }) => group)).toStrictEqual([
        'booleanAlgebra',
        'derived',
        'product',
        'signals',
      ]);
      expect(story.model.design.boxes.map((box) => box.primitive)).toStrictEqual(['Operation.add']);
    }),
  );
});

describe('view', () => {
  it.effect(
    'places a primitive dragged from the palette where it is released on the canvas, its box following the pointer',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {}))
          .fireDocument('keydown', { key: 'Escape' })
          .subscription('capabilities', development);
        const tile = HtmlLocator.role('button', { name: 'Series' });
        const position = Geometry.attract({
          x: 300 - Geometry.boxWidth / 2,
          y: 196 - Geometry.headerHeight / 2,
        });

        scene
          .fire(tile, 'pointerdown', { button: 0, x: 20, y: 40 })
          .fire(tile, 'pointermove', { x: 300, y: 196 })
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(0, 0)))
          .expect(HtmlLocator.role('group', { name: 'Series 1' }))
          .toHaveCount(0)
          .expect(canvasStatus)
          .toHaveText('')
          .fire(tile, 'pointerup', { x: 300, y: 196 })
          .fire(tile, 'click', { pointerType: 'mouse' })
          .expect(HtmlLocator.role('group', { name: 'Series 1' }))
          .toHaveAttribute('aria-current', 'true')
          .expect(HtmlLocator.role('textbox', { name: 'X' }))
          .toHaveValue(String(position.x))
          .expect(HtmlLocator.role('textbox', { name: 'Y' }))
          .toHaveValue(String(position.y))
          .expect(canvasStatus)
          .toHaveText('');
      }),
  );

  it.effect(
    'groups the palette by category, pins a primitive to a first group shown only while it holds one, and searches by title and category',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {}))
          .fireDocument('keydown', { key: 'Escape' })
          .subscription('capabilities', development);
        const palette = HtmlLocator.role('complementary', { name: 'Palette' });
        const search = HtmlLocator.role('searchbox', { name: 'Search' });

        scene
          .expect(Locator.inside(palette, Locator.text('Pinned')))
          .toHaveCount(0)
          .expect(search)
          .toHaveAttribute('placeholder', 'Search primitives')
          .expect(Locator.inside(palette, HtmlLocator.role('button', { name: 'Series' })))
          .toHaveCount(1)
          .click(HtmlLocator.role('button', { name: 'Pin Series' }))
          .expect(Locator.inside(palette, Locator.text('Pinned')))
          .toExist()
          .expect(Locator.inside(palette, HtmlLocator.role('button', { name: 'Series' })))
          .toHaveCount(2)
          .expect(Locator.inside(palette, HtmlLocator.role('button', { name: 'Pin Series' })))
          .toHaveCount(2)
          .expect(HtmlLocator.role('button', { name: 'Pin Parallel' }))
          .toHaveAttribute('title', 'Pin')
          // A search matches the title of a category, and the title of a primitive, whose matched part it marks.
          .type(search, 'runs')
          .expect(Locator.inside(palette, HtmlLocator.role('button', { name: 'Series' })))
          .toHaveCount(0)
          .expect(Locator.inside(palette, HtmlLocator.role('button', { name: 'Behavior' })))
          .toHaveCount(1)
          .type(search, 'map')
          .expect(Locator.inside(palette, Locator.tag('mark')))
          .toHaveCount(2)
          .type(search, 'nothing like a box')
          .expect(
            Locator.inside(palette, Locator.text('No primitive matches “nothing like a box”.')),
          )
          .toExist()
          .click(HtmlLocator.role('button', { name: 'Clear the search' }))
          .expectExact(HtmlCommand.Focus)
          .resolve(HtmlCommand.Focus, { found: true })
          .expect(Locator.inside(palette, HtmlLocator.role('button', { name: 'Series' })))
          .toHaveCount(2);
      }),
  );

  it.effect(
    'moves within the list of the palette by its keys, one stop of the order of focus',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        // Sends a key to the list, and resolves the focus it moves.
        const press = (key: string) => {
          story.send(EditorMessage.PressedPaletteKey({ key }));
          if (story.current.pending.length > 0) story.resolve(HtmlCommand.Focus, { found: true });
        };
        story.send(development);

        expect(activeOf(story.model)).toBe('group:field');
        press('ArrowDown');
        expect(story.model.active).toBe('row:field:Operation.add');
        press('ArrowLeft');
        expect(story.model.active).toBe('group:field');
        press('ArrowLeft');
        expect(story.model.collapsed).toStrictEqual(['field']);
        press('ArrowDown');
        expect(story.model.active).toBe('group:order');
        press('ArrowUp');
        press('ArrowRight');
        expect(story.model.collapsed).toStrictEqual([]);
        press('End');
        expect(story.model.active).toBe('row:signals:Wiring.delay');
        press('Home');
        expect(story.model.active).toBe('group:field');
        press('s');
        expect(story.model.active).toBe('row:field:Operation.subtract');
        press('s');
        expect(story.model.active).toBe('row:compositions:MealyMachine.series');
        press('s');
        expect(story.model.active).toBe('row:runs:MealyMachine.steps');
        press('p');
        expect(story.model.pinned).toStrictEqual(['MealyMachine.steps']);
        // The pinned group comes first now, and the row keeps its place in its category.
        expect(story.model.active).toBe('row:runs:MealyMachine.steps');
        press('Home');
        expect(story.model.active).toBe('group:pinned');
      }),
  );

  it.effect('places a box from the palette and shows it in the inspector', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {}))
        .fireDocument('keydown', { key: 'Escape' })
        .subscription('capabilities', development);

      scene
        .click(HtmlLocator.role('button', { name: 'Mealy machine' }))
        .expect(HtmlLocator.role('group', { name: 'Mealy machine 1' }))
        .toHaveAttribute('aria-current', 'true')
        .expect(canvasStatus)
        .toHaveText('')
        .expect(HtmlLocator.role('textbox', { name: 'Name' }))
        .toHaveValue('Mealy machine 1')
        .expect(Locator.inside(inspector, Locator.text('Mealy machine · MealyMachine.make')))
        .toExist();
    }),
  );
});

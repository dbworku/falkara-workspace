import { Clipboard } from '@effect/platform-browser';
import { HtmlCommand } from '@effect/ui/html';
import { HtmlLocator, HtmlScene } from '@effect/ui/html/testing';
import { Locator, Story } from '@effect/ui/testing';
import { describe, expect, it } from '@effect/vitest';
import { Effect, Layer, Option, Rational } from 'effect';

import { CopyDesign, Editor } from '#src/Editor';
import {
  EditorMessage,
  activeOf,
  aimedOf,
  boundsOfBox,
  outlineActiveOf,
  pointerOf,
  selectedBoxesOf,
  sourceOf,
} from '#src/EditorDefinition';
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

  it('draws a dragged box to the grid, clinging near a line and reaching halfway between two', () => {
    expect(
      Geometry.attract({ x: Geometry.gridStep * 3 + 2, y: -Geometry.gridStep - 3 }),
    ).toStrictEqual({ x: Geometry.gridStep * 3, y: -Geometry.gridStep });
    expect(Geometry.attractCoordinate(Geometry.gridStep * 2.5)).toBe(Geometry.gridStep * 2.5);
    expect(Geometry.attractCoordinate(-0.4)).toBe(0);
  });

  it.effect(
    'takes up the session the browser keeps, its pins first, and keeps the session as it changes',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        const design = {
          boxes: [
            {
              id: 'box-4',
              primitive: 'MealyMachine.make',
              position: { x: 64, y: 32 },
              parameters: { structure: 'fun s i => (i, s)' },
            },
          ],
          wires: [],
        };
        const keys = story.subscriptions;

        story.send(EditorMessage.ClickedPin({ primitive: 'MealyMachine.make' })).send(
          EditorMessage.RestoredSession({
            design,
            view: { x: -40, y: 12, zoom: 1.5 },
            collapsed: ['runs'],
            pinned: ['MealyMachine.series', 'MealyMachine.gone', 'MealyMachine.make'],
            paletteWidth: 9999,
            rail: true,
            inspectorWidth: 1,
            inspectorFolded: true,
            file: { name: 'Kept.design.json', design },
          }),
        );

        expect(story.model.design).toStrictEqual(design);
        expect(story.model.inspectorWidth).toBe(Geometry.inspectorWidths.minimum);
        expect(story.model.inspectorFolded).toBe(true);
        expect(story.model.file?.name).toBe('Kept.design.json');
        expect(story.model.view).toStrictEqual({ x: -40, y: 12, zoom: 1.5 });
        expect(story.model.collapsed).toStrictEqual(['runs']);
        expect(story.model.paletteWidth).toBe(Geometry.paletteWidths.maximum);
        expect(story.model.rail).toBe(true);
        expect(story.model.pinned).toStrictEqual(['MealyMachine.series', 'MealyMachine.make']);
        // The session changed, so the keeping is keyed anew; a box placed next is numbered after those of the session.
        expect(story.subscriptions.find((key) => key.startsWith('keep:'))).not.toBe(
          keys.find((key) => key.startsWith('keep:')),
        );
        story.send(
          EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.make', pointer: false }),
        );
        expect(story.model.design.boxes.at(-1)?.id).toBe('box-5');
      }),
  );

  it.effect('keeps the design placed before the browser gave the session it keeps', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});

      story
        .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.series', pointer: false }))
        .send(
          EditorMessage.RestoredSession({
            design: { boxes: [], wires: [] },
            view: { x: 0, y: 0, zoom: 2 },
            collapsed: [],
            pinned: [],
            paletteWidth: Geometry.paletteWidths.initial,
            rail: false,
            inspectorWidth: Geometry.inspectorWidths.initial,
            inspectorFolded: false,
            file: null,
          }),
        );

      expect(story.model.design.boxes.map((box) => box.primitive)).toStrictEqual([
        'MealyMachine.series',
      ]);
      expect(story.model.view.zoom).toBe(1);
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
    'places a chosen primitive in the middle of the view, never exactly on a box, and highlights it',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        // The middle of a panel 800 by 600 at the origin, less half a Mealy machine, a header and a row of ports.
        const middle = Geometry.snap({
          x: 400 - Geometry.boxWidth / 2,
          y: 300 - (Geometry.headerHeight + Geometry.portHeight) / 2,
        });

        story
          .send(EditorMessage.ResizedCanvas({ x: 0, y: 0, width: 800, height: 600 }))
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
    'zooms in and out by the levels about the centre of the panel, and back to the size of the canvas',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});

        story
          .send(EditorMessage.ClickedZoom({ direction: 'in' }))
          .expectExact(HtmlCommand.Measure)
          .resolve(HtmlCommand.Measure, Option.some(canvasAt(300, 100)));
        expect(story.model.view.zoom).toBe(1.1);
        // The centre of the panel, half its size from its corner, lies over the same point of the canvas.
        expect((960 / 2 - story.model.view.x) / story.model.view.zoom).toBeCloseTo(960 / 2);
        expect((640 / 2 - story.model.view.y) / story.model.view.zoom).toBeCloseTo(640 / 2);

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
        expect(story.model.view).toStrictEqual(Geometry.fit(bounds, canvasAt(200, 0), 1));
        expect(story.model.view).not.toStrictEqual(
          Geometry.fit(bounds, { width: 400, height: 640 }, 1),
        );
        expect(story.model.panel).toStrictEqual({ x: 200, y: 0, width: 960, height: 640 });
      }),
  );

  it.effect(
    'holds a notification of a success while the pointer rests on it, keeping what is left of its stay',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story.send(
          EditorMessage.SucceededCopyDesign({ json: '{\n  "boxes": [],\n  "wires": []\n}' }),
        );
        // The notification shown last is numbered by the count of those shown.
        const id = story.model.toastCount;

        story
          .send(EditorMessage.ShowedToast({ id, at: 1000 }))
          .send(EditorMessage.HoveredToast({ id, paused: true }))
          .send(EditorMessage.HeldToast({ id, at: 2500 }));
        expect(story.model.toasts).toMatchObject([
          { paused: true, remaining: 2500, shownAt: null },
        ]);

        story
          .send(EditorMessage.HoveredToast({ id, paused: false }))
          .send(EditorMessage.ShowedToast({ id, at: 9000 }))
          .send(EditorMessage.HoveredToast({ id, paused: true }))
          .send(EditorMessage.HeldToast({ id, at: 10000 }));
        expect(story.model.toasts).toMatchObject([{ remaining: 1500 }]);

        story.send(EditorMessage.ExpiredToast({ id }));
        expect(story.model.toasts).toHaveLength(1);
        story
          .send(EditorMessage.HoveredToast({ id, paused: false }))
          .send(EditorMessage.ExpiredToast({ id }));
        expect(story.model.toasts).toStrictEqual([]);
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
  it.effect(
    'gives a stream of inputs its values one by one, of the type its wire gives, and takes one away',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});

        story
          .send(EditorMessage.ClickedPrimitive({ primitive: 'Wiring.input', pointer: false }))
          .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.scale', pointer: false }))
          .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'signal', pointer: false }))
          .send(EditorMessage.ClickedInput({ box: 'box-2', port: 'input' }))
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

  it.effect('takes a loop of signals through a delay, and refuses one through no delay', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});

      story
        .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.scale', pointer: false }))
        .send(EditorMessage.ClickedPrimitive({ primitive: 'Wiring.delay', pointer: false }))
        .send(EditorMessage.ClickedPrimitive({ primitive: 'MealyMachine.scale', pointer: false }))
        .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'output', pointer: false }))
        .send(EditorMessage.ClickedInput({ box: 'box-2', port: 'input' }))
        .send(EditorMessage.ClickedOutput({ box: 'box-2', port: 'output', pointer: false }))
        .send(EditorMessage.ClickedInput({ box: 'box-1', port: 'input' }));

      expect(story.model.design.wires).toHaveLength(2);
      expect(story.model.refused).toBeNull();

      story
        .send(EditorMessage.ClickedOutput({ box: 'box-1', port: 'output', pointer: false }))
        .send(EditorMessage.ClickedInput({ box: 'box-3', port: 'input' }));

      expect(story.model.refused).toBeNull();

      story
        .send(EditorMessage.ClickedOutput({ box: 'box-3', port: 'output', pointer: false }))
        .send(EditorMessage.ClickedInput({ box: 'box-1', port: 'input' }));

      expect(story.model.refused?._tag).toBe('Loop');
      expect(story.model.design.wires).toHaveLength(3);
    }),
  );

  it.effect(
    'offers Check and Run where the checker of the image of the palette answers, and says when it holds another',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        const offer = { check: true, run: true, expert: false, image: Palette.image };

        story.send(EditorMessage.AnsweredCapabilities({ offer: null }));
        expect([story.model.capabilities, story.model.toasts]).toStrictEqual([null, []]);

        story.send(EditorMessage.AnsweredCapabilities({ offer }));
        expect(story.model.capabilities).toStrictEqual(offer);

        story.send(EditorMessage.AnsweredCapabilities({ offer: { ...offer, image: 'another' } }));
        expect(story.model.capabilities).toBeNull();
        expect(story.model.toasts.map(({ kind }) => kind)).toStrictEqual(['error']);
      }),
  );
});

describe('view', () => {
  it.effect(
    'draws a wire that follows the pointer dragged from an output port, and ends it on an input port',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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

  it.effect(
    'places a primitive dragged from the palette where it is released on the canvas, its box following the pointer',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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
        const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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

        expect(activeOf(story.model)).toBe('group:machines');
        press('ArrowDown');
        expect(story.model.active).toBe('row:machines:MealyMachine.make');
        press('ArrowLeft');
        expect(story.model.active).toBe('group:machines');
        press('ArrowLeft');
        expect(story.model.collapsed).toStrictEqual(['machines']);
        press('ArrowDown');
        expect(story.model.active).toBe('group:transformations');
        press('ArrowUp');
        press('ArrowRight');
        expect(story.model.collapsed).toStrictEqual([]);
        press('End');
        expect(story.model.active).toBe('row:signals:Wiring.second');
        press('Home');
        expect(story.model.active).toBe('group:machines');
        press('s');
        expect(story.model.active).toBe('row:machines:MealyMachine.scale');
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
      const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);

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

  it.effect('drags a box by its header, which hears the pointer move only from the press on', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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
        const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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

  it.effect(
    'pans by a touch or the middle button on the canvas, not by a press on a box, and by the arrow keys on the canvas',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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
    'zooms by its buttons, and by keys anywhere but in a field, and hears Escape only while there is something to give up',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);

        scene
          .fireDocument('keydown', { key: 'Escape' })
          .expectIgnored()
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

  it.effect(
    'draws the grid as the background of the whole panel, from the origin of the view, its dots no closer than the closest spacing',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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
          .toHaveAttribute('style', /--x-backgroundPosition:-3008px 2992px/);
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

  it.effect('moves a box by the arrow keys without scrolling the page', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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
      const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
      scene.click(HtmlLocator.role('button', { name: 'Mealy machine' }));

      scene
        .keydown(HtmlLocator.role('group', { name: 'Mealy machine 1' }), 'a')
        .expectIgnored()
        .expectDefaultPrevented(false);
    }),
  );

  it.effect('draws a wire between two boxes by their ports, and names it on the input port', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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

  it.effect(
    'outlines the design while nothing is selected, unfolds the wires of a box, and selects what a row shows',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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

  it.effect('selects a wire by a click on it, and removes it from the inspector', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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

  it.effect('deletes the selected wire by Delete anywhere but in a field', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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

  it.effect('draws no wire whose types do not unify, and announces and shows why', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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

  it.effect('shows the type of every port of the selected box as the wires solve it', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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

  it.effect('keeps an input port focusable and inert while no wire is drawn', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
      scene.click(HtmlLocator.role('button', { name: 'Map output' }));

      scene
        .expect(HtmlLocator.role('button', { name: 'Input machine of Map output 1' }))
        .toHaveAttributes({ 'aria-disabled': 'true', disabled: false });
    }),
  );

  it.effect('shows every port by a handle beside its name, and names it by its label alone', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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

  it.effect(
    'offers the input ports of the other boxes while a wire is drawn, not those of its own',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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
      const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
      scene
        .click(HtmlLocator.role('button', { name: 'Mealy machine' }))
        .click(HtmlLocator.role('button', { name: 'Output machine of Mealy machine 1' }));

      scene.fireDocument('keydown', { key: 'Escape' }).expect(canvasStatus).toHaveText('');
    }),
  );

  it.effect(
    'writes a parameter of the selected box from its field as Enter takes it, and shows it in the text of the design file',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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
        const scene = (yield* HtmlScene.make(Editor, {})).subscription(
          'capabilities',
          EditorMessage.AnsweredCapabilities({
            offer: { check: true, run: true, expert: false, image: Palette.image },
          }),
        );
        const numerator = HtmlLocator.role('textbox', { name: 'Numerator' });
        const denominator = HtmlLocator.role('textbox', { name: 'Denominator' });

        scene
          .click(HtmlLocator.role('button', { name: 'Scale' }))
          .expect(HtmlLocator.role('textbox', { name: 'factor in Lean' }))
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

  it.effect('says that a value waits for a wire to give its type', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {})).subscription(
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

  it.effect(
    'shows the text of the design file in a dialog, every line numbered, in a region the keyboard reaches',
    () =>
      Effect.gen(function* () {
        const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);

        scene
          .click(HtmlLocator.role('button', { name: 'File' }))
          .resolve(HtmlCommand.Focus, { found: true })
          .click(HtmlLocator.role('menuitem', { name: 'View JSON' }))
          .expect(HtmlLocator.role('group', { name: 'Design file' }))
          .toHaveAttribute('tabindex', '0');
        // Read from the element itself, as the text an expectation compares has its white space collapsed; the numbers of the lines lead them.
        expect(Locator.textOf(scene.get(HtmlLocator.role('group', { name: 'Design file' })))).toBe(
          '1{2  "boxes": [],3  "wires": []4}',
        );
      }),
  );

  it.effect('copies the design file from the menu of the file and says so in a notification', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);

      scene
        .click(HtmlLocator.role('button', { name: 'File' }))
        .resolve(HtmlCommand.Focus, { found: true })
        .click(HtmlLocator.role('menuitem', { name: 'Copy as JSON' }))
        .expectExact(CopyDesign)
        .resolve(
          CopyDesign,
          EditorMessage.SucceededCopyDesign({ json: '{\n  "boxes": [],\n  "wires": []\n}' }),
        )
        .expect(
          Locator.inside(
            HtmlLocator.role('region', { name: 'Notifications' }),
            Locator.text('Copied the design file as JSON.'),
          ),
        )
        .toExist();
    }),
  );

  it.effect('says when the clipboard refused the design file', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);

      scene
        .click(HtmlLocator.role('button', { name: 'File' }))
        .resolve(HtmlCommand.Focus, { found: true })
        .click(HtmlLocator.role('menuitem', { name: 'Copy as JSON' }))
        .resolve(
          CopyDesign,
          EditorMessage.FailedCopyDesign({ json: '{\n  "boxes": [],\n  "wires": []\n}' }),
        )
        .expect(
          Locator.inside(
            HtmlLocator.role('region', { name: 'Notifications' }),
            Locator.text('Could not copy the design file. Select its text in View JSON instead.'),
          ),
        )
        .toExist();
    }),
  );

  it.effect('deletes the selected box from the inspector and moves focus to the canvas', () =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {})).subscription('capabilities', development);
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

describe('CopyDesign', () => {
  it.effect('writes the text to the clipboard and says the clipboard took it', () =>
    Effect.gen(function* () {
      const written: Array<string> = [];

      const message = yield* CopyDesign.make({ json: '{}' }).effect.pipe(
        Effect.provide(
          CopyDesign.layer.pipe(
            Layer.provide(
              Layer.succeed(
                Clipboard.Clipboard,
                Clipboard.make({
                  read: Effect.succeed([]),
                  readString: Effect.succeed(''),
                  write: () => Effect.void,
                  writeString: (text) => Effect.sync(() => void written.push(text)),
                }),
              ),
            ),
          ),
        ),
      );

      expect(message).toStrictEqual(EditorMessage.SucceededCopyDesign({ json: '{}' }));
      expect(written).toStrictEqual(['{}']);
    }),
  );

  it.effect('says the clipboard refused the text when it does', () =>
    Effect.gen(function* () {
      const message = yield* CopyDesign.make({ json: '{}' }).effect.pipe(
        Effect.provide(
          CopyDesign.layer.pipe(
            Layer.provide(
              Layer.succeed(
                Clipboard.Clipboard,
                Clipboard.make({
                  read: Effect.succeed([]),
                  readString: Effect.succeed(''),
                  write: () => Effect.void,
                  writeString: () =>
                    Effect.fail(
                      new Clipboard.ClipboardError({ message: 'refused', cause: undefined }),
                    ),
                }),
              ),
            ),
          ),
        ),
      );

      expect(message).toStrictEqual(EditorMessage.FailedCopyDesign({ json: '{}' }));
    }),
  );
});

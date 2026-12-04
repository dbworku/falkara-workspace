import { describe, expect, it } from '@effect/vitest';
import { Effect } from 'effect';
import { Story } from 'effect/ui/testing';

import { Editor } from '#src/Editor';
import { EditorMessage } from '#src/EditorDefinition';
import * as Geometry from '#src/Geometry';

describe('update', () => {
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
            mode: 'circuits',
            collapsed: ['runs'],
            pinned: ['MealyMachine.series', 'MealyMachine.gone', 'MealyMachine.make'],
            paletteWidth: 9999,
            rail: true,
            inspectorWidth: 1,
            inspectorFolded: true,
            file: { name: 'Kept.design.json', design },
            started: true,
            connections: [{ provider: 'github', account: 'falkara' }],
            recent: [{ provider: 'github', repository: 'falkara/workspace' }],
          }),
        );

        expect(story.model.design).toStrictEqual(design);
        expect(story.model.inspectorWidth).toBe(Geometry.inspectorWidths.minimum);
        expect(story.model.inspectorFolded).toBe(true);
        expect(story.model.file?.name).toBe('Kept.design.json');
        expect(story.model.view).toStrictEqual({ x: -40, y: 12, zoom: 1.5 });
        expect(story.model.mode).toBe('circuits');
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
            mode: 'signals',
            collapsed: [],
            pinned: [],
            paletteWidth: Geometry.paletteWidths.initial,
            rail: false,
            inspectorWidth: Geometry.inspectorWidths.initial,
            inspectorFolded: false,
            file: null,
            started: false,
            connections: [],
            recent: [],
          }),
        );

      expect(story.model.design.boxes.map((box) => box.primitive)).toStrictEqual([
        'MealyMachine.series',
      ]);
      expect(story.model.view.zoom).toBe(1);
    }),
  );
});

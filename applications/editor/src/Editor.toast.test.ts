import { Story } from '@effect/ui/testing';
import { describe, expect, it } from '@effect/vitest';
import { Effect } from 'effect';

import { Editor } from '#src/Editor';
import { EditorMessage } from '#src/EditorDefinition';

describe('update', () => {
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
});

import { Clipboard } from '@effect/platform-browser';
import { HtmlCommand } from '@effect/ui/html';
import { HtmlLocator, HtmlScene } from '@effect/ui/html/testing';
import { Locator } from '@effect/ui/testing';
import { describe, expect, it } from '@effect/vitest';
import { Effect, Layer } from 'effect';

import { Editor } from '#src/Editor';
import { EditorMessage } from '#src/EditorDefinition';
import { CopyDesign } from '#src/FileUpdate';
import * as Palette from '#src/Palette';

/** The answer of the development server to the editor as it starts, which a Story and a Scene give in place of the Subscription that asks for it: it checks and runs a design and elaborates the texts of Lean, so that the palette offers every primitive. */
const development = EditorMessage.AnsweredCapabilities({
  offer: { check: true, run: true, expert: true, image: Palette.image },
});

describe('view', () => {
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

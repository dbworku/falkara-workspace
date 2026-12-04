import { Clipboard } from '@effect/platform-browser';
import { describe, expect, it } from '@effect/vitest';
import { Effect, Layer } from 'effect';
import { HtmlCommand } from 'effect/ui/html';
import { HtmlLocator, HtmlScene } from 'effect/ui/html/testing';
import { RadioGroup, RadioGroupEvents } from 'effect/ui/kit';
import { Locator } from 'effect/ui/testing';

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
        const scene = (yield* HtmlScene.make(Editor, {}))
          .fireDocument('keydown', { key: 'Escape' })
          .subscription('capabilities', development);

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
      const scene = (yield* HtmlScene.make(Editor, {}))
        .fireDocument('keydown', { key: 'Escape' })
        .subscription('capabilities', development);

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
      const scene = (yield* HtmlScene.make(Editor, {}))
        .fireDocument('keydown', { key: 'Escape' })
        .subscription('capabilities', development);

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

describe('export', () => {
  /** The scene with the menu of the file open, beside a checker that offers what it is given. */
  const withMenu = (program: boolean) =>
    Effect.gen(function* () {
      const scene = (yield* HtmlScene.make(Editor, {}))
        .fireDocument('keydown', { key: 'Escape' })
        .subscription(
          'capabilities',
          EditorMessage.AnsweredCapabilities({
            offer: { check: true, run: true, program, expert: false, image: Palette.image },
          }),
        );
      return scene
        .click(HtmlLocator.role('button', { name: 'File' }))
        .resolve(HtmlCommand.Focus, { found: true });
    });

  it.effect(
    'offers Export program where the checker gives programs, disabled while the canvas is empty',
    () =>
      Effect.gen(function* () {
        (yield* withMenu(true))
          .expect(HtmlLocator.role('menuitem', { name: 'Export program' }))
          .toHaveAttribute('aria-disabled', 'true');
      }),
  );

  it.effect('offers no Export program where the checker gives no program', () =>
    Effect.gen(function* () {
      (yield* withMenu(false))
        .expect(HtmlLocator.role('menuitem', { name: 'Export program' }))
        .toBeAbsent();
    }),
  );
});

describe('package', () => {
  /** The scene with the dialog of the package opened from the menu of the file. */
  const withPackageDialog = Effect.gen(function* () {
    const scene = (yield* HtmlScene.make(Editor, {}))
      .fireDocument('keydown', { key: 'Escape' })
      .subscription('capabilities', development);
    return scene
      .click(HtmlLocator.role('button', { name: 'File' }))
      .resolve(HtmlCommand.Focus, { found: true })
      .click(HtmlLocator.role('menuitem', { name: 'Package…' }));
  });

  /** The text of the design file, as View JSON shows it, without the numbers of its lines. */
  const designFileOf = (scene: Effect.Success<typeof withPackageDialog>) =>
    Locator.textOf(
      scene
        .click(HtmlLocator.role('button', { name: 'File' }))
        .resolve(HtmlCommand.Focus, { found: true })
        .click(HtmlLocator.role('menuitem', { name: 'View JSON' }))
        .get(HtmlLocator.role('group', { name: 'Design file' })),
    ).replace(/\d+(?=[{} "\]])/g, '');

  it.effect(
    'starts the dialog from a library named after the design, which an untitled design is not',
    () =>
      Effect.gen(function* () {
        const scene = yield* withPackageDialog;

        scene.expect(HtmlLocator.role('textbox', { name: 'Name on npm' })).toHaveValue('design');
        scene
          .expect(HtmlLocator.role('radio', { name: 'Library' }))
          .toHaveAttribute('aria-checked', 'true');
      }),
  );

  it.effect(
    'gives the design the package written and picked in its dialog, which the design file holds',
    () =>
      Effect.gen(function* () {
        const scene = (yield* withPackageDialog)
          .type(HtmlLocator.role('textbox', { name: 'Name on npm' }), '@acme/accumulator')
          // The group of the ways a package ships is a component of its own, which says what was picked.
          .childEmit(RadioGroup, 'kind', RadioGroupEvents.Picked({ value: 'application' }))
          .click(HtmlLocator.role('button', { name: 'Save' }));

        scene
          .expect(
            Locator.inside(
              HtmlLocator.role('region', { name: 'Notifications' }),
              Locator.text('The design ships as @acme/accumulator.'),
            ),
          )
          .toExist();
        expect(designFileOf(scene)).toContain(
          '"package": {    "name": "@acme/accumulator",    "kind": "application"  }',
        );
      }),
  );

  it.effect('keeps the dialog open and says why where npm takes no package of the name', () =>
    Effect.gen(function* () {
      const scene = (yield* withPackageDialog)
        .type(HtmlLocator.role('textbox', { name: 'Name on npm' }), 'Not A Name')
        .click(HtmlLocator.role('button', { name: 'Save' }));

      scene
        .expect(HtmlLocator.role('textbox', { name: 'Name on npm' }))
        .toHaveAttribute('aria-invalid', 'true');
      expect(
        designFileOf(scene.click(HtmlLocator.role('button', { name: 'Cancel' }))),
      ).not.toContain('"package"');
    }),
  );

  it.effect('removes the package of the design, which only a design with one offers', () =>
    Effect.gen(function* () {
      const scene = (yield* withPackageDialog).click(HtmlLocator.role('button', { name: 'Save' }));

      scene
        .click(HtmlLocator.role('button', { name: 'File' }))
        .resolve(HtmlCommand.Focus, { found: true })
        .click(HtmlLocator.role('menuitem', { name: 'Package…' }))
        .click(HtmlLocator.role('button', { name: 'Remove package' }));

      expect(designFileOf(scene)).not.toContain('"package"');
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

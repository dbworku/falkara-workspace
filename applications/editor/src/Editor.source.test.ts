// @vitest-environment happy-dom
import { describe, expect, it } from '@effect/vitest';
import { Effect, Option } from 'effect';
import { HtmlCommand } from 'effect/ui/html';
import { HtmlLocator, HtmlScene } from 'effect/ui/html/testing';
import { Locator, Story } from 'effect/ui/testing';

import { Editor } from '#src/Editor';
import { EditorMessage } from '#src/EditorDefinition';
import * as Examples from '#src/Examples';
import * as Repositories from '#src/Repositories';
import { ConnectSource, ListFiles, ListRepositories, ReadSourceFile } from '#src/SourceUpdate';
import { middleOf } from '#src/SourceView';

/** The repositories a test lists: the workspace, changed last, notes, and an archive changed long ago. */
const repositories: ReadonlyArray<Repositories.Repository> = [
  { owner: 'falkara', name: 'notes', changed: '2026-11-28T17:40:00Z', branch: 'main' },
  { owner: 'falkara', name: 'archive', changed: '2026-06-02T08:05:00Z', branch: 'main' },
  { owner: 'falkara', name: 'workspace', changed: '2026-12-04T09:12:00Z', branch: 'main' },
];

/** The path of Twice in the workspace. */
const twice = 'applications/editor/designs/Twice.wiring.json';

/** An editor offered both providers and connected to GitHub, with its picker open over the repositories, loaded. */
const pickerOpen = Effect.gen(function* () {
  const story = yield* Story.make(Editor, {});
  story
    .send(EditorMessage.AnsweredSources({ providers: ['github', 'gitlab'] }))
    .send(EditorMessage.ClickedSource({ provider: 'github' }))
    .resolve(
      ConnectSource,
      EditorMessage.SucceededConnectSource({ provider: 'github', account: 'falkara' }),
    )
    .resolve(
      ListRepositories,
      EditorMessage.SucceededListRepositories({ provider: 'github', repositories }),
    )
    .resolve(HtmlCommand.Focus, { found: true });
  return story;
});

describe('sources', () => {
  it('cuts an account too long for its segment in its middle, keeping its start and its end', () => {
    expect(middleOf('falkara', 7)).toBe('falkara');
    expect(middleOf('falkara-workspace', 9)).toBe('falk…pace');
  });

  it.effect(
    'connects by the sign-in of the provider, the source at work meanwhile, and opens the picker once connected',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story
          .send(EditorMessage.AnsweredSources({ providers: ['github', 'gitlab'] }))
          .send(EditorMessage.ClickedSource({ provider: 'github' }))
          .expectExact(ConnectSource);

        expect(story.model.signingIn).toBe('github');
        story.resolve(
          ConnectSource,
          EditorMessage.SucceededConnectSource({ provider: 'github', account: 'falkara' }),
        );

        expect(story.model.signingIn).toBeNull();
        expect(story.model.connections).toStrictEqual([{ provider: 'github', account: 'falkara' }]);
        expect(story.model.picker?.view).toStrictEqual({
          _tag: 'Repositories',
          load: { _tag: 'Loading' },
        });
        story
          .resolve(
            ListRepositories,
            EditorMessage.SucceededListRepositories({ provider: 'github', repositories }),
          )
          .resolve(HtmlCommand.Focus, { found: true });
      }),
  );

  it.effect('returns to rest and says so where the sign-in is closed or refused', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story
        .send(EditorMessage.AnsweredSources({ providers: ['github', 'gitlab'] }))
        .send(EditorMessage.ClickedSource({ provider: 'gitlab' }))
        .resolve(ConnectSource, EditorMessage.RefusedConnectSource({ provider: 'gitlab' }));

      expect(story.model.signingIn).toBeNull();
      expect(story.model.connections).toStrictEqual([]);
      expect(story.model.picker).toBeNull();
      expect(story.model.toasts.at(-1)).toMatchObject({
        kind: 'error',
        text: 'Not connected to GitLab. The sign-in was closed or refused.',
      });
    }),
  );

  it.effect(
    'offers the providers in the bar of the start screen disabled, not yet available, and connects one from the menu of the file, opening its picker',
    () =>
      Effect.gen(function* () {
        const scene = yield* HtmlScene.make(Editor, {});
        const github = HtmlLocator.role('button', { name: 'Connect GitHub' });

        scene
          .subscription(
            'sources',
            EditorMessage.AnsweredSources({ providers: ['github', 'gitlab'] }),
          )
          .expect(HtmlLocator.role('group', { name: 'Open an existing design' }))
          .toExist()
          .expect(HtmlLocator.role('button', { name: 'Open file' }))
          .toExist()
          .expect(HtmlLocator.role('button', { name: 'Connect GitLab' }))
          .toExist()
          .expect(Locator.text('or open'))
          .toHaveCount(0)
          .expect(Locator.text('Read access to the repositories you choose.'))
          .toHaveCount(0)
          .expect(github)
          .toHaveAttribute('title', 'GitHub is not available yet')
          .expect(github)
          .toHaveAttribute('disabled', '')
          .fireDocument('keydown', { key: 'Escape' })
          .click(HtmlLocator.role('button', { name: 'File' }))
          .resolve(HtmlCommand.Focus, { found: true })
          .click(HtmlLocator.role('menuitem', { name: 'Open from GitHub…' }))
          .resolve(
            ConnectSource,
            EditorMessage.SucceededConnectSource({ provider: 'github', account: 'falkara' }),
          )
          .resolve(
            ListRepositories,
            EditorMessage.SucceededListRepositories({ provider: 'github', repositories }),
          )
          .resolve(HtmlCommand.Focus, { found: true })
          .expect(HtmlLocator.role('dialog', { name: 'Open from GitHub' }))
          .toExist();
      }),
  );

  it.effect('offers no provider and says nothing of access where none is offered', () =>
    Effect.gen(function* () {
      const scene = yield* HtmlScene.make(Editor, {});
      scene
        .subscription('sources', EditorMessage.AnsweredSources({ providers: [] }))
        .expect(HtmlLocator.role('button', { name: 'Open file' }))
        .toExist()
        .expect(HtmlLocator.role('button', { name: 'Connect GitHub' }))
        .toHaveCount(0)
        .expect(Locator.text('Read access to the repositories you choose.'))
        .toHaveCount(0);
    }),
  );
});

describe('picker', () => {
  it.effect(
    'lists the repositories, those designs were opened from first, then the latest changed, and filters them by the search',
    () =>
      Effect.gen(function* () {
        const story = yield* Story.make(Editor, {});
        story
          .send(EditorMessage.AnsweredSources({ providers: ['github'] }))
          .send(
            EditorMessage.RestoredSession({
              design: story.model.design,
              view: story.model.view,
              mode: story.model.mode,
              collapsed: [],
              pinned: [],
              paletteWidth: story.model.paletteWidth,
              rail: false,
              inspectorWidth: story.model.inspectorWidth,
              inspectorFolded: false,
              file: null,
              started: false,
              connections: [{ provider: 'github', account: 'falkara' }],
              recent: [{ provider: 'github', repository: 'falkara/archive' }],
            }),
          )
          .send(EditorMessage.ClickedSource({ provider: 'github' }))
          .resolve(
            ListRepositories,
            EditorMessage.SucceededListRepositories({ provider: 'github', repositories }),
          )
          .resolve(HtmlCommand.Focus, { found: true });
        const names = () =>
          story.model.picker?.view._tag === 'Repositories' &&
          story.model.picker.view.load._tag === 'Loaded'
            ? [...story.model.picker.view.load.repositories]
            : [];

        expect(names()).toHaveLength(3);
        story.send(EditorMessage.PressedPickerKey({ key: 'Enter' }));
        expect(story.model.picker?.view).toMatchObject({
          _tag: 'Files',
          repository: { name: 'archive' },
        });
        story
          .resolve(
            ListFiles,
            EditorMessage.FailedListFiles({
              repository: 'falkara/archive',
              branch: 'main',
              reason: 'The files of falkara/archive could not be listed.',
            }),
          )
          .send(EditorMessage.PressedPickerEscape())
          .send(EditorMessage.UpdatedPickerQuery({ query: 'work' }))
          .send(EditorMessage.PressedPickerKey({ key: 'Enter' }));
        expect(story.model.picker?.view).toMatchObject({
          _tag: 'Files',
          repository: { name: 'workspace' },
        });
        story.resolve(
          ListFiles,
          EditorMessage.SucceededListFiles({
            repository: 'falkara/workspace',
            branch: 'main',
            branches: ['main'],
            paths: [twice],
          }),
        );
      }),
  );

  it.effect(
    'moves through the rows by the keys, going back from the files by Escape and closing over the repositories',
    () =>
      Effect.gen(function* () {
        const story = yield* pickerOpen;
        story
          .send(EditorMessage.PressedPickerKey({ key: 'ArrowDown' }))
          .send(EditorMessage.PressedPickerKey({ key: 'ArrowDown' }))
          .send(EditorMessage.PressedPickerKey({ key: 'ArrowDown' }));
        expect(story.model.picker?.active).toBe(2);
        story
          .send(EditorMessage.PressedPickerKey({ key: 'Home' }))
          .send(EditorMessage.PressedPickerKey({ key: 'Enter' }));
        // The latest changed comes first: the workspace.
        expect(story.model.picker?.view).toMatchObject({
          _tag: 'Files',
          repository: { name: 'workspace' },
          load: { _tag: 'Loading' },
        });
        story
          .resolve(
            ListFiles,
            EditorMessage.SucceededListFiles({
              repository: 'falkara/workspace',
              branch: 'main',
              branches: ['main', 'theory'],
              paths: [twice],
            }),
          )
          .send(EditorMessage.PressedPickerEscape());
        expect(story.model.picker?.view._tag).toBe('Repositories');
        expect(story.model.picker?.active).toBe(0);
        story.send(EditorMessage.PressedPickerEscape());
        expect(story.model.picker).toBeNull();
      }),
  );

  it.effect('retries what failed, and lists another branch of a repository', () =>
    Effect.gen(function* () {
      const story = yield* Story.make(Editor, {});
      story
        .send(EditorMessage.AnsweredSources({ providers: ['gitlab'] }))
        .send(EditorMessage.ClickedSource({ provider: 'gitlab' }))
        .resolve(
          ConnectSource,
          EditorMessage.SucceededConnectSource({ provider: 'gitlab', account: 'falkara' }),
        )
        .resolve(
          ListRepositories,
          EditorMessage.FailedListRepositories({
            provider: 'gitlab',
            reason: 'GitLab answered 503.',
          }),
        )
        .resolve(HtmlCommand.Focus, { found: true });
      expect(story.model.picker?.view).toStrictEqual({
        _tag: 'Repositories',
        load: { _tag: 'Failed', reason: 'GitLab answered 503.' },
      });
      story
        .send(EditorMessage.RetriedPicker())
        .resolve(
          ListRepositories,
          EditorMessage.SucceededListRepositories({ provider: 'gitlab', repositories }),
        )
        .send(EditorMessage.ChoseRepository({ repository: 'falkara/workspace' }))
        .resolve(
          ListFiles,
          EditorMessage.SucceededListFiles({
            repository: 'falkara/workspace',
            branch: 'main',
            branches: ['main', 'theory'],
            paths: [twice],
          }),
        )
        .send(EditorMessage.ChoseBranch({ branch: 'theory' }));
      expect(story.model.picker?.view).toMatchObject({
        _tag: 'Files',
        branch: 'theory',
        load: { _tag: 'Loading' },
      });
      story.resolve(
        ListFiles,
        EditorMessage.SucceededListFiles({
          repository: 'falkara/workspace',
          branch: 'theory',
          branches: ['main', 'theory'],
          paths: [],
        }),
      );
    }),
  );

  it.effect(
    'opens a design file chosen as a file from the disk opens, with where it came from, in one step of the history',
    () =>
      Effect.gen(function* () {
        const story = yield* pickerOpen;
        story
          .send(EditorMessage.ChoseRepository({ repository: 'falkara/workspace' }))
          .resolve(
            ListFiles,
            EditorMessage.SucceededListFiles({
              repository: 'falkara/workspace',
              branch: 'main',
              branches: ['main'],
              paths: [twice],
            }),
          )
          .send(EditorMessage.ChoseSourceFile({ path: twice }))
          .resolve(
            ReadSourceFile,
            EditorMessage.SucceededReadSource({
              provider: 'github',
              repository: 'falkara/workspace',
              path: twice,
              text: Option.getOrThrow(Examples.named('Twice.wiring.json')).text,
            }),
          );

        expect(story.model.picker).toBeNull();
        expect(story.model.started).toBe(true);
        expect(story.model.file).toMatchObject({
          name: 'Twice.wiring.json',
          origin: { provider: 'github', repository: 'falkara/workspace' },
        });
        expect(story.model.history.past).toHaveLength(1);
        expect(story.model.recent).toStrictEqual([
          { provider: 'github', repository: 'falkara/workspace' },
        ]);
        expect(story.model.toasts.at(-1)?.text).toBe('Opened Twice.wiring.json.');
      }),
  );

  it.effect(
    'chooses a repository and a design file by a click, and names the repository the design came from in the header of the inspector',
    () =>
      Effect.gen(function* () {
        const scene = yield* HtmlScene.make(Editor, {});
        scene
          .subscription('sources', EditorMessage.AnsweredSources({ providers: ['gitlab'] }))
          .fireDocument('keydown', { key: 'Escape' })
          .click(HtmlLocator.role('button', { name: 'File' }))
          .resolve(HtmlCommand.Focus, { found: true })
          .click(HtmlLocator.role('menuitem', { name: 'Open from GitLab…' }))
          .resolve(
            ConnectSource,
            EditorMessage.SucceededConnectSource({ provider: 'gitlab', account: 'falkara' }),
          )
          .resolve(
            ListRepositories,
            EditorMessage.SucceededListRepositories({ provider: 'gitlab', repositories }),
          )
          .resolve(HtmlCommand.Focus, { found: true })
          .expect(HtmlLocator.role('dialog', { name: 'Open from GitLab' }))
          .toExist()
          .click(HtmlLocator.role('option', { name: /falkara\/workspace/ }))
          .resolve(
            ListFiles,
            EditorMessage.SucceededListFiles({
              repository: 'falkara/workspace',
              branch: 'main',
              branches: ['main'],
              paths: [twice],
            }),
          )
          .click(HtmlLocator.role('option', { name: twice }))
          .resolve(
            ReadSourceFile,
            EditorMessage.SucceededReadSource({
              provider: 'gitlab',
              repository: 'falkara/workspace',
              path: twice,
              text: Option.getOrThrow(Examples.named('Twice.wiring.json')).text,
            }),
          )
          .expect(
            Locator.inside(
              HtmlLocator.role('complementary', { name: 'Inspector' }),
              Locator.text('falkara/workspace', { exact: true }),
            ),
          )
          .toExist();
      }),
  );
});

describe('Repositories', () => {
  it.effect('tells the design files apart from the other files of a repository', () =>
    Effect.sync(() => {
      expect(
        ['README.md', twice, 'designs/Twice.design.json', 'designs/Twice.wiring.ts'].filter(
          Repositories.isDesignPath,
        ),
      ).toStrictEqual([twice, 'designs/Twice.design.json']);
    }),
  );

  it.effect(
    'mocks the workspace with the examples, notes with no design file, and an archive that fails',
    () =>
      Effect.gen(function* () {
        const repositories = yield* Repositories.Repositories;
        const workspace = yield* repositories.files('github', 'falkara/workspace', 'main');
        const notes = yield* repositories.files('github', 'falkara/notes', 'main');
        const archive = yield* Effect.flip(repositories.files('github', 'falkara/archive', 'main'));
        const text = yield* repositories.read('github', 'falkara/workspace', 'main', twice);

        expect(workspace.filter(Repositories.isDesignPath)).toHaveLength(Examples.examples.length);
        expect(notes.filter(Repositories.isDesignPath)).toStrictEqual([]);
        expect(archive.reason).toBe('The files of falkara/archive could not be listed.');
        expect(text).toBe(Option.getOrThrow(Examples.named('Twice.wiring.json')).text);
      }).pipe(Effect.provide(Repositories.Repositories.layerTest)),
  );
});

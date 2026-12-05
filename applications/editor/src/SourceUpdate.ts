import { Array, Effect, Layer, Option, Result, Schema } from 'effect';
import { Command, Component } from 'effect/ui';
import { HtmlCommand } from 'effect/ui/html';

import { designOf, opened, refused, withToast } from '#src/Changes';
import {
  EditorDef,
  EditorMessage,
  type EditorModel,
  type Picker,
  isExpert,
} from '#src/EditorDefinition';
import * as Repositories from '#src/Repositories';
import { pickerSearch, rowsOf } from '#src/SourceView';
import * as Stars from '#src/Stars';

/** The Command that connects to a provider by its own sign-in, and says to which account, or that the person closed the window or refused. */
export class ConnectSource extends Command.Service<ConnectSource>()('editor/ConnectSource', {
  args: { provider: Repositories.Provider },
  success: EditorMessage,
}) {
  static readonly layer = this.toLayer(
    Effect.gen(function* () {
      const repositories = yield* Repositories.Repositories;
      return ({ provider }) =>
        repositories.connect(provider).pipe(
          Effect.match({
            onSuccess: (account) => EditorMessage.SucceededConnectSource({ provider, account }),
            onFailure: () => EditorMessage.RefusedConnectSource({ provider }),
          }),
        );
    }),
  );
}

/** The Command that ends the connection to a provider. */
export class DisconnectSource extends Command.Service<DisconnectSource>()(
  'editor/DisconnectSource',
  { args: { provider: Repositories.Provider } },
) {
  static readonly layer = this.toLayer(
    Effect.gen(function* () {
      const repositories = yield* Repositories.Repositories;
      return ({ provider }) => repositories.disconnect(provider).pipe(Effect.as(Component.noop));
    }),
  );
}

/** The Command that lists the repositories of a provider the person chose to share. */
export class ListRepositories extends Command.Service<ListRepositories>()(
  'editor/ListRepositories',
  { args: { provider: Repositories.Provider }, success: EditorMessage },
) {
  static readonly layer = this.toLayer(
    Effect.gen(function* () {
      const repositories = yield* Repositories.Repositories;
      return ({ provider }) =>
        repositories.repositories(provider).pipe(
          Effect.match({
            onSuccess: (listed) =>
              EditorMessage.SucceededListRepositories({ provider, repositories: listed }),
            onFailure: ({ reason }) => EditorMessage.FailedListRepositories({ provider, reason }),
          }),
        );
    }),
  );
}

/** The Command that lists the design files of a branch of a repository, the files the editor opens, with the branches of the repository. */
export class ListFiles extends Command.Service<ListFiles>()('editor/ListFiles', {
  args: { provider: Repositories.Provider, repository: Schema.String, branch: Schema.String },
  success: EditorMessage,
}) {
  static readonly layer = this.toLayer(
    Effect.gen(function* () {
      const repositories = yield* Repositories.Repositories;
      return ({ provider, repository, branch }) =>
        Effect.all(
          [
            repositories.branches(provider, repository),
            repositories.files(provider, repository, branch),
          ],
          { concurrency: 'unbounded' },
        ).pipe(
          Effect.match({
            onSuccess: ([branches, paths]) =>
              EditorMessage.SucceededListFiles({
                repository,
                branch,
                branches,
                paths: paths.filter(Repositories.isDesignPath),
              }),
            onFailure: ({ reason }) =>
              EditorMessage.FailedListFiles({ repository, branch, reason }),
          }),
        );
    }),
  );
}

/** The Command that reads the text of a design file of a branch of a repository. */
export class ReadSourceFile extends Command.Service<ReadSourceFile>()('editor/ReadSourceFile', {
  args: {
    provider: Repositories.Provider,
    repository: Schema.String,
    branch: Schema.String,
    path: Schema.String,
  },
  success: EditorMessage,
}) {
  static readonly layer = this.toLayer(
    Effect.gen(function* () {
      const repositories = yield* Repositories.Repositories;
      return ({ provider, repository, branch, path }) =>
        repositories.read(provider, repository, branch, path).pipe(
          Effect.match({
            onSuccess: (text) =>
              EditorMessage.SucceededReadSource({ provider, repository, path, text }),
            onFailure: ({ reason }) => EditorMessage.FailedReadSource({ path, reason }),
          }),
        );
    }),
  );
}

/** The Commands of the sources, over the repositories of the providers that a Layer gives them. */
export const sourceLayer = Layer.mergeAll(
  ConnectSource.layer,
  DisconnectSource.layer,
  ListRepositories.layer,
  ListFiles.layer,
  ReadSourceFile.layer,
);

/** The name of the file of a path, after its last slash. */
const nameOf = (path: string): string => path.slice(path.lastIndexOf('/') + 1);

/** The picker as it opens on a provider: its repositories being loaded, with no search. */
const pickerOf = (provider: Repositories.Provider): Picker => ({
  provider,
  query: '',
  active: 0,
  view: { _tag: 'Repositories', load: { _tag: 'Loading' } },
});

/** What opening the picker on a provider changes and runs: the picker over its repositories, being loaded, focus in its search; the menus closed. */
const opening = (model: EditorModel, provider: Repositories.Provider) =>
  [
    { ...model, picker: pickerOf(provider), sourceMenu: null, fileMenu: false },
    [
      ListRepositories.make({ provider }),
      HtmlCommand.Focus.make({ ref: pickerSearch }).pipe(Command.asNoop),
    ],
  ] as const;

/** What choosing a row of the picker changes and runs: a repository shows its design files on its default branch, being loaded; a design file is read. */
const choosing = (model: EditorModel, picker: Picker, index: number) =>
  Option.match(Array.get(rowsOf(picker, model.recent), index), {
    onNone: () => [model, []] as const,
    onSome: (row) =>
      row._tag === 'Repository'
        ? ([
            {
              ...model,
              picker: {
                ...picker,
                query: '',
                active: 0,
                view: {
                  _tag: 'Files',
                  repository: row.repository,
                  repositories:
                    picker.view._tag === 'Repositories' && picker.view.load._tag === 'Loaded'
                      ? picker.view.load.repositories
                      : [],
                  branch: row.repository.branch,
                  branches: [row.repository.branch],
                  load: { _tag: 'Loading' },
                },
              },
            },
            [
              ListFiles.make({
                provider: picker.provider,
                repository: Repositories.fullNameOf(row.repository),
                branch: row.repository.branch,
              }),
            ],
          ] as const)
        : picker.view._tag === 'Files'
          ? ([
              model,
              [
                ReadSourceFile.make({
                  provider: picker.provider,
                  repository: Repositories.fullNameOf(picker.view.repository),
                  branch: picker.view.branch,
                  path: row.path,
                }),
              ],
            ] as const)
          : ([model, []] as const),
  });

/** What going back in the picker changes: from the design files of a repository to the repositories, the keyboard on the repository it came from; nothing over the repositories. */
const back = (picker: Picker, model: EditorModel): Picker =>
  picker.view._tag === 'Files'
    ? (() => {
        const back: Picker = {
          ...picker,
          query: '',
          active: 0,
          view: {
            _tag: 'Repositories',
            load: { _tag: 'Loaded', repositories: picker.view.repositories },
          },
        };
        const from = Repositories.fullNameOf(picker.view.repository);
        const index = rowsOf(back, model.recent).findIndex(
          (row) => row._tag === 'Repository' && Repositories.fullNameOf(row.repository) === from,
        );
        return { ...back, active: Math.max(index, 0) };
      })()
    : picker;

/** The update of the sources of a design and of the picker: which providers are offered, connecting to one and disconnecting, the menu of a connected source, the picker opened, its repositories, branches and design files loaded, searched, moved through and chosen, and a design file read and opened. */
export const sourceUpdate = {
  AnsweredSources: EditorDef.update('AnsweredSources', ($, { providers }) =>
    $.evolve({ sources: providers }),
  ),
  // The count of the stars of the repository, which the link beside the wordmark shows; it is a link out and no source, so no connection ever changes it. A count known is never given up for none, and the same count changes nothing; a count comes in at once where the first paint showed it already, the person asks for less motion or its short form is the one shown, fades in as the first of a visit, and rolls in from the one before otherwise.
  AnsweredStars: EditorDef.update('AnsweredStars', ($, { count, kept, still }) => {
    const shown = $.model.stars.count;
    return count === null || count === shown
      ? $.evolve({})
      : $.evolve({
          stars:
            kept || still || (shown !== null && Stars.shortOf(shown) === Stars.shortOf(count))
              ? { count, before: null, motion: 'none' }
              : shown === null
                ? { count, before: null, motion: 'fade' }
                : { count, before: shown, motion: 'roll' },
        });
  }),
  // The roll ended, so the count before leaves the document, and the count stays as it is.
  RolledStars: EditorDef.update('RolledStars', ($) =>
    $.evolve({ stars: { count: $.model.stars.count, before: null, motion: 'none' } }),
  ),
  // A source connects where the person is not connected, in a window of the provider, unless its sign-in is open already, and opens the picker where they are; the menus close.
  ClickedSource: EditorDef.update('ClickedSource', ($, { provider }) => {
    const closed = { ...$.model, sourceMenu: null, fileMenu: false };
    if ($.model.connections.some((connection) => connection.provider === provider)) {
      const [model, commands] = opening($.model, provider);
      return $.set(model).run(...commands);
    }
    return $.model.signingIn === null
      ? $.set({ ...closed, signingIn: provider }).run(ConnectSource.make({ provider }))
      : $.set(closed);
  }),
  // Connected, the source names the account and the picker opens, as the person connected to choose a design.
  SucceededConnectSource: EditorDef.update('SucceededConnectSource', ($, { provider, account }) => {
    const [model, commands] = opening(
      {
        ...$.model,
        signingIn: null,
        connections: [
          ...$.model.connections.filter((connection) => connection.provider !== provider),
          { provider, account },
        ],
      },
      provider,
    );
    return $.set(model).run(...commands);
  }),
  RefusedConnectSource: EditorDef.update('RefusedConnectSource', ($, { provider }) =>
    $.evolve({
      signingIn: null,
      ...withToast(
        $.model,
        'error',
        `Not connected to ${Repositories.titleOf(provider)}. The sign-in was closed or refused.`,
      ),
    }),
  ),
  ToggledSourceMenu: EditorDef.update('ToggledSourceMenu', ($, { provider }) =>
    $.evolve({ sourceMenu: (open) => (open === provider ? null : provider) }),
  ),
  // The menu of a connected source opens the picker, or ends the connection, which the browser forgets with it.
  ChoseSourceItem: EditorDef.update('ChoseSourceItem', ($, { provider, item }) => {
    if (item === 'choose') {
      const [model, commands] = opening($.model, provider);
      return $.set(model).run(...commands);
    }
    return $.evolve({
      sourceMenu: null,
      connections: (connections) =>
        connections.filter((connection) => connection.provider !== provider),
      ...withToast($.model, 'success', `Disconnected from ${Repositories.titleOf(provider)}.`),
    }).run(DisconnectSource.make({ provider }));
  }),
  SucceededListRepositories: EditorDef.update(
    'SucceededListRepositories',
    ($, { provider, repositories }) =>
      $.model.picker?.provider === provider && $.model.picker.view._tag === 'Repositories'
        ? $.evolve({
            picker: {
              ...$.model.picker,
              active: 0,
              view: { _tag: 'Repositories', load: { _tag: 'Loaded', repositories } },
            },
          })
        : $.model,
  ),
  FailedListRepositories: EditorDef.update('FailedListRepositories', ($, { provider, reason }) =>
    $.model.picker?.provider === provider && $.model.picker.view._tag === 'Repositories'
      ? $.evolve({
          picker: {
            ...$.model.picker,
            view: { _tag: 'Repositories', load: { _tag: 'Failed', reason } },
          },
        })
      : $.model,
  ),
  ChoseRepository: EditorDef.update('ChoseRepository', ($, { repository }) => {
    const picker = $.model.picker;
    if (picker === null) return $.model;
    const index = rowsOf(picker, $.model.recent).findIndex(
      (row) => row._tag === 'Repository' && Repositories.fullNameOf(row.repository) === repository,
    );
    const [model, commands] = choosing($.model, picker, index);
    return $.set(model).run(...commands);
  }),
  // Another branch lists its own design files.
  ChoseBranch: EditorDef.update('ChoseBranch', ($, { branch }) => {
    const picker = $.model.picker;
    if (picker === null || picker.view._tag !== 'Files') return $.model;
    return $.evolve({
      picker: { ...picker, active: 0, view: { ...picker.view, branch, load: { _tag: 'Loading' } } },
    }).run(
      ListFiles.make({
        provider: picker.provider,
        repository: Repositories.fullNameOf(picker.view.repository),
        branch,
      }),
    );
  }),
  SucceededListFiles: EditorDef.update(
    'SucceededListFiles',
    ($, { repository, branch, branches, paths }) => {
      const picker = $.model.picker;
      return picker !== null &&
        picker.view._tag === 'Files' &&
        Repositories.fullNameOf(picker.view.repository) === repository &&
        picker.view.branch === branch
        ? $.evolve({
            picker: {
              ...picker,
              active: 0,
              view: { ...picker.view, branches, load: { _tag: 'Loaded', paths } },
            },
          })
        : $.model;
    },
  ),
  FailedListFiles: EditorDef.update('FailedListFiles', ($, { repository, branch, reason }) => {
    const picker = $.model.picker;
    return picker !== null &&
      picker.view._tag === 'Files' &&
      Repositories.fullNameOf(picker.view.repository) === repository &&
      picker.view.branch === branch
      ? $.evolve({
          picker: { ...picker, view: { ...picker.view, load: { _tag: 'Failed', reason } } },
        })
      : $.model;
  }),
  ChoseSourceFile: EditorDef.update('ChoseSourceFile', ($, { path }) => {
    const picker = $.model.picker;
    if (picker === null) return $.model;
    const index = rowsOf(picker, $.model.recent).findIndex(
      (row) => row._tag === 'File' && row.path === path,
    );
    const [model, commands] = choosing($.model, picker, index);
    return $.set(model).run(...commands);
  }),
  // A design file read opens as a file from the disk opens, by the same checks, with the same notification, in one step of the history, and leaves the start screen; the picker closes, and the repository is the most recent. A file that holds no design the editor could have made leaves the picker open.
  SucceededReadSource: EditorDef.update(
    'SucceededReadSource',
    ($, { provider, repository, path, text }) => {
      const name = nameOf(path);
      return Result.match(designOf(text, isExpert($.model)), {
        onSuccess: (design) =>
          $.evolve({
            ...opened($.model, name, design, { provider, repository }),
            picker: null,
            recent: (recent) => [
              { provider, repository },
              ...recent.filter(
                (origin) => origin.provider !== provider || origin.repository !== repository,
              ),
            ],
          }),
        onFailure: (reason) => $.evolve(refused($.model, name, reason)),
      });
    },
  ),
  FailedReadSource: EditorDef.update('FailedReadSource', ($, { path, reason }) =>
    $.evolve(refused($.model, nameOf(path), reason)),
  ),
  UpdatedPickerQuery: EditorDef.update('UpdatedPickerQuery', ($, { query }) =>
    $.model.picker === null
      ? $.model
      : $.evolve({ picker: { ...$.model.picker, query, active: 0 } }),
  ),
  // The arrows move through the rows, going no further than the first and the last, Home and End go to them, and Enter chooses the row the keyboard is on.
  PressedPickerKey: EditorDef.update('PressedPickerKey', ($, { key }) => {
    const picker = $.model.picker;
    if (picker === null) return $.model;
    const count = rowsOf(picker, $.model.recent).length;
    if (key === 'Enter') {
      const [model, commands] = choosing($.model, picker, picker.active);
      return $.set(model).run(...commands);
    }
    const active =
      key === 'Home'
        ? 0
        : key === 'End'
          ? count - 1
          : picker.active + (key === 'ArrowDown' ? 1 : -1);
    return $.evolve({
      picker: { ...picker, active: Math.max(Math.min(active, count - 1), 0) },
    });
  }),
  PressedPickerBack: EditorDef.update('PressedPickerBack', ($) =>
    $.model.picker === null
      ? $.model
      : $.evolve({ picker: back($.model.picker, $.model) }).run(
          HtmlCommand.Focus.make({ ref: pickerSearch }).pipe(Command.asNoop),
        ),
  ),
  // Escape goes back one level, from the design files to the repositories, and over the repositories closes the picker.
  PressedPickerEscape: EditorDef.update('PressedPickerEscape', ($) =>
    $.model.picker === null
      ? $.model
      : $.model.picker.view._tag === 'Files'
        ? $.evolve({ picker: back($.model.picker, $.model) })
        : $.evolve({ picker: null }),
  ),
  // Retry asks again for what failed: the repositories, or the design files of the branch.
  RetriedPicker: EditorDef.update('RetriedPicker', ($) => {
    const picker = $.model.picker;
    if (picker === null) return $.model;
    return picker.view._tag === 'Repositories'
      ? $.evolve({
          picker: { ...picker, view: { _tag: 'Repositories', load: { _tag: 'Loading' } } },
        }).run(ListRepositories.make({ provider: picker.provider }))
      : $.evolve({
          picker: { ...picker, view: { ...picker.view, load: { _tag: 'Loading' } } },
        }).run(
          ListFiles.make({
            provider: picker.provider,
            repository: Repositories.fullNameOf(picker.view.repository),
            branch: picker.view.branch,
          }),
        );
  }),
  ClosedPicker: EditorDef.update('ClosedPicker', ($) => $.evolve({ picker: null })),
};

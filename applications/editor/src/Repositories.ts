import { Context, Data, Duration, Effect, Layer, Schema } from 'effect';

import * as Examples from '#src/Examples';

/** A schema of a provider of repositories a design is opened from. */
export const Provider = Schema.Literals(['github', 'gitlab']);

/** A provider of repositories a design is opened from. */
export type Provider = typeof Provider.Type;

/** The providers in the order the sources show them, each with its name. */
export const providers: ReadonlyArray<{ readonly provider: Provider; readonly title: string }> = [
  { provider: 'github', title: 'GitHub' },
  { provider: 'gitlab', title: 'GitLab' },
];

/** The name of a provider. */
export const titleOf = (provider: Provider): string =>
  providers.find((entry) => entry.provider === provider)?.title ?? provider;

/** A schema of a repository of a provider: its owner, its name, when it last changed, as an ISO 8601 instant, and its default branch. */
export const Repository = Schema.Struct({
  owner: Schema.String,
  name: Schema.String,
  changed: Schema.String,
  branch: Schema.String,
});

/** A repository of a provider. */
export type Repository = typeof Repository.Type;

/** The name a repository goes by, its owner and its name, as `falkara/workspace`. */
export const fullNameOf = (repository: Pick<Repository, 'owner' | 'name'>): string =>
  `${repository.owner}/${repository.name}`;

/** Whether a path of a repository is of a file the editor opens: a design file, `*.design.json`, or a diagram of signals, `*.wiring.json`. */
export const isDesignPath = (path: string): boolean =>
  path.endsWith('.design.json') || path.endsWith('.wiring.json');

/** The failure of a connection the person did not make: they closed the window of the provider, or refused. */
export class ConnectionRefused extends Data.TaggedError('ConnectionRefused') {}

/** The failure of a request to a provider, with what failed, said for a person. */
export class SourceFailed extends Data.TaggedError('SourceFailed')<{
  readonly reason: string;
}> {}

/** The repositories of the mock, every one of them the account `falkara`'s: the workspace, whose designs are the examples of the editor beside files of other kinds; notes with no design file; and an archive that cannot be read. */
const mockRepositories: ReadonlyArray<Repository> = [
  { owner: 'falkara', name: 'workspace', changed: '2026-12-04T09:12:00Z', branch: 'main' },
  { owner: 'falkara', name: 'notes', changed: '2026-11-28T17:40:00Z', branch: 'main' },
  { owner: 'falkara', name: 'archive', changed: '2026-06-02T08:05:00Z', branch: 'main' },
];

/** The folder of the designs of the workspace of the mock. */
const designs = 'applications/editor/designs';

/**
 * Providers mocked for the development server and the tests: both offered, each connecting to the account `falkara` after a delay, as its sign-in would, and holding the repositories of `mockRepositories`, the files of the workspace the examples of the editor, in two branches. Every answer comes after the delay.
 *
 * @param delay How long every answer takes.
 */
const mock = (delay: Duration.Duration) => {
  const after = <A, E>(effect: Effect.Effect<A, E>) => Effect.andThen(Effect.sleep(delay), effect);
  const failed = (reason: string) => Effect.fail(new SourceFailed({ reason }));
  return {
    offered: providers.map(({ provider }) => provider),
    connect: () => after(Effect.succeed('falkara')),
    disconnect: () => Effect.void,
    repositories: () => after(Effect.succeed(mockRepositories)),
    branches: (_: Provider, repository: string) =>
      after(
        repository === 'falkara/workspace'
          ? Effect.succeed(['main', 'theory'])
          : Effect.succeed(['main']),
      ),
    files: (_: Provider, repository: string) =>
      after(
        repository === 'falkara/workspace'
          ? Effect.succeed([
              'README.md',
              'package.json',
              ...Examples.examples.map(({ name }) => `${designs}/${name}`),
              `${designs}/Twice.wiring.ts`,
            ])
          : repository === 'falkara/notes'
            ? Effect.succeed(['README.md', 'ideas.md'])
            : failed(`The files of ${repository} could not be listed.`),
      ),
    read: (_: Provider, repository: string, __: string, path: string) =>
      after(
        repository === 'falkara/workspace'
          ? Effect.fromOption(Examples.named(path.slice(designs.length + 1))).pipe(
              Effect.map(({ text }) => text),
              Effect.mapError(() => new SourceFailed({ reason: `${path} could not be read.` })),
            )
          : failed(`${path} could not be read.`),
      ),
  };
};

/**
 * The repositories of the providers a design is opened from, as the person is connected to them: which providers it offers, connecting to one by its own sign-in in a window of its own, for reading the repositories the person chooses alone, and disconnecting; and, once connected, the repositories, the branches of one, its files, and the text of one. A provider it does not offer is never shown, so that no control is without effect.
 */
export class Repositories extends Context.Service<
  Repositories,
  {
    /** The providers offered. */
    readonly offered: ReadonlyArray<Provider>;
    /** Connects to a provider by its sign-in, giving the name of the account, or the refusal where the person closed the window or refused. */
    readonly connect: (provider: Provider) => Effect.Effect<string, ConnectionRefused>;
    /** Ends the connection to a provider. */
    readonly disconnect: (provider: Provider) => Effect.Effect<void>;
    /** The repositories the person chose to share. */
    readonly repositories: (
      provider: Provider,
    ) => Effect.Effect<ReadonlyArray<Repository>, SourceFailed>;
    /** The branches of a repository, by its full name. */
    readonly branches: (
      provider: Provider,
      repository: string,
    ) => Effect.Effect<ReadonlyArray<string>, SourceFailed>;
    /** The paths of every file of a branch of a repository. */
    readonly files: (
      provider: Provider,
      repository: string,
      branch: string,
    ) => Effect.Effect<ReadonlyArray<string>, SourceFailed>;
    /** The text of a file of a branch of a repository. */
    readonly read: (
      provider: Provider,
      repository: string,
      branch: string,
      path: string,
    ) => Effect.Effect<string, SourceFailed>;
  }
>()('editor/Repositories') {
  /** No provider, as the deployed editor has until one is registered with each provider: the sources show the file alone. */
  static readonly layerNone = Layer.succeed(Repositories)(
    Repositories.of({
      offered: [],
      connect: () => Effect.fail(new ConnectionRefused()),
      disconnect: () => Effect.void,
      repositories: () => Effect.fail(new SourceFailed({ reason: 'No provider is offered.' })),
      branches: () => Effect.fail(new SourceFailed({ reason: 'No provider is offered.' })),
      files: () => Effect.fail(new SourceFailed({ reason: 'No provider is offered.' })),
      read: () => Effect.fail(new SourceFailed({ reason: 'No provider is offered.' })),
    }),
  );

  /** The providers as the development server mocks them, with no sign-in and no request: `mock`, after the delays a provider takes. */
  static readonly layerMock = Layer.succeed(Repositories)(
    Repositories.of(mock(Duration.millis(700))),
  );

  /** The providers as a test gives them: `mock` with no delay. */
  static readonly layerTest = Layer.succeed(Repositories)(Repositories.of(mock(Duration.zero)));
}

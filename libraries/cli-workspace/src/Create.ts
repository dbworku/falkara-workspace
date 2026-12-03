import { Ask, Consent, Files, Tracing, Ui } from '@falkara/cli-core';
import { Context, Effect, Layer, Option } from 'effect';
import { Flag, Prompt, TerminalCapabilities } from 'effect/cli';

import {
  asPromptValidator,
  suggestName,
  toDirectory,
  validateDirectory,
  validateName,
  validatedBy,
} from '#src/Naming';
import * as Package from '#src/Package';
import * as Template from '#src/Template';

const name = Flag.String('name').pipe(
  Flag.withAlias('n'),
  Flag.withDescription('Name of the workspace.'),
  validatedBy('name', validateName),
  Flag.optional,
);

const directory = Flag.String('directory').pipe(
  Flag.withAlias('d'),
  Flag.withDescription(
    'Directory to scaffold the workspace into; defaults to one named after the workspace.',
  ),
  validatedBy('directory', validateDirectory),
  Flag.optional,
);

const kind = Flag.Literals('kind', Package.kinds).pipe(
  Flag.withDescription(
    'How the project ships: a library other packages import, an application npm installs as a command, or a private project.',
  ),
  Flag.optional,
);

// `optional` on a boolean flag yields three states: absent (`None`, so ask), `--install` (`Some(true)`) and `--no-install` (`Some(false)`).
const install = Flag.Boolean('install').pipe(
  Flag.withDescription('Install dependencies after scaffolding; --no-install to skip.'),
  Flag.optional,
);

// Not an answer to be prompted for, and so not part of `Answers`: it says what to do with the answers rather than supplying one. A run that asked "did you mean it?" would defeat the point of a flag that exists to be deliberate.
const force = Flag.Boolean('force').pipe(
  Flag.withAlias('f'),
  Flag.withDescription('Replace files that are already there.'),
  Flag.withDefault(false),
);

const dryRun = Flag.Boolean('dry-run').pipe(
  Flag.withDescription('Show what would be written, and write none of it.'),
  Flag.withDefault(false),
);

// What the invocation said, before anything has been asked. Named rather than inferred so that `resolveAnswers` can be written and read as a function of it, instead of as a closure over whatever `Command.make` happened to hand the handler.
interface Inputs {
  readonly name: Option.Option<string>;
  readonly directory: Option.Option<string>;
  readonly kind: Option.Option<Package.Kind>;
  readonly install: Option.Option<boolean>;
  readonly force: boolean;
  readonly dryRun: boolean;
}

// What the run will actually do, with every question settled.
interface Answers {
  readonly name: string;
  readonly directory: string;
  readonly kind: Package.Kind;
  readonly install: boolean;
}

// Settles every question the scaffolding needs answered. Separate from `execute` because the two fail for unrelated reasons and are interesting to a reader at different times: this half is where the flags, the defaults and the prompts are reconciled and where a run can turn out to be under-specified, and it does nothing to the filesystem while deciding.
const resolveAnswers = Effect.fnUntraced(function* (inputs: Inputs) {
  const suggestedName = yield* suggestName;
  const name = yield* Ask.asking({
    label: 'name',
    flag: inputs.name,
    prompt: Prompt.String({
      message: 'How do you call it?',
      default: suggestedName,
      validate: asPromptValidator(validateName),
    }),
  });

  // Follows from the name rather than being asked: the run announces where it writes before it writes, and `--directory` is there for the rare run that wants it elsewhere.
  const directory = Option.getOrElse(inputs.directory, () => toDirectory(name));

  const kind = yield* Ask.asking({
    label: 'kind',
    flag: inputs.kind,
    prompt: Prompt.Select({
      message: 'How does it ship?',
      choices: [
        { title: 'Library', value: 'library', description: 'Other packages import it.' },
        {
          title: 'Application',
          value: 'application',
          description: 'npm installs it as a command.',
        },
        { title: 'Private', value: 'private', description: 'It is never published.' },
      ] as const,
    }),
  });

  const install = yield* Ask.asking({
    label: 'install',
    flag: inputs.install,
    prompt: Prompt.Confirm({ message: 'Install dependencies?', initial: true }),
  });

  return { name, directory, kind, install } satisfies Answers;
});

// Describes the run on the current span. Only the shape of it: whether dependencies were installed, whether a person could have been asked, which tells a terminal session from CI, scripts and agents. The name and directory the user chose are theirs and are deliberately absent. What machine it ran on is added by the `Tracing.operation` this command is wrapped in.
const annotate = (answers: Answers, inputs: Inputs) =>
  Effect.flatMap(TerminalCapabilities.TerminalCapabilities, ({ canPrompt }) =>
    Effect.annotateCurrentSpan({
      'falkara.kind': answers.kind,
      'falkara.install': answers.install,
      'falkara.interactive': canPrompt,
      'falkara.dry_run': inputs.dryRun,
      'falkara.force': inputs.force,
    }),
  );

// What to do with the answers, as opposed to what the answers are.
interface Handling {
  readonly force: boolean;
  readonly dryRun: boolean;
}

// Does the work the answers describe. Separate from `resolveAnswers` because this is the half that touches the disk: it takes a settled `Answers` and asks nothing, which is what makes it runnable from a test without a terminal anywhere in sight.
// The plan is built before the branch, so `--dry-run` and a real run survey the same set of files. A preview that reported what a run would do, rather than what this run is about to do, would be worth nothing.
// Measured under a span of its own, so that the duration on record is this and not the consent notice and however long someone took over the prompts.
const execute = Effect.fnUntraced(function* (answers: Answers, handling: Handling) {
  const ui = yield* Ui.Ui;

  const files = (yield* Template.forWorkspace({ name: answers.name, kind: answers.kind })).map(
    (file): Files.File => (handling.force ? { ...file, onConflict: 'overwrite' } : file),
  );

  // Dies rather than fails: a template naming a path outside its own root, or two naming the same one, is a bug in Falkara. Threading it through the error channel would ask every caller to handle something no user can act on.
  const plan = yield* Effect.orDie(Files.plan(answers.directory, files));

  if (handling.dryRun) {
    yield* Files.preview(yield* Files.survey(plan));
    return;
  }

  yield* ui.step(`Creating ${answers.name} in ${answers.directory}`, Files.apply(plan));

  if (answers.install) {
    // Logged rather than drawn as a completed step, because a tick against work that did not happen is worse than no step at all.
    yield* Effect.logWarning('Installing dependencies is not implemented yet, and was skipped.');
  }
}, Tracing.measured('workspace.create.scaffold'));

/**
 * Where the telemetry question sits among the others, and what the user types
 * to revisit the answer.
 *
 * `first` puts it before anything is asked about the workspace, `last` after
 * every other question and before any file is written. Either way the answer
 * covers the next run and never this one, because the tracer was chosen before
 * the command began.
 *
 * A service rather than a parameter, and one without a default: each mounting
 * provides it with `Command.provide`, and a tree that never decided does not
 * compile.
 */
export class Consenting extends Context.Service<
  Consenting,
  {
    readonly ask: 'first' | 'last';
    /**
     * Absent in a binary a user cannot invoke by name, where the notice names
     * the decision file alone.
     */
    readonly settings?: string | undefined;
  }
>()('@falkara/cli-workspace/Create/Consenting') {}

/**
 * Fixes where the telemetry question sits, for a binary mounting the scaffolder.
 *
 * @param options Where the question sits, and what revisits the answer.
 */
export const consenting = (options: Consenting['Service']): Layer.Layer<Consenting> =>
  Layer.succeed(Consenting)(options);

/**
 * Settles every answer and writes the project.
 *
 * Says nothing about the tool it belongs to: a binary that wants to announce
 * itself attaches that to its own mounting, because `falkara` and
 * `create-workspace` do not agree on whether there is anything to announce.
 *
 * @param inputs What the invocation said.
 */
export const handler = Effect.fnUntraced(
  function* (inputs: Inputs) {
    const ui = yield* Ui.Ui;
    const consenting = yield* Consenting;

    // Where a mounting asked for `first`, this is the first thing the run says: the decision is settled before a single question about the workspace.
    if (consenting.ask === 'first') {
      yield* Consent.ensureAsked(consenting.settings);
    }

    const answers = yield* resolveAnswers(inputs);

    // Last of the questions and before the first write, so a run that answers it has still answered nothing about the workspace it is about to create.
    if (consenting.ask === 'last') {
      yield* Consent.ensureAsked(consenting.settings);
    }

    yield* annotate(answers, inputs);

    yield* ui.blank;
    yield* execute(answers, { force: inputs.force, dryRun: inputs.dryRun });
    yield* ui.blank;
    yield* ui.line(
      inputs.dryRun
        ? [Ui.strong('  Nothing written.'), Ui.subtle(' Re-run without --dry-run to create it.')]
        : [Ui.strong('  Ready.'), Ui.subtle(` cd ${answers.directory}`)],
    );
    yield* ui.blank;
  },
  // The span is applied here rather than by `Effect.fn`, because a span that sees a failure exports its message and stack trace, and both are full of paths that must never leave the machine.
  Tracing.operation('workspace.create'),
);

/**
 * Every flag the scaffolder accepts.
 *
 * Exported for the binaries that put a name to them: the name a command
 * answers to differs by binary, and a flag set does not.
 */
export const flags = { name, directory, kind, install, force, dryRun };

/**
 * What the command says it is for, wherever it is mounted.
 */
export const description = 'Scaffold a new Falkara Workspace project.';

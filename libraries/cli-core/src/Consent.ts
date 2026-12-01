import { Data, DateTime, Effect, FileSystem, Option, Path, PlatformError, Schema } from 'effect';
import { Prompt, TerminalCapabilities } from 'effect/cli';
import { SecureRandom } from 'effect/crypto';
import { UserDirectories } from 'effect/persistence';

import * as Ui from '#src/Ui';

/**
 * Where to read the full account of what is collected. Shown in the prompt, so
 * consent is informed rather than merely obtained.
 */
export const privacyPolicy = 'https://falkara.com/privacy';

// `installId` tells installations apart, so one user running the CLI ten times is not ten users. A random v4 UUID, because v7 would encode the install time, which an anonymous counter has no need to say.
// `decidedAt` is an instant the schema encodes both ways, so an unparseable timestamp is rejected on read rather than printed back as though it meant something.
const Decision = Schema.Struct({
  granted: Schema.Boolean,
  decidedAt: Schema.DateTimeUtcFromString,
  installId: Schema.String,
});

/**
 * A decision the user made about telemetry, once.
 */
export type Decision = typeof Decision.Type;

// Indented, because this is a file a user is invited to open.
const DecisionFromJson = Schema.fromJsonString(Decision, { space: 2 });

const decodeDecision = Schema.decodeEffect(DecisionFromJson);
const encodeDecision = Schema.encodeEffect(DecisionFromJson);

// Named once for the product rather than per binary: consent is given to Falkara, so every binary reads the same answer.
const appName = 'falkara';

const fileName = 'telemetry.json';

/**
 * Where the decision is kept, and the directory it lives in.
 */
export const decisionFile = Effect.gen(function* () {
  const path = yield* Path.Path;
  const directories = yield* UserDirectories.UserDirectories;
  const directory = yield* directories.config(appName);
  return { directory, file: path.join(directory, fileName) };
});

const isMissing = (error: PlatformError.PlatformError) => error.reason._tag === 'NotFound';

// A missing file is the ordinary first run, so it reads as `None`. Anything else fails: treating a damaged decision as "never asked" would re-ask someone who already answered.
// Read and catch rather than `exists` then read, which races and costs a syscall on every run.
const stored: Effect.Effect<
  Option.Option<Decision>,
  PlatformError.PlatformError | Schema.SchemaError,
  FileSystem.FileSystem | Path.Path | UserDirectories.UserDirectories
> = Effect.gen(function* () {
  const fileSystem = yield* FileSystem.FileSystem;
  const { file } = yield* decisionFile;

  const contents = yield* fileSystem.readFileString(file).pipe(
    Effect.asSome,
    Effect.catchIf(isMissing, () => Effect.succeedNone),
  );

  if (Option.isNone(contents)) {
    return Option.none();
  }

  return Option.some(yield* decodeDecision(contents.value));
});

/**
 * What the file turned out to say.
 *
 * Three states, because a decision that cannot be read is neither one that
 * says no nor one never made, and every caller has a different right answer
 * for each.
 */
export type Recorded = Data.TaggedEnum<{
  Absent: {};
  Present: { readonly decision: Decision };
  Unreadable: {};
}>;

/**
 * Constructors and matching for {@link Recorded}.
 */
export const Recorded = Data.taggedEnum<Recorded>();

/**
 * The decision on disk, with every way of failing to read it folded into the
 * answer: whether usage data may be sent is not something any command is
 * entitled to fail over.
 */
export const recorded: Effect.Effect<
  Recorded,
  never,
  FileSystem.FileSystem | Path.Path | UserDirectories.UserDirectories
> = stored.pipe(
  Effect.map(
    Option.match({
      onNone: () => Recorded.Absent(),
      onSome: (decision) => Recorded.Present({ decision }),
    }),
  ),
  Effect.catchCause(() => Effect.succeed(Recorded.Unreadable())),
);

// Written beside the target and renamed over it, so a run cut short leaves the old decision or the new one and never half of either. A torn file would not degrade to re-asking: `stored` refuses to guess at it, so every later run would be wedged until someone deleted it.
const persist = (decision: Decision) =>
  Effect.gen(function* () {
    const fileSystem = yield* FileSystem.FileSystem;
    const secureRandom = yield* SecureRandom.SecureRandom;
    const { directory, file } = yield* decisionFile;

    const encoded = yield* encodeDecision(decision);
    const temporary = `${file}.${yield* secureRandom.uuidV4()}.tmp`;

    yield* fileSystem.makeDirectory(directory, { recursive: true });
    yield* fileSystem.writeFileString(temporary, `${encoded}\n`).pipe(
      Effect.andThen(fileSystem.rename(temporary, file)),
      // A failure to clean up is not worth reporting over whatever actually went wrong.
      Effect.onError(() => Effect.ignore(fileSystem.remove(temporary, { force: true }))),
    );
  });

/**
 * What is collected and what never is, stated in full.
 *
 * Shared by the prompt that asks and the command that explains, so a reader
 * who consented months ago sees the wording they agreed to. Every claim is
 * enforced by construction: only an error's tag is recorded, so no free text
 * exists for a path or a workspace name to travel in.
 */
export const collected: ReadonlyArray<Ui.Line> = [
  [Ui.plain('    Sent      which command ran, whether it succeeded, how long it took,')],
  [Ui.plain('              the kind of error when it fails, which options you picked')],
  [Ui.plain('              from a fixed list of choices, and the Falkara, Node and')],
  [Ui.plain('              operating system versions.')],
  [Ui.plain('    Never     file contents, file paths, workspace names, or anything you')],
  [Ui.plain('              type. Error messages are not sent, only the kind of error.')],
];

// The way back out is the file, and the command only where there is one to name: a binary run straight from a registry is not on the user's path, so its name is not something they can type.
const notice = (file: string, settings: string | undefined): ReadonlyArray<Ui.Line> => [
  [Ui.plain('  Falkara can send anonymous usage data to help us find what breaks.')],
  [],
  ...collected,
  [],
  [
    Ui.plain(
      settings === undefined
        ? `  Change this any time by deleting ${file}.`
        : `  Change this any time with \`${settings}\`, or by deleting ${file}.`,
    ),
  ],
  [Ui.plain(`  Details: ${privacyPolicy}`)],
  [],
];

/**
 * Records a decision, keeping the installation's identity across changes of
 * mind so that toggling telemetry twice does not read as two installations.
 *
 * An unreadable file is replaced rather than repaired: this only runs when the
 * user has just said what they want, and refusing would leave them a setting
 * they cannot change without finding the file themselves.
 *
 * @param granted Whether usage data may be sent from now on.
 */
export const decide = (granted: boolean) =>
  Effect.gen(function* () {
    const existing = yield* recorded;
    const secureRandom = yield* SecureRandom.SecureRandom;
    const decidedAt = yield* DateTime.now;

    const installId =
      existing._tag === 'Present' ? existing.decision.installId : yield* secureRandom.uuidV4();

    const decision: Decision = { granted, decidedAt, installId };

    yield* persist(decision);
    return decision;
  });

// Defaults to declining: consent that comes from someone hitting return is not consent.
const ask = Effect.gen(function* () {
  const granted = yield* Prompt.Confirm({
    message: 'Send anonymous usage data?',
    initial: false,
  });

  yield* decide(granted);
});

/**
 * Ensures the question has been put to the user.
 *
 * Asked once, and only where someone can answer: a pipe or a CI job records
 * nothing, so the question survives until it reaches a terminal. A refusal the
 * user never gave would be worse than not asking. An unreadable file is left
 * alone, because re-asking could overwrite a real answer over a transient
 * error, and failing would let telemetry stop someone from working.
 *
 * Consent given here covers the next run: this run's tracer was chosen before
 * it started.
 *
 * @param settings What the user types to revisit the decision, where the
 * binary doing the asking is one they can invoke by name.
 */
export const ensureAsked = (settings?: string) =>
  Effect.gen(function* () {
    const existing = yield* recorded;
    if (existing._tag !== 'Absent') {
      return;
    }

    const { canPrompt } = yield* TerminalCapabilities.TerminalCapabilities;
    if (!canPrompt) {
      return;
    }

    const ui = yield* Ui.Ui;
    // The read above already resolved this path, so it cannot fail here.
    const { file } = yield* Effect.orDie(decisionFile);

    // Drawn rather than logged: this is copy to read before answering, not a diagnostic a log level may filter away.
    yield* Effect.forEach(notice(file, settings), (line) => ui.line(line), { discard: true });
    yield* ask;
  });

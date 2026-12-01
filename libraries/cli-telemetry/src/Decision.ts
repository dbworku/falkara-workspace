import { Consent, Ui } from '@falkara/cli-core';
import { DateTime, Effect } from 'effect';

const draw = (lines: ReadonlyArray<Ui.Line>) =>
  Effect.flatMap(Ui.Ui, (ui) => Effect.forEach(lines, (line) => ui.line(line), { discard: true }));

const says = (text: string): Ui.Line => [Ui.plain(text)];

/**
 * Reports the current setting, and where it is recorded.
 *
 * "Not answered yet" is a distinct state from "declined", and is reported as
 * such: a CI run that was never asked has not refused anything.
 */
export const report = Effect.gen(function* () {
  const existing = yield* Consent.recorded;
  const { file } = yield* Consent.decisionFile;

  return yield* draw([
    [],
    ...Consent.Recorded.$match(existing, {
      Absent: () => [
        says('  Telemetry: not answered yet.'),
        says('  You will be asked the next time you run this in a terminal.'),
      ],
      Present: ({ decision }) => [
        says(
          `  Telemetry: ${decision.granted ? 'enabled' : 'disabled'}` +
            ` since ${DateTime.formatIso(decision.decidedAt)}.`,
        ),
        says(`  Recorded in ${file}`),
      ],
      // Said plainly and with the way out, rather than raised: here the file itself is the subject, so a reader wants to know what to do about it, not where the parse gave up.
      Unreadable: () => [
        says('  Telemetry: nothing usable recorded.'),
        says(`  ${file} could not be read.`),
        says('  Nothing is being sent. Run `enable` or `disable` to record it afresh.'),
      ],
    }),
    [],
  ]);
});

// A file that cannot be read may well hold an identifier, so saying none exists would be a guess.
const identity = Consent.Recorded.$match({
  Present: ({ decision }) => `  Reports are attributed to installation ${decision.installId}.`,
  Absent: () => '  No installation identifier exists yet; one is created when you decide.',
  Unreadable: () => '  An installation identifier may exist, but the file could not be read.',
});

/**
 * Sets out what leaves this machine, and under what identifier.
 *
 * The categories are the lines the consent prompt shows, so what someone reads
 * here is what they agreed to.
 */
export const explain = Effect.gen(function* () {
  const recorded = yield* Consent.recorded;

  return yield* draw([
    [],
    ...Consent.collected,
    [],
    says(identity(recorded)),
    says(`  Details: ${Consent.privacyPolicy}`),
    [],
  ]);
});

/**
 * Records the decision and says what it now is.
 *
 * @param granted Whether usage data may be sent from now on.
 */
export const acknowledge = (granted: boolean) =>
  Effect.andThen(
    Consent.decide(granted),
    draw([
      [],
      says(`  Telemetry ${granted ? 'enabled' : 'disabled'}. Details: ${Consent.privacyPolicy}`),
      [],
    ]),
  );

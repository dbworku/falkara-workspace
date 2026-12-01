import { Effect, Option, Schema, Terminal } from 'effect';
import { CliError, Prompt, TerminalCapabilities } from 'effect/cli';

/**
 * A run that cannot proceed because an answer is missing and cannot be asked
 * for.
 *
 * A domain error rather than the CLI framework's `UserError`: the library knows
 * *which* answer is missing, which is the useful part. Keeping it tagged also
 * makes the condition reachable in tests without matching on prose.
 */
export class UnderSpecified extends Schema.TaggedError<
  UnderSpecified,
  { readonly brand: unique symbol }
>('@falkara/cli-core/Ask/UnderSpecified')('UnderSpecified', {
  /**
   * The answer that could be neither derived nor asked for.
   */
  answer: Schema.String,
}) {
  /**
   * What the user has to change, rendered by `Command.run` as a user mistake
   * rather than a crash, with the tag left intact.
   */
  override get [CliError.userMessage](): string {
    return `Cannot ask for ${this.answer}: not a terminal. ` + `Pass --${this.answer} instead.`;
  }
}

/**
 * An answer is taken from its flag, else from a prompt.
 *
 * When neither applies the run is under-specified and cannot be completed:
 * guessing would scaffold something nobody asked for, and prompting into a pipe
 * would hang. Failing with instructions is the only honest outcome.
 *
 * Not a flag's fallback prompt: that asks while the flags are parsed, before
 * the splash and the consent question a command opens with.
 *
 * @see https://github.com/Effect-TS/effect/issues/10043
 *
 * @param options The answer being settled, and every way it may be settled.
 */
export const asking = <A>(options: {
  /**
   * The answer's name, used when reporting that it could not be asked for.
   */
  readonly label: string;
  readonly flag: Option.Option<A>;
  readonly prompt: Prompt.Prompt<A>;
}): Effect.Effect<A, Terminal.QuitError | UnderSpecified, Prompt.Environment> =>
  Option.match(options.flag, {
    onSome: Effect.succeed,
    onNone: () =>
      Effect.gen(function* () {
        // Read rather than passed in: threading the same capability through every call is how one of them ends up disagreeing with the others.
        const { canPrompt } = yield* TerminalCapabilities.TerminalCapabilities;
        if (canPrompt) {
          return yield* options.prompt;
        }
        return yield* new UnderSpecified({ answer: options.label });
      }),
  });

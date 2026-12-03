import { Ui, type Binary } from '@falkara/cli-core';
import { Create } from '@falkara/cli-workspace';
import { Effect, Option, Schema } from 'effect';
import { CliError, Command, Prompt, TerminalCapabilities } from 'effect/cli';

/**
 * A run that cannot ask which product to create, as it has no terminal to ask in.
 */
export class ProductUnnamed extends Schema.TaggedError<
  ProductUnnamed,
  { readonly brand: unique symbol }
>('create-falkara/Surface/ProductUnnamed')('ProductUnnamed', {
  /**
   * The command the product is named after, as it would be typed.
   */
  command: Schema.String,
}) {
  /**
   * What the user has to change, rendered by `Command.run` as a user mistake rather than a crash.
   */
  override get [CliError.userMessage](): string {
    return `Cannot ask which product to create: not a terminal. Run \`${this.command} workspace\` instead.`;
  }
}

/**
 * Every product that `create-falkara` creates, in the order it offers them.
 */
export const products = [
  {
    title: 'Workspace',
    value: 'workspace',
    description: 'A project built on Falkara Workspace.',
  },
] as const;

/**
 * Asks which product to create, or fails where there is no terminal to ask in.
 *
 * @param command The command the product is named after, as it would be typed.
 */
export const ask = Effect.fnUntraced(function* (command: string) {
  const { canPrompt } = yield* TerminalCapabilities.TerminalCapabilities;
  if (!canPrompt) {
    return yield* new ProductUnnamed({ command });
  }
  return yield* Prompt.Select({ message: 'What do you create?', choices: products });
});

// How each product is created where no flag of it was given, every question of the product asked in turn.
const create = {
  workspace: Create.handler({
    name: Option.none(),
    directory: Option.none(),
    kind: Option.none(),
    install: Option.none(),
    force: false,
    dryRun: false,
  }),
};

/**
 * Asks which product to create and creates it.
 *
 * @param command The command the product is named after, as it would be typed.
 */
const choose = (command: string) => Effect.flatMap(ask(command), (product) => create[product]);

/**
 * Everything `npm create falkara` can do, as the root command it is all reached through: alone, it asks which product to create, and every product is a subcommand of its own, `workspace` for Falkara Workspace, which takes the flags of the product.
 *
 * The splash is attached rather than handled, so it runs before the questions, but never for `--help`, `--version` or a flag that did not parse.
 *
 * @param binary Names and describes the root command.
 */
export const tree = (binary: Binary.Manifest) =>
  Command.make(binary.name, {}, () => choose(binary.name)).pipe(
    Command.withDescription(binary.description),
    Command.provideEffectDiscard(Ui.splash(binary.name)),
    Command.provide(Create.consenting({ ask: 'last' })),
    Command.withSubcommands([
      Command.make('workspace', Create.flags, Create.handler).pipe(
        Command.withDescription(Create.description),
        Command.provideEffectDiscard(Ui.splash(`${binary.name} workspace`)),
        Command.provide(Create.consenting({ ask: 'last' })),
      ),
    ]),
  );

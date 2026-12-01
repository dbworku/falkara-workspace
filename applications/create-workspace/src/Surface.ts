import { Ui, type Binary } from '@falkara/cli-core';
import { Create } from '@falkara/cli-workspace';
import { Command } from 'effect/cli';

/**
 * Everything this binary can do, as the root command it is all reached through.
 *
 * Mounts `Create` at the root rather than as a subcommand, because `npm create
 * @falkara/workspace` runs this binary directly and a verb would have to be
 * typed after `--`. Only where it sits differs; the flags and the handler are
 * `Create`'s own, so a scaffold here answers as it does anywhere.
 *
 * The introduction is attached rather than handled, so it runs before the
 * handler and before the questions it asks, but never for `--help`, `--version`
 * or a flag that did not parse — those are answered before a handler is reached
 * at all.
 *
 * @param binary Names and describes the root command.
 */
export const tree = (binary: Binary.Manifest) =>
  Command.make(binary.name, Create.flags, Create.handler).pipe(
    Command.withDescription(binary.description),
    Command.provideEffectDiscard(Ui.splash(binary.name)),
    Command.provide(Create.consenting({ ask: 'last' })),
  );

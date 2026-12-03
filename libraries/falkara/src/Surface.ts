import { Checker, Edit, Export } from '@falkara/cli-design';
import { Layer } from 'effect';
import { Command } from 'effect/cli';

import { program } from '#src/Program';

/**
 * Everything the command `falkara` can do, as the root command it is all reached through: alone, it says what it is and where to find Falkara, `falkara export <design>` exports a diagram of signals as its program, with the kernel of Lean of the build of the checker that the binary ships, and `falkara edit` serves the editor and its checker on this machine with workerd.
 *
 * @param checker Where the build of the checker lies, beside the bundle of the binary.
 * @param selfHosted Where the editor and its checker for workerd lie, beside the bundle of the binary.
 */
export const tree = (checker: Checker.Files, selfHosted: URL) =>
  Command.make('falkara', {}, () => program).pipe(
    Command.withSubcommands([
      Command.make('export', Export.flags, Export.handler).pipe(
        Command.withDescription(Export.description),
        Command.provide(Checker.layer(checker)),
      ),
      Command.make('edit', Edit.flags, Edit.handler).pipe(
        Command.withDescription(Edit.description),
        Command.provide(Layer.succeed(Edit.SelfHosted)({ directory: selfHosted })),
      ),
    ]),
  );

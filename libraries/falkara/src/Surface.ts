import { Checker, Export } from '@falkara/cli-design';
import { Command } from 'effect/cli';

import { program } from '#src/Program';

/**
 * Everything the command `falkara` can do, as the root command it is all reached through: alone, it says what it is and where to find Falkara, and `falkara export <design>` exports a diagram of signals as its program, with the kernel of Lean of the build of the checker that the binary ships.
 *
 * @param checker Where the build of the checker lies, beside the bundle of the binary.
 */
export const tree = (checker: Checker.Files) =>
  Command.make('falkara', {}, () => program).pipe(
    Command.withSubcommands([
      Command.make('export', Export.flags, Export.handler).pipe(
        Command.withDescription(Export.description),
        Command.provide(Checker.layer(checker)),
      ),
    ]),
  );

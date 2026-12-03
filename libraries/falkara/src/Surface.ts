import type { Binary } from '@falkara/cli-core';
import { Checker, Edit, Export } from '@falkara/cli-design';
import { Create } from '@falkara/cli-workspace';
import { Layer } from 'effect';
import { Command } from 'effect/cli';

import { program } from '#src/Program';

/**
 * Everything Falkara Workspace can be asked to do, as the group `falkara workspace` it is reached through, which alone shows its help: `create` scaffolds a new project, `export <design>` exports a diagram of signals as its program, with the kernel of Lean of the build of the checker that the binary ships, and `edit` serves the editor and its checker on this machine with workerd.
 *
 * @param checker Where the build of the checker lies, beside the bundle of the binary.
 * @param selfHosted Where the editor and its checker for workerd lie, beside the bundle of the binary.
 */
const workspace = (checker: Checker.Files, selfHosted: URL) =>
  Command.make('workspace').pipe(
    Command.withDescription('Work on a Falkara Workspace project.'),
    Command.withSubcommands([
      Command.make('create', Create.flags, Create.handler).pipe(
        Command.withDescription(Create.description),
        // The question on telemetry comes before any about the project, as `falkara` asks it once for every product.
        Command.provide(Create.consenting({ ask: 'first' })),
      ),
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

/**
 * Everything the command `falkara` can do, as the root command it is all reached through: alone, it says what it is and where to find Falkara, and every product is a group of its own, `falkara workspace` for Falkara Workspace.
 *
 * @param checker Where the build of the checker lies, beside the bundle of the binary.
 * @param selfHosted Where the editor and its checker for workerd lie, beside the bundle of the binary.
 */
export const tree = (checker: Checker.Files, selfHosted: URL) => (binary: Binary.Manifest) =>
  Command.make(binary.name, {}, () => program).pipe(
    Command.withDescription(binary.description),
    Command.withSubcommands([workspace(checker, selfHosted)]),
  );

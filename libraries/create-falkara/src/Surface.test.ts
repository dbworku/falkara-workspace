import { NodeServices } from '@effect/platform-node';
import { describe, expect, it } from '@effect/vitest';
import { Effect } from 'effect';
import { TerminalCapabilities } from 'effect/cli';

import { ask, ProductUnnamed } from '#src/Surface';

describe('Surface', () => {
  it.effect('names the subcommand of a product where it cannot ask which one to create', () =>
    Effect.gen(function* () {
      const error = yield* Effect.flip(ask('create-falkara'));

      expect(error).toEqual(new ProductUnnamed({ command: 'create-falkara' }));
    }).pipe(
      Effect.provideService(TerminalCapabilities.TerminalCapabilities, {
        canColor: false,
        canAnimate: false,
        canPrompt: false,
      }),
      Effect.provide(NodeServices.layer),
    ),
  );
});

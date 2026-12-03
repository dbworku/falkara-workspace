#!/usr/bin/env node
import { NodeRuntime, NodeServices } from '@effect/platform-node';
import { Effect } from 'effect';
import { Command } from 'effect/cli';

import manifest from '#package.json' with { type: 'json' };
import * as Surface from '#src/Surface';

NodeRuntime.runMain(
  Command.run(
    Surface.tree(
      {
        // The build of the checker, which the pack copies beside the bundle.
        glue: new URL('checker/checker.mjs', import.meta.url),
        module: new URL('checker/checker.wasm', import.meta.url),
        image: new URL('checker/Simulation.export', import.meta.url),
      },
      new URL('self-hosted/', import.meta.url),
    ),
    { version: manifest.version },
  ).pipe(Effect.provide(NodeServices.layer)),
);

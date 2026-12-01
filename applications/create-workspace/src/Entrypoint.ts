#!/usr/bin/env node

import { NodeRuntime } from '@effect/platform-node';
import { Binary } from '@falkara/cli-core';

import PackageManifest from '#package.json' with { type: 'json' };
import * as Surface from '#src/Surface';

NodeRuntime.runMain(Binary.make(Surface.tree, PackageManifest));

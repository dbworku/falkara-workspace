import * as path from 'node:path';

import type { BuildContext } from 'vite-plus/pack';

import { writeNotices } from './generate-notices';

/**
 * Writes the third-party notices every published application ships, once its
 * bundle exists.
 *
 * Mounted as `build:done` rather than chained after `vp pack`, because the
 * notices describe the bundle: they are read out of it. A chain would let a
 * failed or skipped step leave a `dist` that looks complete and ships none.
 */
export const legal = ({ options }: BuildContext): void => {
  const manifest = options.pkg;
  if (manifest === undefined) {
    console.error('vp pack resolved no package.json; cannot write the notices.');
    process.exit(1);
  }

  // The notices are written to the package root, not beside the bundle: that is where npm, GitHub and every license scanner look for them.
  const packageDirectory = path.dirname(manifest.packageJsonPath);

  // Taken from `bin` rather than from the chunk list: the manifest is what a package manager installs, so it is the only entry that cannot disagree with what was published.
  const { bin } = manifest;
  const installed = typeof bin === 'string' ? bin : bin && Object.values(bin)[0];
  if (installed === undefined) {
    console.error('The package.json names no bin; cannot write the notices.');
    process.exit(1);
  }

  writeNotices({
    packageDirectory,
    bundlePath: path.resolve(packageDirectory, installed),
  });
};

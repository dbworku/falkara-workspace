import * as Cloudflare from '@alchemy.run/cloudflare';
import * as Alchemy from 'alchemy';
import { Effect } from 'effect';

export default Alchemy.Stack(
  'FalkaraWorkspace',
  {
    providers: Cloudflare.providers(),
    state: Cloudflare.state(),
    secrets: Alchemy.Secrets.DotEnv(),
  },
  Effect.gen(function* () {
    // The custom domain of the editor, in the zone `falkara.com` of the account, for a deploy alone, as `alchemy dev` serves the editor on its own development server.
    const editorDomain = (yield* Alchemy.ALCHEMY_DEV) ? undefined : 'workspace.falkara.com';

    // The editor is the document `vp build` prerenders and its assets, deployed as they are built. `Website.Vite` would build it with Cloudflare's Vite plugin injected, which takes the `ssr` environment Effect UI prerenders the document in for the entry of a Worker, so the editor is built by its own command instead.
    const editor = yield* Cloudflare.Website.StaticSite('Editor', {
      cwd: 'applications/editor',
      command: 'vp build',
      outdir: 'dist',
      // The build is run again when the editor, the source of the presentation library it imports, or the lockfile changes.
      memo: {
        include: [
          '**/*',
          '../../libraries/presentation/src/**',
          '../../libraries/presentation/package.json',
        ],
        lockfile: true,
      },
      dev: { command: 'vp dev' },
      workersDev: false, // Worker served on no workers.dev URL and no version preview URL by Cloudflare.
      ...(editorDomain === undefined ? {} : { domain: editorDomain }), // Worker served on its custom domain alone, with a certificate of its own from Cloudflare.
      assets: {
        htmlHandling: 'auto-trailing-slash', // Document served at `/` from `index.html` by Cloudflare, which redirects `/index.html` to `/`.
        notFoundHandling: 'none', // Every other path answered with 404 by Cloudflare, as the editor is one document.
        headers: '/*\n  X-Content-Type-Options: nosniff\n', // Every file held to its declared Content-Type by the browser.
      },
    });

    // The checker of designs, the kernel of Lean built for WebAssembly, which answers the editor under `/design/` on its domain. The Worker bundles what `applications/checker/build` holds, which a deploy needs built first: `lake build Checker checker` in `theory`, then `make -C applications/checker/wasm`.
    yield* Cloudflare.Worker('Checker', {
      main: 'applications/checker/src/Worker.ts',
      rules: [{ type: 'Data', globs: ['**/*.export'] }], // Image of the theory uploaded beside the script as a module of data by Cloudflare, which keeps it in memory with the script.
      env: {
        Checker: Cloudflare.DurableObject('Checker'), // Checker held warm between requests by a Durable Object of Cloudflare, backed by SQLite as every new class.
      },
      compatibility: { date: '2026-10-26' }, // Runtime checked against workerd 1.20261026.1, the newest date it supports.
      limits: { cpuMs: 30_000 }, // CPU time of a request held to 30 seconds by Cloudflare on Workers Paid, six times the 5 seconds that checking the image took there at most.
      workersDev: false, // Worker served on no workers.dev URL and no version preview URL by Cloudflare.
      ...(editorDomain === undefined ? {} : { routes: [{ pattern: `${editorDomain}/design/*` }] }), // Paths under `/design/` of the domain of the editor served by the checker, as Cloudflare runs a route ahead of a custom domain.
    });

    return {
      editor: editor.urls,
    };
  }),
);

# Falkara Workspace

## Foundations

**Every package builds on its foundation in full: the theory on Mathlib, the TypeScript on Effect.**

- The theory takes every notion that Mathlib or the standard library of Lean states from there and never declares it again, as the skill `formalize` and rule LEAN-DEC-5 set out. Mathlib is the source of truth of the theory and is cited wherever it states an item, and a textbook supplements it only with the items Mathlib lacks.
- Every package written in TypeScript is built on Effect and serves Effect alone. It takes every notion that Effect provides from Effect, such as `Schema`, `Rational`, `Stream`, `Layer`, and `Context`, and offers no interface for TypeScript without Effect.
- Every form of data that Lean and TypeScript exchange is stated once, in the theory, and written into TypeScript by a program of the theory, never stated again by hand: `theory/Design/Schema.lean` states the design file with the invariants of a design that `theory/Checker/Design/Read.lean` refuses a file by, its diagnostics with the kinds of a refusal, and a value of a parameter, whose schemas of Effect `lake exe design schemas ../applications/editor/src` in `theory` writes into `Design.theory.ts`, `Diagnostics.theory.ts`, and `Value.theory.ts`, as `lake exe palette` writes the palette into `Palette.theory.ts`, and the checks of `theory/TranslatorTest/Design/Schema.lean` hold what Lean reads and writes to the same form.

## TypeScript Configuration

TypeScript 7 checks types and nothing else. Every other job has a tool of its own: Rolldown emits JavaScript and lowers syntax, Oxlint checks rules, Oxfmt formats, and Node.js runs only what it can run as-is. `vp check` type-checks every file against the nearest `tsconfig.json`.

**One rule splits the configuration: the base says how TypeScript checks, each project says where its code runs.**

- `tsconfig.base.json` holds only what is the same everywhere: strictness, the lint-like options switched off because Oxlint checks them, `noEmit`, `target: "esnext"`, `erasableSyntaxOnly`, `verbatimModuleSyntax`, and the Effect language service plugin. Nothing in it describes a runtime.
- Each project's `tsconfig.json` extends the base and describes its environment, and nothing else: `lib` for the built-in API its runtime has, `types` for its host API, `module` for who resolves its imports, `include` for its files, as `["**/*.ts"]`, and `paths` for a library whose examples import its public paths, resolved to its source. A test of provenance, `provenance.test.ts`, reads the files of its package by `import.meta.glob` of Vite, so the config of the tests takes `vite-plus/client` in its `types`.
- Every project runs in Node.js: development on the active LTS line that `devEngines.runtime` names, and the published binaries on every LTS line that `engines.node` names. The applications in `applications/` are bundled by `vp pack` and run as Node.js binaries, together with their Vite configs, save the web applications set out below. The libraries in `libraries/` are bundled into them. `libraries/presentation` is the one exception: a published library for web applications, whose values run at build time and in the browser. `libraries/workspace` is published as well: the configuration of Vite+ that every project of Falkara Workspace loads in its Vite config, the repository included, whose root config imports its source. `libraries/conformance` is neither bundled nor published: a private package of tests alone, which Vitest runs in Node.js and no package imports. `scripts/` holds the `vp pack` build hooks, loaded through the applications' Vite configs. The root `tsconfig.json` covers the root's own files alone, `["*.ts"]`, never another project's, save the source of `libraries/workspace` that its Vite config imports.
- A project whose files run in two environments gets one config per environment, each including only the files that run there, and its `tsconfig.json` only references them: `tsconfig.app.json` for its `src` and `tsconfig.node.json` for its configs. Only the web applications, the Worker and the published libraries need this today.
- A published library, `libraries/presentation`, `libraries/simulation`, and `libraries/workspace` today, ships its `src` alone, so the host API of its tests never reaches the check of what it publishes. Its files run in three environments, so it gets three configs: `tsconfig.app.json` for its `src`, with `lib` as `["es2022"]` and no `types`, or as `["es2024"]` for `libraries/workspace`, whose `src` runs in the Vite config of a project and so in Node.js alone; `tsconfig.node.json` for its Vite config; and `tsconfig.test.json` for its tests, with its examples and their `paths`, which Vitest runs in Node.js, with `types` as `["node", "vite-plus/client"]`. Its Vite config names `tsconfig.app.json` to `pack`, which emits the declarations from it, and `tsconfig.test.json` to the type tests of `test`, as both read `tsconfig.json` otherwise, which holds no file. `libraries/conformance`, a package of tests alone, keeps one config.
- A web application runs in the browser and is built by `vp build`, never packed by `vp pack`; `applications/editor` is the one today. Its files run in three environments, so it gets three configs: `tsconfig.app.json` for its `src`, with `lib` as `["es2022", "dom"]`, `types` for the host API its source reads, such as `vite/client`, and `module: "preserve"`; `tsconfig.node.json` for its configs and the files they load, which run in Node.js as every Vite config does; and `tsconfig.test.json` for its tests, with the programs of the sample designs in `designs/` that their tests run, which Vitest runs in Node.js against the source of the browser, so its `lib` joins the two. Their comments take the same form: `Built-in API checked against the default build target of Vite and the DOM.`
- A Worker runs in workerd and is bundled by Alchemy, with Rolldown, as the stack deploys it, never packed by `vp pack`; `applications/checker` is the one today, a directory without a package, as it ships nothing to npm. Its files run in two environments: `tsconfig.worker.json` for its `src` and the Worker of its test, with `lib` as `["es2025", "webworker"]`, and `tsconfig.node.json` for the runner of its test, which runs in Node.js.

**Decisions behind the values:**

- `lib` matches the runtime, checked rather than assumed: `es2024` for Node.js 22, the oldest LTS line in `engines.node`, and `es2022` for Vite's default build target where code also runs in the browser. TypeScript checks the API; nothing else can, as Rolldown lowers syntax but never adds API.
- `target` stays `esnext` in the base. Syntax is lowered by Rolldown, which bundles everything that ships, and Node.js rejects what it cannot parse. TypeScript does not police syntax.
- `module` is `preserve` wherever a bundler or a loader resolves imports, which is every project today, and `nodenext` only where Node.js resolves them itself.
- `allowImportingTsExtensions` and `.ts` import specifiers belong only to scripts that Node.js runs as-is. Everything bundled imports without an extension, and each package's `#src/*` import maps to `./src/*.ts`.
- Node.js follows its release lines. `devEngines.runtime` names the active LTS line alone, from its first LTS release, so that every developer and every workflow runs the same version, and no package overrides it. `engines.node` in the packages names every LTS line while it is LTS, each from its first LTS release, and Rolldown lowers syntax to the oldest of them. `@types/node`, the `lib` of every Node.js project and the comments that name the version follow that oldest line. When a line enters LTS or reaches its end, move `devEngines.runtime`, `engines.node`, `node-version` in the workflows, `@types/node`, `lib`, and the comments that name the version together.
- Options keep their TypeScript 7 defaults unless a reason is written beside them: `strict`, `types: []`, `moduleResolution` follow from what is set.

**Comments.** Every compiler option that is set carries a one-line comment in one form, stating who takes the job or what the value is checked against, without explaining why: ``Rule checked by Oxlint `eslint/no-unreachable` instead.``, `Rule checked by TypeScript, as Oxlint has no equivalent.`, `Imports resolved by Rolldown instead.`, `Built-in API checked against Node.js 22.`

## Color Schemes

**Every view of a web application is developed and checked in the light and the dark color scheme alike.**

- A web application follows `prefers-color-scheme` until the reader chooses a scheme, which the browser remembers, and its prerendered document is drawn in the chosen scheme from the first paint.
- Every color has a light and a dark value, and every color of text is verified with `Color.verify` of `@falkara/presentation` against every background it is set on, in both schemes, as the build works out the values, so that a scheme that falls short of WCAG 2.2 Contrast (Enhanced) stops the build.
- A view is done when it has been looked at, and its tests pass, in both schemes.

## Infrastructure

**Every Cloudflare resource of the workspace is declared in one Alchemy stack, `alchemy.run.ts` at the root, named `FalkaraWorkspace`.**

- All stacks of the account share one state store, which tells them apart by name alone, so the stack is named after the project. It is to hold the whole platform, so that its Workers, Durable Objects and Containers bind to each other within one stack; today it holds the editor and the checker.
- The editor is the Worker `Editor`, which serves what `vp build` writes to `applications/editor/dist`, the prerendered document and its assets, with no script of its own, on its custom domain alone.
- The checker is the Worker `Checker` with its Durable Object `Checker`, which serves `applications/checker` under `/design/` on the domain of the editor, by a route set for a deploy alone. It bundles what `make -C applications/checker/wasm` builds into `applications/checker/build` from the C that `lake build Checker checker` in `theory` writes, so a deploy runs both first.
- `alchemy` and `@alchemy.run/cloudflare` sit in the root `devDependencies` at one version.
- The stack runs from the root: `vp exec alchemy deploy --stage <stage>` deploys it, and `vp exec alchemy dev` runs it locally, with the editor on its own `vp dev`.
- The editor is served on `workspace.falkara.com`, in the zone `falkara.com` of the account, which the stack names for a deploy alone, as `alchemy dev` serves the editor on its own development server.
- Every pinned setting carries a one-line comment in one form, stating who takes the job: `Every other path answered with 404 by Cloudflare, as the editor is one document.`

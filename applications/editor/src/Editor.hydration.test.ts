// @vitest-environment happy-dom
import { Clipboard } from '@effect/platform-browser';
import { afterEach, describe, expect, it } from '@effect/vitest';
import { Effect, Layer, Option } from 'effect';
import { FetchHttpClient } from 'effect/http';
import { Component } from 'effect/ui';
import { ssr } from 'effect/ui/html/testing';
import { TestHost } from 'effect/ui/testing';

import { Capabilities } from '#src/Capabilities';
import { CheckDesign, ExportProgram } from '#src/CheckUpdate';
import { Editor, EditorNoDeps } from '#src/Editor';
import { CopyDesign } from '#src/FileUpdate';
import * as Palette from '#src/Palette';
import { Repositories } from '#src/Repositories';
import { schemeKey } from '#src/Scheme';
import { sourceLayer } from '#src/SourceUpdate';
import { Stars } from '#src/Stars';
import { localStorage } from '#src/Storage';

describe('prerendering', () => {
  it.effect('renders the three panels of the empty editor ahead of the browser', () =>
    Effect.gen(function* () {
      const rendered = yield* ssr(Editor, {}, { static: true });

      expect(rendered.html).toContain('aria-label="Palette"');
      // The palette that every deployment offers before a checker answers: the plumbing and the boxes the checker of production takes.
      expect(rendered.html).toContain('Delay');
      expect(rendered.html).not.toContain('Mealy machine');
      expect(rendered.html).toContain('aria-label="Canvas"');
      expect(rendered.html).toContain('aria-label="Inspector"');
    }).pipe(Effect.provide(TestHost.layer())),
  );

  it.effect(
    'hydrates what it rendered without a mismatch, the editor, its switch of the mode and of the color scheme, and the fields of the dialog of the package adopting their elements',
    () =>
      Effect.gen(function* () {
        const rendered = yield* ssr(Editor, {}, { static: true });

        expect(rendered.adopted).toStrictEqual([
          '/Editor',
          '/Editor/Field[search]',
          '/Editor/RadioGroup[mode]',
          '/Editor/Session[session]',
          '/Editor/Backdrop[backdrop]',
          '/Editor/RadioGroup[startMode]',
          '/Editor/Scheme[scheme]',
          '/Editor/Field[name]',
          '/Editor/RadioGroup[kind]',
        ]);
      }).pipe(Effect.provide(TestHost.layer())),
  );

  it.effect(
    'renders no color scheme, which no server knows, so that the root keeps what the inline script set',
    () =>
      Effect.gen(function* () {
        const rendered = yield* ssr(Editor, {}, { static: true });

        expect(rendered.html).not.toContain('data-scheme');
        expect(rendered.state['/Editor/Scheme[scheme]']).toStrictEqual({
          chosen: null,
          forgotten: false,
        });
      }).pipe(Effect.provide(TestHost.layer())),
  );
});

describe('color scheme', () => {
  // The key-value store of the browser starts empty in every test and is emptied after it, so that no test reads the choice of another.
  afterEach(() => {
    globalThis.localStorage.clear();
  });

  it.effect.each([
    { stored: 'light', scheme: 'light', label: 'Light' },
    { stored: 'dark', scheme: 'dark', label: 'Dark' },
    { stored: null, scheme: 'system', label: 'System' },
  ])(
    'sets the scheme the browser keeps, $scheme, on the root of the hydrated document and presses its button',
    ({ stored, scheme, label }) =>
      Effect.gen(function* () {
        if (stored !== null) globalThis.localStorage.setItem(schemeKey, stored);

        const rendered = yield* ssr(Editor, {}, { static: true });
        yield* TestHost.settle;

        expect(rendered.document.documentElement.getAttribute('data-scheme')).toBe(scheme);
        expect(
          [
            ...rendered.container.querySelectorAll('[role="menuitemradio"][aria-checked="true"]'),
          ].map((item) => item.textContent),
        ).toStrictEqual([label]);
      }).pipe(Effect.provide(TestHost.layer())),
  );

  it.effect.each([
    { stored: 'light', scheme: 'light' },
    { stored: 'dark', scheme: 'dark' },
  ])(
    'draws no wire whose types do not unify and announces why, in the $scheme scheme',
    ({ stored, scheme }) =>
      Effect.gen(function* () {
        globalThis.localStorage.setItem(schemeKey, stored);
        // The editor beside the development server, whose palette offers every primitive.
        const rendered = yield* ssr(
          EditorNoDeps.pipe(
            Component.provide(
              Layer.mergeAll(
                CheckDesign.layer.pipe(Layer.provide(FetchHttpClient.layer)),
                ExportProgram.layer.pipe(Layer.provide(FetchHttpClient.layer)),
                Capabilities.layerTest(
                  Option.some({ check: true, run: true, expert: true, image: Palette.image }),
                ),
                CopyDesign.layer.pipe(Layer.provide(Clipboard.layer)),
                localStorage,
                sourceLayer.pipe(Layer.provideMerge(Repositories.layerNone)),
                Stars.layerTest([{ count: 1234, kept: true }]),
              ),
            ),
          ),
          {},
          { static: true },
        );
        yield* TestHost.settle;
        // Clicks the first button of the document that a selector or, for a button of the palette, its text names, and lets the editor settle.
        const click = (selector: string, text?: string) =>
          Effect.gen(function* () {
            [...rendered.container.querySelectorAll<HTMLElement>(selector)]
              .find((button) => text === undefined || button.textContent === text)
              ?.click();
            yield* TestHost.settle;
          });

        yield* click('button', 'Mealy machine');
        yield* click('button', 'Behavior');
        yield* click('button', 'Map output');
        yield* click('button[aria-label="Output machine of Mealy machine 1"]');
        yield* click('button[aria-label="Input machine of Behavior 2"]');
        yield* click('button[aria-label="Output behavior of Behavior 2"]');
        yield* click('button[aria-label="Input machine of Map output 3"]');

        expect(rendered.document.documentElement.getAttribute('data-scheme')).toBe(scheme);
        expect(
          rendered.container.querySelector('[aria-label="Canvas"] [role="status"]')?.textContent,
        ).toBe(
          'Refused the wire from behavior of Behavior 2 into machine of Map output 3: the output gives Stream ?box-1.Output, and the input takes MealyMachine ?box-3.Input ?box-3.Output ?box-3.State.',
        );
        // The one wire drawn, its band, as it is seen and as the pointer selects it: the paths of the wires, in their drawing a pixel wide, apart from the glyphs of the boxes.
        expect(
          rendered.container.querySelectorAll('[aria-label="Canvas"] svg[width="1"] path'),
        ).toHaveLength(3);
      }).pipe(Effect.provide(TestHost.layer())),
  );
});

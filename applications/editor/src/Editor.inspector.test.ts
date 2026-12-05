// @vitest-environment happy-dom
import { describe, expect, it } from '@effect/vitest';
import { Effect } from 'effect';
import { ssr } from 'effect/ui/html/testing';
import { TestHost } from 'effect/ui/testing';

import { Editor } from '#src/Editor';
import { inspectorHeightOf } from '#src/InspectorView';

describe('height', () => {
  it('follows the view in sight, never the outline laid out hidden under a selection, rounded up to a whole pixel', () => {
    // A tall outline hidden under the properties of a box, which are shorter.
    expect(
      inspectorHeightOf(64, [
        { shown: false, height: 600 },
        { shown: true, height: 420.25 },
      ]),
    ).toBe(485);
    // The outline in sight, as nothing is selected.
    expect(inspectorHeightOf(64, [{ shown: true, height: 40 }])).toBe(104);
  });

  it.effect(
    'marks the view in sight as the one measured: the properties of a box selected, and not the outline under them',
    () =>
      Effect.gen(function* () {
        const rendered = yield* ssr(Editor, {}, { static: true });
        yield* TestHost.settle;
        const inspector = () => rendered.container.querySelector('aside[aria-label="Inspector"]');
        const shownOf = () =>
          [...(inspector()?.querySelectorAll('[data-inspector-content]') ?? [])].map((content) =>
            content.getAttribute('data-inspector-content'),
          );

        expect(shownOf()).toStrictEqual(['shown']);

        // A box placed from the palette is selected, and its properties come over the outline.
        [...rendered.container.querySelectorAll<HTMLElement>('button')]
          .find((button) => button.textContent === 'Add')
          ?.click();
        yield* TestHost.settle;

        expect(shownOf()).toStrictEqual(['hidden', 'shown']);
        expect(
          inspector()
            ?.querySelector('[data-inspector-content="hidden"]')
            ?.closest('[aria-hidden="true"]'),
        ).not.toBeNull();
        expect(
          inspector()
            ?.querySelector('[data-inspector-content="shown"]')
            ?.closest('[aria-hidden="true"]'),
        ).toBeNull();
      }).pipe(Effect.provide(TestHost.layer())),
  );
});

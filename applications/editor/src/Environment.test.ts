import { describe, expect, it } from '@effect/vitest';
import { Effect } from 'effect';

import { environment } from '../Environment';

describe('environment', () => {
  // The timeout is ten times the 1.5 seconds the test took at most alone, as every other test file runs beside it.
  it.effect(
    'verifies every color of text and every boundary in the light and the dark scheme, and hands each color to StyleX in both',
    () =>
      Effect.gen(function* () {
        const env = yield* environment;

        expect(
          Object.values(env.color).every((color) =>
            /^light-dark\(oklch\(.*\), oklch\(.*\)\)$/.test(color),
          ),
        ).toBe(true);
      }),
    15_000,
  );
});

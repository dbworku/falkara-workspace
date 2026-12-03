import { describe, expect, it } from '@effect/vitest';
import { Effect } from 'effect';

import { greet } from './Entrypoint';

describe('greet', () => {
  it.effect('greets a person by name', () =>
    Effect.gen(function* () {
      expect(yield* greet('Ada')).toBe('Hello, Ada!');
    }),
  );
});

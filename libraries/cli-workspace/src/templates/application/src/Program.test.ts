import { describe, expect, it } from '@effect/vitest';

import { greeting } from './Program';

describe('greeting', () => {
  it('greets a person by name', () => {
    expect(greeting('Ada')).toBe('Hello, Ada!');
  });
});

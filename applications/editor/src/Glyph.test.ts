import { describe, expect, it } from '@effect/vitest';
import { Array, Option } from 'effect';

import * as Glyph from '#src/Glyph';
import * as Palette from '#src/Palette';

describe('ofPrimitive', () => {
  it('gives every primitive of the palette and every box of the plumbing a glyph no other has', () => {
    const offered = [...Palette.primitives, ...Palette.plumbing];

    expect(
      new Set(offered.map((primitive) => JSON.stringify(Glyph.ofPrimitive(primitive)))).size,
    ).toBe(offered.length);
  });

  it('gives primitives with no glyph of their own the glyph of their category', () => {
    const machine = Array.findFirst(
      Palette.primitives,
      (primitive) => Palette.categoryOf(primitive) === 'machines',
    );

    expect(
      Option.map(machine, (found) => [
        Glyph.ofPrimitive({ ...found, name: 'MealyMachine.later' }),
        Glyph.ofPrimitive({ ...found, name: 'MealyMachine.latest' }),
        Glyph.ofPrimitive(found),
      ]).pipe(
        Option.map(([later, latest, own]) => [
          JSON.stringify(later) === JSON.stringify(latest),
          JSON.stringify(later) === JSON.stringify(own),
        ]),
      ),
    ).toStrictEqual(Option.some([true, false]));
  });
});

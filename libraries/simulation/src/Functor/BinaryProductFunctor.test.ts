// Written by the translator from `Falkara.Simulation.Functor.BinaryProductFunctor`, so every change by hand is lost when the translator runs.
import { describe, expect, it } from '@effect/vitest';
import { Equal, Schema } from 'effect';

import * as Functor from '#src/Functor';
import * as BinaryProductFunctor from '#src/Functor/BinaryProductFunctor';

describe('Functor/BinaryProductFunctor', () => {
  /** A schema of the table of a function from three values, its value at each of them. */
  const tableOf = <Value extends Schema.Constraint>(value: Value) =>
    Schema.Tuple([value, value, value]);

  /** The predicate that tells whether the instance preserves identity morphisms. */
  it.prop(
    'BinaryProductFunctor.functor.map_id',
    {
      value: Schema.Struct({
        output: Schema.Literals([0, 1, 2]),
        next: Schema.Literals([0, 1, 2]),
      }),
    },
    ({ value }) => {
      expect(
        Functor.axioms(BinaryProductFunctor.functor<0 | 1 | 2>(), Equal.equals).map_id(value),
      ).toBe(true);
    },
  );

  /** The predicate that tells whether the instance preserves composition. */
  it.prop(
    'BinaryProductFunctor.functor.map_comp',
    {
      f: tableOf(Schema.Literals([0, 1, 2])),
      g: tableOf(Schema.Literals([0, 1, 2])),
      value: Schema.Struct({
        output: Schema.Literals([0, 1, 2]),
        next: Schema.Literals([0, 1, 2]),
      }),
    },
    ({ f, g, value }) => {
      expect(
        Functor.axioms(BinaryProductFunctor.functor<0 | 1 | 2>(), Equal.equals).map_comp(
          (x: 0 | 1 | 2) => f[x],
          (y: 0 | 1 | 2) => g[y],
          value,
        ),
      ).toBe(true);
    },
  );
});

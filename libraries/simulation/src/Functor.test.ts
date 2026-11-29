// Written by the translator from `Falkara.Simulation.Functor`, so every change by hand is lost when the translator runs.
import { describe, expect, it } from '@effect/vitest';
import { Equal, Schema } from 'effect';

import * as Functor from '#src/Functor';
import * as BinaryProductFunctor from '#src/Functor/BinaryProductFunctor';
import * as ExponentFunctor from '#src/Functor/ExponentFunctor';

describe('Functor', () => {
  /** A schema of the table of a function from three values, its value at each of them. */
  const tableOf = <Value extends Schema.Constraint>(value: Value) =>
    Schema.Tuple([value, value, value]);

  /** The predicate that tells whether the instance preserves identity morphisms. */
  it.prop('Functor.id.map_id', { value: Schema.Literals([0, 1, 2]) }, ({ value }) => {
    expect(Functor.axioms(Functor.id(), Equal.equals).map_id(value)).toBe(true);
  });

  /** The predicate that tells whether the instance preserves composition. */
  it.prop(
    'Functor.id.map_comp',
    {
      f: tableOf(Schema.Literals([0, 1, 2])),
      g: tableOf(Schema.Literals([0, 1, 2])),
      value: Schema.Literals([0, 1, 2]),
    },
    ({ f, g, value }) => {
      expect(
        Functor.axioms(Functor.id(), Equal.equals).map_comp(
          (x: 0 | 1 | 2) => f[x],
          (y: 0 | 1 | 2) => g[y],
          value,
        ),
      ).toBe(true);
    },
  );

  /** The predicate that tells whether the instance preserves identity morphisms. */
  it.prop(
    'Functor.comp.map_id',
    {
      value: tableOf(
        Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
      ),
    },
    ({ value }) => {
      expect(
        Functor.axioms(
          Functor.comp(
            BinaryProductFunctor.functor<0 | 1 | 2>(),
            ExponentFunctor.functor<0 | 1 | 2>(),
          ),
          (self, that) =>
            ([0, 1, 2] as const).every((exponent) => Equal.equals(self(exponent), that(exponent))),
        ).map_id((exponent: 0 | 1 | 2) => value[exponent]),
      ).toBe(true);
    },
  );

  /** The predicate that tells whether the instance preserves composition. */
  it.prop(
    'Functor.comp.map_comp',
    {
      f: tableOf(Schema.Literals([0, 1, 2])),
      g: tableOf(Schema.Literals([0, 1, 2])),
      value: tableOf(
        Schema.Struct({ output: Schema.Literals([0, 1, 2]), next: Schema.Literals([0, 1, 2]) }),
      ),
    },
    ({ f, g, value }) => {
      expect(
        Functor.axioms(
          Functor.comp(
            BinaryProductFunctor.functor<0 | 1 | 2>(),
            ExponentFunctor.functor<0 | 1 | 2>(),
          ),
          (self, that) =>
            ([0, 1, 2] as const).every((exponent) => Equal.equals(self(exponent), that(exponent))),
        ).map_comp(
          (x: 0 | 1 | 2) => f[x],
          (y: 0 | 1 | 2) => g[y],
          (exponent: 0 | 1 | 2) => value[exponent],
        ),
      ).toBe(true);
    },
  );

  /** The predicate that tells whether the instance preserves identity morphisms. */
  it.prop('Functor.const.map_id', { value: Schema.Literals([0, 1, 2]) }, ({ value }) => {
    expect(Functor.axioms(Functor.const<0 | 1 | 2>(), Equal.equals).map_id(value)).toBe(true);
  });

  /** The predicate that tells whether the instance preserves composition. */
  it.prop(
    'Functor.const.map_comp',
    {
      f: tableOf(Schema.Literals([0, 1, 2])),
      g: tableOf(Schema.Literals([0, 1, 2])),
      value: Schema.Literals([0, 1, 2]),
    },
    ({ f, g, value }) => {
      expect(
        Functor.axioms(Functor.const<0 | 1 | 2>(), Equal.equals).map_comp(
          (x: 0 | 1 | 2) => f[x],
          (y: 0 | 1 | 2) => g[y],
          value,
        ),
      ).toBe(true);
    },
  );
});

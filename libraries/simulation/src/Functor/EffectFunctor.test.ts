// Written by the translator from `Falkara.Simulation.Functor.EffectFunctor`, so every change by hand is lost when the translator runs.
import { describe, expect, it } from '@effect/vitest';
import { Effect, Equal, Result, Schema } from 'effect';

import * as Functor from '#src/Functor';
import * as EffectFunctor from '#src/Functor/EffectFunctor';

describe('Functor/EffectFunctor', () => {
  /** A schema of the table of a function from three values, its value at each of them. */
  const tableOf = <Value extends Schema.Constraint>(value: Value) =>
    Schema.Tuple([value, value, value]);

  /** The predicate that tells whether the instance preserves identity morphisms. */
  it.prop(
    'EffectFunctor.functor.map_id',
    { value: Schema.Result(Schema.Literals([0, 1, 2]), Schema.Literals([0, 1, 2])) },
    ({ value }) => {
      expect(
        Functor.axioms(EffectFunctor.functor<0 | 1 | 2, never>(), (self, that) =>
          Equal.equals(Effect.runSync(Effect.result(self)), Effect.runSync(Effect.result(that))),
        ).map_id(Result.match(value, { onFailure: Effect.fail, onSuccess: Effect.succeed })),
      ).toBe(true);
    },
  );

  /** The predicate that tells whether the instance preserves composition. */
  it.prop(
    'EffectFunctor.functor.map_comp',
    {
      f: tableOf(Schema.Literals([0, 1, 2])),
      g: tableOf(Schema.Literals([0, 1, 2])),
      value: Schema.Result(Schema.Literals([0, 1, 2]), Schema.Literals([0, 1, 2])),
    },
    ({ f, g, value }) => {
      expect(
        Functor.axioms(EffectFunctor.functor<0 | 1 | 2, never>(), (self, that) =>
          Equal.equals(Effect.runSync(Effect.result(self)), Effect.runSync(Effect.result(that))),
        ).map_comp(
          (x: 0 | 1 | 2) => f[x],
          (y: 0 | 1 | 2) => g[y],
          Result.match(value, { onFailure: Effect.fail, onSuccess: Effect.succeed }),
        ),
      ).toBe(true);
    },
  );
});

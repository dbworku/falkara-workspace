import { describe, expectTypeOf, it } from '@effect/vitest';
import { Coalgebra, EffectFunctor, Functor } from '@falkara/simulation';
import { Effect, Equal, Schema } from 'effect';

describe('EffectFunctor', () => {
  it('gives the coalgebra structure of a coalgebra an effect of the next state', () => {
    const system = Coalgebra.make(EffectFunctor.functor<string, never>())({
      structure: (state: number) =>
        state > 0 ? Effect.succeed(state - 1) : Effect.fail('Exhausted'),
    });

    expectTypeOf(system.structure).returns.toEqualTypeOf<Effect.Effect<number, string>>();
  });

  it.prop(
    'keeps the identity',
    [Schema.Finite, Schema.String, Schema.Boolean],
    ([value, failure, succeeds]) =>
      Functor.axioms(EffectFunctor.functor<string, never>(), (self, that) =>
        Equal.equals(Effect.runSyncExit(self), Effect.runSyncExit(that)),
      ).map_id(succeeds ? Effect.succeed(value) : Effect.fail(failure)),
  );

  it.prop(
    'keeps the composition',
    [Schema.Finite, Schema.String, Schema.Boolean],
    ([value, failure, succeeds]) =>
      Functor.axioms(EffectFunctor.functor<string, never>(), (self, that) =>
        Equal.equals(Effect.runSyncExit(self), Effect.runSyncExit(that)),
      ).map_comp(
        (number: number) => number + 1,
        (number: number) => `${number}`,
        succeeds ? Effect.succeed(value) : Effect.fail(failure),
      ),
  );
});

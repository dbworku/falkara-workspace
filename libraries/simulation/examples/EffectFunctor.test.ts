import { describe, expectTypeOf, it } from '@effect/vitest';
import { Coalgebra, EffectFunctor } from '@falkara/simulation';
import { Effect } from 'effect';

describe('EffectFunctor', () => {
  it('gives the coalgebra structure of a coalgebra an effect of the next state', () => {
    const system = Coalgebra.make(EffectFunctor.functor<string, never>())({
      structure: (state: number) =>
        state > 0 ? Effect.succeed(state - 1) : Effect.fail('Exhausted'),
    });

    expectTypeOf(system.structure).returns.toEqualTypeOf<Effect.Effect<number, string>>();
  });
});

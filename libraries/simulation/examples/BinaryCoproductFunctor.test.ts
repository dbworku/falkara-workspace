import { describe, expectTypeOf, it } from '@effect/vitest';
import { BinaryCoproductFunctor, Coalgebra } from '@falkara/simulation';
import { Result } from 'effect';

describe('BinaryCoproductFunctor', () => {
  it('gives the coalgebra structure of a coalgebra either the next state or a value of the summand', () => {
    const system = Coalgebra.make(BinaryCoproductFunctor.functor<string>())({
      structure: (state: number) => (state > 0 ? Result.succeed(state - 1) : Result.fail('Done')),
    });

    expectTypeOf(system.structure).returns.toEqualTypeOf<Result.Result<number, string>>();
  });
});

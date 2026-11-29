import { describe, expectTypeOf, it } from '@effect/vitest';
import { BinaryProductFunctor, Coalgebra } from '@falkara/simulation';

describe('BinaryProductFunctor', () => {
  it('gives the coalgebra structure of a coalgebra an output and the next state', () => {
    const system = Coalgebra.make(BinaryProductFunctor.functor<string>())({
      structure: (state: number) => ({ output: `${state}`, next: state - 5 }),
    });

    expectTypeOf(system.structure).returns.toEqualTypeOf<
      BinaryProductFunctor.Product<string, number>
    >();
  });
});

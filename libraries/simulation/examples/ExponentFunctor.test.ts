import { describe, expectTypeOf, it } from '@effect/vitest';
import { Coalgebra, ExponentFunctor } from '@falkara/simulation';

describe('ExponentFunctor', () => {
  it('gives the coalgebra structure of a coalgebra the next state upon every input', () => {
    const system = Coalgebra.make(ExponentFunctor.functor<string>())({
      structure: (state: number) => (input) => state + input.length,
    });

    expectTypeOf(system.structure).returns.toEqualTypeOf<(input: string) => number>();
  });
});

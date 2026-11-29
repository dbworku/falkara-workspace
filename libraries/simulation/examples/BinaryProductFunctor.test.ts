import { describe, expectTypeOf, it } from '@effect/vitest';
import { BinaryProductFunctor, Coalgebra, Functor } from '@falkara/simulation';
import { Schema } from 'effect';

describe('BinaryProductFunctor', () => {
  it('gives the coalgebra structure of a coalgebra an output and the next state', () => {
    const system = Coalgebra.make(BinaryProductFunctor.functor<string>())({
      structure: (state: number) => ({ output: `${state}`, next: state - 5 }),
    });

    expectTypeOf(system.structure).returns.toEqualTypeOf<
      BinaryProductFunctor.Product<string, number>
    >();
  });

  it.prop('keeps the identity', [Schema.String, Schema.Finite], ([output, next]) =>
    Functor.axioms(
      BinaryProductFunctor.functor<string>(),
      (self, that) => self.output === that.output && self.next === that.next,
    ).map_id({ output, next }),
  );

  it.prop('keeps the composition', [Schema.String, Schema.Finite], ([output, next]) =>
    Functor.axioms(
      BinaryProductFunctor.functor<string>(),
      (self, that) => self.output === that.output && self.next === that.next,
    ).map_comp(
      (value: number) => value + 1,
      (value: number) => `${value}`,
      { output, next },
    ),
  );
});

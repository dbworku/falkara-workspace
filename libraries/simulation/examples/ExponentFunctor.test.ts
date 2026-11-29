import { describe, expectTypeOf, it } from '@effect/vitest';
import { Coalgebra, ExponentFunctor, Functor } from '@falkara/simulation';
import { Schema } from 'effect';

describe('ExponentFunctor', () => {
  it('gives the coalgebra structure of a coalgebra the next state upon every input', () => {
    const system = Coalgebra.make(ExponentFunctor.functor<string>())({
      structure: (state: number) => (input) => state + input.length,
    });

    expectTypeOf(system.structure).returns.toEqualTypeOf<(input: string) => number>();
  });

  it.prop('keeps the identity', [Schema.Finite, Schema.String], ([offset, input]) =>
    Functor.axioms(
      ExponentFunctor.functor<string>(),
      (self, that) => self(input) === that(input),
    ).map_id((value: string) => value.length + offset),
  );

  it.prop('keeps the composition', [Schema.Finite, Schema.String], ([offset, input]) =>
    Functor.axioms(
      ExponentFunctor.functor<string>(),
      (self, that) => self(input) === that(input),
    ).map_comp(
      (value: number) => value + 1,
      (value: number) => `${value}`,
      (value: string) => value.length + offset,
    ),
  );
});

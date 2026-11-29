import { describe, expectTypeOf, it } from '@effect/vitest';
import { BinaryCoproductFunctor, Coalgebra, Functor } from '@falkara/simulation';
import { Equal, Result, Schema } from 'effect';

describe('BinaryCoproductFunctor', () => {
  it('gives the coalgebra structure of a coalgebra either the next state or a value of the summand', () => {
    const system = Coalgebra.make(BinaryCoproductFunctor.functor<string>())({
      structure: (state: number) => (state > 0 ? Result.succeed(state - 1) : Result.fail('Done')),
    });

    expectTypeOf(system.structure).returns.toEqualTypeOf<Result.Result<number, string>>();
  });

  it.prop(
    'keeps the identity',
    [Schema.Finite, Schema.String, Schema.Boolean],
    ([value, summand, succeeds]) =>
      Functor.axioms(BinaryCoproductFunctor.functor<string>(), Equal.equals).map_id(
        succeeds ? Result.succeed(value) : Result.fail(summand),
      ),
  );

  it.prop(
    'keeps the composition',
    [Schema.Finite, Schema.String, Schema.Boolean],
    ([value, summand, succeeds]) =>
      Functor.axioms(BinaryCoproductFunctor.functor<string>(), Equal.equals).map_comp(
        (number: number) => number + 1,
        (number: number) => `${number}`,
        succeeds ? Result.succeed(value) : Result.fail(summand),
      ),
  );
});

import { describe, expectTypeOf, it } from '@effect/vitest';
import { assertEquals } from '@effect/vitest/utils';
import { BinaryCoproductFunctor, Coalgebra, Functor } from '@falkara/simulation';
import { Array, HashSet, type HKT, Option, Result } from 'effect';

import { type Board, generation } from './GameOfLife';

describe('Coalgebra', () => {
  it('takes a board to its next generation until the board dies out', () => {
    const option = Functor.make<Option.OptionTypeLambda>({ map: Option.map });
    const system = Coalgebra.make(option)({
      structure: (board: Board) =>
        HashSet.isEmpty(board) ? Option.none() : Option.some(generation(board)),
    });

    assertEquals(system.structure(HashSet.make('0,0')), Option.some(HashSet.empty()));
    assertEquals(system.structure(HashSet.empty()), Option.none());
  });

  it('fails on a board that grows too crowded', () => {
    const system = Coalgebra.make(BinaryCoproductFunctor.functor<'Overcrowded'>())({
      structure: (board: Board) =>
        HashSet.size(board) > 100 ? Result.fail('Overcrowded') : Result.succeed(generation(board)),
    });

    assertEquals(
      system.structure(HashSet.make('0,1', '1,1', '2,1')),
      Result.succeed(HashSet.make('1,0', '1,1', '1,2')),
    );
    assertEquals(
      system.structure(HashSet.fromIterable(Array.makeBy(101, (column) => `${column},0`))),
      Result.fail('Overcrowded'),
    );
  });

  it('takes the coalgebra structure from the state space into the form of the endofunctor', () => {
    const option = Functor.make<Option.OptionTypeLambda>({ map: Option.map });
    const system = Coalgebra.make(option)({
      structure: (state: number) => (state > 0 ? Option.some(state - 1) : Option.none()),
    });

    expectTypeOf(system.structure).parameter(0).toEqualTypeOf<number>();
    expectTypeOf(system.structure).returns.toEqualTypeOf<Option.Option<number>>();
  });

  it('refuses a coalgebra structure that gives another form than the endofunctor', () => {
    const option = Functor.make<Option.OptionTypeLambda>({ map: Option.map });

    Coalgebra.make(option)({
      // @ts-expect-error The coalgebra structure gives an option of the state.
      structure: (state: number) => state,
    });
  });

  it('is covariant in its endofunctor, as a coalgebra of a functor is one of every functor that includes it', () => {
    /** A functor of the options and the arrays, which every option is included in. */
    interface OptionOrArray extends HKT.TypeLambda {
      readonly type: Option.Option<this['Target']> | ReadonlyArray<this['Target']>;
    }

    expectTypeOf<Coalgebra.Coalgebra<Option.OptionTypeLambda, number>>().toExtend<
      Coalgebra.Coalgebra<OptionOrArray, number>
    >();
    expectTypeOf<Coalgebra.Coalgebra<OptionOrArray, number>>().not.toExtend<
      Coalgebra.Coalgebra<Option.OptionTypeLambda, number>
    >();
  });
});

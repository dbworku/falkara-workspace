import { describe, expect, expectTypeOf, it } from '@effect/vitest';
import { assertEquals } from '@effect/vitest/utils';
import {
  BinaryCoproductFunctor,
  Coalgebra,
  DeterministicAutomaton,
  Functor,
  MealyMachine,
  ResumptionCoalgebra,
  SequenceCoalgebra,
  StreamCoalgebra,
} from '@falkara/simulation';
import { Array, Effect, HashSet, type HKT, Option, Result, Stream } from 'effect';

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

  it('pipes a system into a function as the function takes it', () => {
    const system = MealyMachine.make({
      structure: (count: number) => (cell: string) => ({ output: cell, next: count + 1 }),
    });
    const label = (machine: typeof system) => MealyMachine.mapOutput(machine, (cell) => `${cell}!`);

    const piped = system.pipe(label);

    assertEquals(piped.structure(0)('1,1'), label(system).structure(0)('1,1'));
  });

  it.effect('gives by a piped composition the outputs of the nested one', () =>
    Effect.gen(function* () {
      const player = MealyMachine.make({
        structure: (board: Board) => (cell: string) => {
          const next = generation(HashSet.add(board, cell));
          return { output: HashSet.size(next), next };
        },
      });
      const peak = MealyMachine.make({
        structure: (highest: number) => (count: number) => ({
          output: Math.max(highest, count),
          next: Math.max(highest, count),
        }),
      });
      const start = [HashSet.make('0,1', '2,1'), 0] as const;

      const piped = yield* Stream.runCollect(
        MealyMachine.behavior(
          player.pipe(
            MealyMachine.series(peak),
            MealyMachine.mapOutput((highest) => `${highest}`),
          ),
          start,
          Stream.make('1,1', '5,5'),
        ),
      );
      const nested = yield* Stream.runCollect(
        MealyMachine.behavior(
          MealyMachine.mapOutput(MealyMachine.series(player, peak), (highest) => `${highest}`),
          start,
          Stream.make('1,1', '5,5'),
        ),
      );

      assertEquals(piped, nested);
    }),
  );

  it('tells every system of every kind, as its constructors and its combinators build it', () => {
    const systems = [
      Coalgebra.make(Functor.id())({ structure: (state: number) => state + 1 }),
      Coalgebra.of<Functor.Id, number>({ structure: (state: number) => state + 1 }),
      StreamCoalgebra.make({ structure: (state: number) => ({ output: state, next: state + 1 }) }),
      StreamCoalgebra.makeEffect({
        structure: (state: number) => Effect.succeed({ output: state, next: state + 1 }),
      }),
      SequenceCoalgebra.make({
        structure: (state: number) => Option.some({ output: state, next: state + 1 }),
      }),
      ResumptionCoalgebra.make({
        structure: (state: number) => Result.succeed({ output: state, next: state + 1 }),
      }),
      DeterministicAutomaton.make({
        structure: (state: number) => ({ output: state, next: (input: number) => state + input }),
      }),
      MealyMachine.make({
        structure: (state: number) => (input: number) => ({ output: input, next: state + 1 }),
      }),
      MealyMachine.makeEffect({
        structure: (state: number) => (input: number) =>
          Effect.succeed({ output: input, next: state + 1 }),
      }),
      MealyMachine.series(
        MealyMachine.ofFunction((input: number) => input + 1),
        MealyMachine.identity<number>(),
      ),
    ];

    expect(systems.every(Coalgebra.isCoalgebra)).toBe(true);
  });

  it('refuses an object of the fields of a system as a system', () => {
    const fields = {
      structure: (state: number) => (input: number) => ({ output: input, next: state + 1 }),
    };

    expect(Coalgebra.isCoalgebra(fields)).toBe(false);
    expectTypeOf(fields).not.toExtend<MealyMachine.MealyMachine<number, number, number>>();
  });
});

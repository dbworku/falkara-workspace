import { describe, expect, expectTypeOf, it } from '@effect/vitest';
import { assertEquals } from '@effect/vitest/utils';
import { type EffectFunctor, MealyMachine } from '@falkara/simulation';
import { Effect, HashSet, pipe, Stream } from 'effect';

import { type Board, generation } from './GameOfLife';

describe('MealyMachine', () => {
  it.effect('counts the living cells after every move of a player', () =>
    Effect.gen(function* () {
      const system = MealyMachine.make({
        structure: (board: Board) => (cell: string) => {
          const next = generation(HashSet.add(board, cell));
          return { output: HashSet.size(next), next };
        },
      });

      const outputs = yield* Stream.runCollect(
        Stream.make('1,1', '5,5').pipe(MealyMachine.behavior(system, HashSet.make('0,1', '2,1'))),
      );

      expect(outputs).toStrictEqual([3, 3]);
    }),
  );

  it.effect('passes on the failure of the moves of a player', () =>
    Effect.gen(function* () {
      const system = MealyMachine.make({
        structure: (board: Board) => (cell: string) => {
          const next = generation(HashSet.add(board, cell));
          return { output: HashSet.size(next), next };
        },
      });
      const moves = Stream.make('1,1').pipe(Stream.concat(Stream.fail('Disconnected' as const)));

      const failure = yield* Effect.flip(
        Stream.runCollect(MealyMachine.behavior(system, HashSet.make('0,1', '2,1'), moves)),
      );

      expect(failure).toBe('Disconnected');
    }),
  );

  it.effect('records the most living cells after every move of a player', () =>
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
      const record = pipe(
        player,
        MealyMachine.series(peak),
        MealyMachine.mapOutput((highest) => `at most ${highest} cells`),
      );

      const steps = yield* Stream.runCollect(
        Stream.make('1,1', '5,5').pipe(MealyMachine.steps(record, [HashSet.make('0,1', '2,1'), 0])),
      );

      assertEquals(steps, [
        { output: 'at most 3 cells', next: [HashSet.make('1,0', '1,1', '1,2'), 3] },
        { output: 'at most 3 cells', next: [HashSet.make('0,1', '1,1', '2,1'), 3] },
      ]);
    }),
  );

  it('infers the inputs, the outputs, and the state space from the coalgebra structure', () => {
    const system = MealyMachine.make({
      structure: (state: number) => (input: string) => ({
        output: `${state}`,
        next: state + input.length,
      }),
    });

    expectTypeOf(system).toEqualTypeOf<MealyMachine.MealyMachine<string, string, number>>();
  });

  it('passes on the failure and the requirements of the stream of inputs', () => {
    const system = MealyMachine.make({
      structure: (sum: number) => (input: number) => ({ output: sum + input, next: sum + input }),
    });

    const totals = (inputs: Stream.Stream<number, 'Disconnected', 'Sensor'>) =>
      MealyMachine.behavior(system, 0, inputs);
    const pipedTotals = (inputs: Stream.Stream<number, 'Disconnected', 'Sensor'>) =>
      inputs.pipe(MealyMachine.behavior(system, 0));

    expectTypeOf(totals).returns.toEqualTypeOf<Stream.Stream<number, 'Disconnected', 'Sensor'>>();
    expectTypeOf(pipedTotals).returns.toEqualTypeOf<
      Stream.Stream<number, 'Disconnected', 'Sensor'>
    >();
  });

  it('unites the failure and the requirements of its steps with those of the inputs', () => {
    const system = MealyMachine.makeEffect({
      structure: (sum: number) => (input: number) =>
        input < 0
          ? Effect.fail('Negative' as const)
          : Effect.succeed({ output: sum + input, next: sum + input }),
    });

    const totals = (inputs: Stream.Stream<number, 'Disconnected', 'Sensor'>) =>
      inputs.pipe(MealyMachine.behaviorEffect(system, 0));

    expectTypeOf(totals).returns.toEqualTypeOf<
      Stream.Stream<number, 'Disconnected' | 'Negative', 'Sensor'>
    >();
  });

  it('unites the failures and the requirements of composed machines', () => {
    const total = MealyMachine.makeEffect({
      structure: (sum: number) => (input: number) =>
        input < 0
          ? Effect.fail('Negative' as const)
          : Effect.succeed({ output: sum + input, next: sum + input }),
    });
    const label = MealyMachine.makeEffect({
      structure: (count: number) => (input: number) =>
        input > 100
          ? Effect.fail('Overflow' as const)
          : Effect.succeed({ output: `${input}`, next: count + 1 }),
    });

    expectTypeOf(pipe(total, MealyMachine.seriesEffect(label))).toEqualTypeOf<
      MealyMachine.MealyMachine<
        number,
        string,
        readonly [number, number],
        EffectFunctor.EffectFunctor<'Negative' | 'Overflow', never>
      >
    >();
    expectTypeOf(pipe(total, MealyMachine.parallelEffect(label))).toEqualTypeOf<
      MealyMachine.MealyMachine<
        readonly [number, number],
        readonly [number, string],
        readonly [number, number],
        EffectFunctor.EffectFunctor<'Negative' | 'Overflow', never>
      >
    >();
  });

  it('maps the inputs of a machine with effects and keeps its effects', () => {
    const system = MealyMachine.makeEffect({
      structure: (sum: number) => (input: number) =>
        Effect.succeed({ output: sum + input, next: sum + input }),
    });
    const mapped = pipe(
      system,
      MealyMachine.mapInput((text: string) => text.length),
    );

    expectTypeOf(mapped).toEqualTypeOf<
      MealyMachine.MealyMachine<string, number, number, EffectFunctor.EffectFunctor<never, never>>
    >();
  });
});

import { describe, expect, expectTypeOf, it } from '@effect/vitest';
import { assertEquals } from '@effect/vitest/utils';
import { type EffectFunctor, ResumptionCoalgebra } from '@falkara/simulation';
import { Channel, Effect, HashSet, Result } from 'effect';

import { type Board, generation } from './GameOfLife';

describe('ResumptionCoalgebra', () => {
  it.effect('ends the game of a board that dies out with the reason', () =>
    Effect.gen(function* () {
      const system = ResumptionCoalgebra.make({
        structure: (board: Board) =>
          HashSet.isEmpty(board)
            ? Result.fail('Extinct' as const)
            : HashSet.size(board) > 100
              ? Result.fail('Overcrowded' as const)
              : Result.succeed({ output: board, next: generation(board) }),
      });

      const reason = yield* Channel.runDrain(
        ResumptionCoalgebra.channel(system, HashSet.make('0,0', '1,0')),
      );

      expect(reason).toBe('Extinct');
    }),
  );

  it.effect('emits every board of a game that dies out and ends with the reason', () =>
    Effect.gen(function* () {
      const system = ResumptionCoalgebra.make({
        structure: (board: Board) =>
          HashSet.isEmpty(board)
            ? Result.fail('Extinct' as const)
            : HashSet.size(board) > 100
              ? Result.fail('Overcrowded' as const)
              : Result.succeed({ output: board, next: generation(board) }),
      });

      const boards: Board[] = [];
      const reason = yield* Channel.runForEach(
        ResumptionCoalgebra.channel(system, HashSet.make('0,0', '1,1', '2,2')),
        (chunk) => Effect.sync(() => boards.push(...chunk)),
      );

      assertEquals(
        [boards, reason],
        [[HashSet.make('0,0', '1,1', '2,2'), HashSet.make('1,1')], 'Extinct'],
      );
    }),
  );

  it('infers the outputs, the result, and the state space from the coalgebra structure', () => {
    const system = ResumptionCoalgebra.make({
      structure: (state: number) =>
        state > 0 ? Result.succeed({ output: `${state}`, next: state - 1 }) : Result.fail(true),
    });

    expectTypeOf(system).toEqualTypeOf<
      ResumptionCoalgebra.ResumptionCoalgebra<string, boolean, number>
    >();
  });

  it('infers the failure and the requirements from the effects of the coalgebra structure', () => {
    const system = ResumptionCoalgebra.makeEffect({
      structure: (state: number) =>
        state > 100
          ? Effect.fail('Overflow' as const)
          : Effect.succeed(
              state > 0
                ? Result.succeed({ output: `${state}`, next: state - 1 })
                : Result.fail('Landed' as const),
            ),
    });

    expectTypeOf(system).toEqualTypeOf<
      ResumptionCoalgebra.ResumptionCoalgebra<
        string,
        'Landed',
        number,
        EffectFunctor.EffectFunctor<'Overflow', never>
      >
    >();
  });
});

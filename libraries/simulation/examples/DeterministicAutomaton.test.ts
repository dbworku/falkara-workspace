import { describe, expect, expectTypeOf, it } from '@effect/vitest';
import { DeterministicAutomaton, type EffectFunctor } from '@falkara/simulation';
import { Effect, HashSet, pipe, Stream } from 'effect';

import { type Board, generation } from './GameOfLife';

describe('DeterministicAutomaton', () => {
  it.effect('counts the living cells of the board before every move and after the last', () =>
    Effect.gen(function* () {
      const system = DeterministicAutomaton.make({
        structure: (board: Board) => ({
          output: HashSet.size(board),
          next: (cell: string) => generation(HashSet.add(board, cell)),
        }),
      });

      const outputs = yield* Stream.runCollect(
        Stream.make('1,1').pipe(
          DeterministicAutomaton.behavior(system, HashSet.make('0,1', '2,1')),
        ),
      );

      expect(outputs).toStrictEqual([2, 3]);
    }),
  );

  it('infers the inputs, the outputs, and the state space from the coalgebra structure', () => {
    const system = DeterministicAutomaton.make({
      structure: (even: boolean) => ({
        output: even,
        next: (bit: 0 | 1) => (bit === 1 ? !even : even),
      }),
    });

    expectTypeOf(system).toEqualTypeOf<
      DeterministicAutomaton.DeterministicAutomaton<0 | 1, boolean, boolean>
    >();
  });

  it('passes on the failure and the requirements of the stream of inputs', () => {
    const system = DeterministicAutomaton.make({
      structure: (even: boolean) => ({
        output: even,
        next: (bit: 0 | 1) => (bit === 1 ? !even : even),
      }),
    });

    const parities = (bits: Stream.Stream<0 | 1, 'Disconnected', 'Sensor'>) =>
      DeterministicAutomaton.behavior(system, true, bits);
    const pipedParities = (bits: Stream.Stream<0 | 1, 'Disconnected', 'Sensor'>) =>
      bits.pipe(DeterministicAutomaton.behavior(system, true));

    expectTypeOf(parities).returns.toEqualTypeOf<
      Stream.Stream<boolean, 'Disconnected', 'Sensor'>
    >();
    expectTypeOf(pipedParities).returns.toEqualTypeOf<
      Stream.Stream<boolean, 'Disconnected', 'Sensor'>
    >();
  });

  it('unites the failure and the requirements of its transitions with those of the inputs', () => {
    const system = DeterministicAutomaton.makeEffect({
      structure: (even: boolean) => ({
        output: even,
        next: (bit: 0 | 1) => (bit === 1 ? Effect.fail('Noise' as const) : Effect.succeed(even)),
      }),
    });

    const parities = (bits: Stream.Stream<0 | 1, 'Disconnected', 'Sensor'>) =>
      bits.pipe(DeterministicAutomaton.behaviorEffect(system, true));

    expectTypeOf(parities).returns.toEqualTypeOf<
      Stream.Stream<boolean, 'Disconnected' | 'Noise', 'Sensor'>
    >();
  });

  it('maps the outputs and the inputs of an automaton with effects and keeps its effects', () => {
    const system = DeterministicAutomaton.makeEffect({
      structure: (even: boolean) => ({
        output: even,
        next: (bit: 0 | 1) => Effect.succeed(bit === 1 ? !even : even),
      }),
    });
    const mapped = pipe(
      system,
      DeterministicAutomaton.mapInput((flip: boolean) => (flip ? 1 : 0)),
      DeterministicAutomaton.mapOutput((even) => (even ? 'even' : 'odd')),
    );

    expectTypeOf(mapped).toEqualTypeOf<
      DeterministicAutomaton.DeterministicAutomaton<
        boolean,
        'even' | 'odd',
        boolean,
        EffectFunctor.EffectFunctor<never, never>
      >
    >();
  });
});

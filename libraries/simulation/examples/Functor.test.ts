import { describe, expectTypeOf, it } from '@effect/vitest';
import { assertEquals } from '@effect/vitest/utils';
import { BinaryProductFunctor, Coalgebra, ExponentFunctor, Functor } from '@falkara/simulation';
import { HashSet, type HKT, Option, Schema } from 'effect';

import { type Board, generation } from './GameOfLife';

/** A step that counts the cells it brings to life beside the next state. */
interface Births<Next> {
  readonly births: number;
  readonly next: Next;
}

/** The type lambda of the steps that count their births. */
interface BirthsTypeLambda extends HKT.TypeLambda {
  readonly type: Births<this['Target']>;
}

/** The endofunctor of the steps that count their births, whose action keeps the count. */
const births = Functor.make<BirthsTypeLambda>({
  map: (f) => (value) => ({ births: value.births, next: f(value.next) }),
});

describe('Functor', () => {
  it.prop('keeps the identity of a new endofunctor', [Schema.Int, Schema.Int], ([count, next]) =>
    Functor.axioms(
      births,
      (self, that) => self.births === that.births && self.next === that.next,
    ).map_id({ births: count, next }),
  );

  it.prop('keeps the composition of a new endofunctor', [Schema.Int, Schema.Int], ([count, next]) =>
    Functor.axioms(
      births,
      (self, that) => self.births === that.births && self.next === that.next,
    ).map_comp(
      (value: number) => value + 1,
      (value: number) => `${value}`,
      { births: count, next },
    ),
  );

  it('counts the births of every generation in a coalgebra of a new endofunctor', () => {
    const system = Coalgebra.make(births)({
      structure: (board: Board) => {
        const next = generation(board);
        return { births: HashSet.size(HashSet.difference(next, board)), next };
      },
    });

    assertEquals(system.structure(HashSet.make('0,1', '1,1', '2,1')), {
      births: 2,
      next: HashSet.make('1,0', '1,1', '1,2'),
    });
  });

  it('makes a functor of a type lambda that a consumer brings', () => {
    /** A type lambda of the choices of a state, the states that may follow it. */
    interface ChoicesTypeLambda extends HKT.TypeLambda {
      readonly type: ReadonlyArray<this['Target']>;
    }
    const choices = Functor.make<ChoicesTypeLambda>({ map: (a) => (value) => value.map(a) });

    expectTypeOf(choices.map((room: number) => `${room}`)).returns.toEqualTypeOf<
      ReadonlyArray<string>
    >();
  });

  it('makes a functor of a type lambda of Effect', () => {
    const option = Functor.make<Option.OptionTypeLambda>({ map: Option.map });

    expectTypeOf(option.map((room: number) => `${room}`)).returns.toEqualTypeOf<
      Option.Option<string>
    >();
  });
});

describe('Functor.Comp', () => {
  it('gives the coalgebra structure of a coalgebra an output and the next state upon every input', () => {
    /** The functor of the Mealy machines with inputs and outputs in the strings, a function from an input to an output and the next state. */
    const mealy = Functor.comp(
      BinaryProductFunctor.functor<string>(),
      ExponentFunctor.functor<string>(),
    );

    const system = Coalgebra.make(mealy)({
      structure: (state: number) => (input) => ({ output: `${state}`, next: state + input.length }),
    });

    expectTypeOf(system.structure).returns.toEqualTypeOf<
      (input: string) => BinaryProductFunctor.Product<string, number>
    >();
  });

  it.prop('keeps the identity', [Schema.Finite, Schema.String], ([offset, input]) =>
    Functor.axioms(
      Functor.comp(BinaryProductFunctor.functor<string>(), ExponentFunctor.functor<string>()),
      (self, that) =>
        self(input).output === that(input).output && self(input).next === that(input).next,
    ).map_id((value: string) => ({
      output: value,
      next: value.length + offset,
    })),
  );

  it.prop('keeps the composition', [Schema.Finite, Schema.String], ([offset, input]) =>
    Functor.axioms(
      Functor.comp(BinaryProductFunctor.functor<string>(), ExponentFunctor.functor<string>()),
      (self, that) =>
        self(input).output === that(input).output && self(input).next === that(input).next,
    ).map_comp(
      (value: number) => value + 1,
      (value: number) => `${value}`,
      (value: string) => ({ output: value, next: value.length + offset }),
    ),
  );
});

describe('Functor.Const', () => {
  it('gives the coalgebra structure of a coalgebra an output and no next state', () => {
    const system = Coalgebra.make(Functor.const<string>())({
      structure: (state: number) => `${state}`,
    });

    expectTypeOf(system.structure).returns.toEqualTypeOf<string>();
  });

  it.prop('keeps the identity', [Schema.String], ([output]) =>
    Functor.axioms(Functor.const<string>(), (self, that) => self === that).map_id(output),
  );

  it.prop('keeps the composition', [Schema.String], ([output]) =>
    Functor.axioms(Functor.const<string>(), (self, that) => self === that).map_comp(
      (value: number) => value + 1,
      (value: number) => `${value}`,
      output,
    ),
  );
});

describe('Functor.Id', () => {
  it('gives the coalgebra structure of a coalgebra the next state alone', () => {
    const system = Coalgebra.make(Functor.id())({ structure: (state: number) => state + 1 });

    expectTypeOf(system.structure).returns.toEqualTypeOf<number>();
  });

  it.prop('keeps the identity', [Schema.Finite], ([value]) =>
    Functor.axioms(Functor.id(), (self, that) => Object.is(self, that)).map_id(value),
  );

  it.prop('keeps the composition', [Schema.Finite], ([value]) =>
    Functor.axioms(Functor.id(), (self, that) => Object.is(self, that)).map_comp(
      (number: number) => number + 1,
      (number: number) => `${number}`,
      value,
    ),
  );
});

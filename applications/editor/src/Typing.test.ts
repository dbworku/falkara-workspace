import { describe, expect, it } from '@effect/vitest';
import { HashMap, Option, Result } from 'effect';

import type * as Design from '#src/Design';
import * as Palette from '#src/Palette';
import * as Typing from '#src/Typing';

/** The sample design `Twice`: two Mealy machines that add every input to their state, the second with its outputs doubled, in series, and the behavior of the series from the state `(0, 0)`. */
const twice: Design.Design = {
  boxes: [
    {
      id: 'box-1',
      primitive: 'MealyMachine.make',
      position: { x: 0, y: 0 },
      parameters: { structure: 'fun (state input : Rat) => (state + input, state + input)' },
    },
    {
      id: 'box-2',
      primitive: 'MealyMachine.make',
      position: { x: 0, y: 160 },
      parameters: { structure: 'fun (state input : Rat) => (state + input, state + input)' },
    },
    {
      id: 'box-3',
      primitive: 'MealyMachine.mapOutput',
      position: { x: 240, y: 160 },
      parameters: { f: 'fun total => total * 2' },
    },
    {
      id: 'box-4',
      primitive: 'MealyMachine.series',
      position: { x: 480, y: 80 },
      parameters: {},
    },
    {
      id: 'box-5',
      primitive: 'MealyMachine.behavior',
      position: { x: 720, y: 80 },
      parameters: { state: '(0, 0)', inputs: "Stream'.cons 1 (Stream'.const 2)" },
    },
  ],
  wires: [
    { from: { box: 'box-2', port: 'machine' }, to: { box: 'box-3', port: 'machine' } },
    { from: { box: 'box-1', port: 'machine' }, to: { box: 'box-4', port: 'first' } },
    { from: { box: 'box-3', port: 'machine' }, to: { box: 'box-4', port: 'second' } },
    { from: { box: 'box-4', port: 'machine' }, to: { box: 'box-5', port: 'machine' } },
  ],
};

describe('unify', () => {
  it('binds the variables of both types so that the two become one, those of the type taken to those of the type given', () => {
    const given: Palette.Type = {
      _tag: 'Named',
      name: 'MealyMachine',
      arguments: [
        { _tag: 'Variable', name: 'Input' },
        { _tag: 'Rational' },
        { _tag: 'Variable', name: 'State' },
      ],
    };
    const taken: Palette.Type = {
      _tag: 'Named',
      name: 'MealyMachine',
      arguments: [
        { _tag: 'String' },
        { _tag: 'Variable', name: 'Output' },
        { _tag: 'Variable', name: 'Next' },
      ],
    };

    const unified = Typing.unify(given, taken, HashMap.empty());

    expect(
      Option.map(unified, (substitution) => [
        Typing.format(Typing.apply(substitution, given)),
        Typing.format(Typing.apply(substitution, taken)),
      ]),
    ).toStrictEqual(
      Option.some(['MealyMachine String Rational ?State', 'MealyMachine String Rational ?State']),
    );
  });

  it('refuses two types of different constructors, names or counts of arguments', () => {
    const element: Palette.Type = { _tag: 'Variable', name: 'Element' };

    expect(
      Typing.unify(
        { _tag: 'Stream', element },
        { _tag: 'Named', name: 'MealyMachine', arguments: [element, element, element] },
        HashMap.empty(),
      ),
    ).toStrictEqual(Option.none());
    expect(
      Typing.unify(
        { _tag: 'Named', name: 'MealyMachine', arguments: [element] },
        { _tag: 'Named', name: 'MealyMachine', arguments: [element, element] },
        HashMap.empty(),
      ),
    ).toStrictEqual(Option.none());
    expect(Typing.unify({ _tag: 'Rational' }, { _tag: 'String' }, HashMap.empty())).toStrictEqual(
      Option.none(),
    );
  });

  it('refuses to bind a variable to a type that holds it, as no finite type is a part of itself', () => {
    const state: Palette.Type = { _tag: 'Variable', name: 'State' };

    expect(
      Typing.unify(
        state,
        { _tag: 'Product', first: state, second: { _tag: 'Rational' } },
        HashMap.empty(),
      ),
    ).toStrictEqual(Option.none());
    expect(
      Typing.unify(
        { _tag: 'Stream', element: state },
        { _tag: 'Stream', element: { _tag: 'Stream', element: state } },
        HashMap.empty(),
      ),
    ).toStrictEqual(Option.none());
  });
});

describe('solve', () => {
  it('accepts the sample design Twice, its behavior a stream of the doubled outputs upon the pair of the two states', () => {
    const solved = Typing.solve(twice, Palette.primitives);

    expect(
      Result.map(solved, (substitution) =>
        ['box-5.Output', 'box-5.State', 'box-4.Middle'].map((name) =>
          Typing.format(Typing.apply(substitution, { _tag: 'Variable', name })),
        ),
      ),
    ).toStrictEqual(
      Result.succeed(['?box-3.MappedOutput', '?box-1.State × ?box-2.State', '?box-2.Input']),
    );
  });

  it('refuses a stream wired into a port that takes a machine, giving the wire and its two types', () => {
    const wire = {
      from: { box: 'box-5', port: 'behavior' },
      to: { box: 'box-6', port: 'machine' },
    };

    const solved = Typing.solve(
      {
        boxes: [
          ...twice.boxes,
          {
            id: 'box-6',
            primitive: 'MealyMachine.mapOutput',
            position: { x: 960, y: 80 },
            parameters: { f: 'fun total => total + 1' },
          },
        ],
        wires: [...twice.wires, wire],
      },
      Palette.primitives,
    );

    expect(
      Result.match(solved, {
        onSuccess: () => null,
        onFailure: (mismatch) => ({
          wire: mismatch.wire,
          from: Typing.format(mismatch.from),
          to: Typing.format(mismatch.to),
        }),
      }),
    ).toStrictEqual({
      wire,
      from: 'Stream ?box-3.MappedOutput',
      to: 'MealyMachine ?box-6.Input ?box-6.Output ?box-6.State',
    });
  });

  it('refuses a cycle of two machines in series, whose state would be a part of itself', () => {
    const solved = Typing.solve(
      {
        boxes: [
          {
            id: 'box-1',
            primitive: 'MealyMachine.series',
            position: { x: 0, y: 0 },
            parameters: {},
          },
          {
            id: 'box-2',
            primitive: 'MealyMachine.series',
            position: { x: 240, y: 0 },
            parameters: {},
          },
        ],
        wires: [
          { from: { box: 'box-1', port: 'machine' }, to: { box: 'box-2', port: 'first' } },
          { from: { box: 'box-2', port: 'machine' }, to: { box: 'box-1', port: 'first' } },
        ],
      },
      Palette.primitives,
    );

    expect(Result.isFailure(solved)).toBe(true);
  });

  it('binds nothing for a wire of a primitive the palette does not offer', () => {
    const solved = Typing.solve(
      {
        boxes: [
          {
            id: 'box-1',
            primitive: 'MealyMachine.later',
            position: { x: 0, y: 0 },
            parameters: {},
          },
          {
            id: 'box-2',
            primitive: 'MealyMachine.mapOutput',
            position: { x: 240, y: 0 },
            parameters: {},
          },
        ],
        wires: [{ from: { box: 'box-1', port: 'machine' }, to: { box: 'box-2', port: 'machine' } }],
      },
      Palette.primitives,
    );

    expect(Result.map(solved, HashMap.size)).toStrictEqual(Result.succeed(0));
  });
});

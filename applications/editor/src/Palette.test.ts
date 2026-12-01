import { describe, expect, it } from '@effect/vitest';
import { Option, Schema } from 'effect';

import * as Palette from '#src/Palette';

describe('primitives', () => {
  it('names every primitive once, as a box names its primitive by name', () => {
    const names = Palette.primitives.map((primitive) => primitive.name);

    expect(new Set(names).size).toBe(names.length);
  });

  it('names every port of a side once, as a wire names its ports by name', () => {
    Palette.primitives.forEach((primitive) => {
      expect(new Set(primitive.inputs.map((port) => port.name)).size).toBe(primitive.inputs.length);
      expect(new Set(primitive.outputs.map((port) => port.name)).size).toBe(
        primitive.outputs.length,
      );
    });
  });

  it('is a list of primitives as their schema describes them', () => {
    expect(Palette.primitives.every(Schema.is(Palette.Primitive))).toBe(true);
  });

  it('states every type of a port or a parameter in the type parameters of its primitive', () => {
    // The names of the type variables of a type, a name once for every place it holds.
    const variables = (type: Palette.Type): ReadonlyArray<string> =>
      type._tag === 'Variable'
        ? [type.name]
        : type._tag === 'Product'
          ? [...variables(type.first), ...variables(type.second)]
          : type._tag === 'Record'
            ? type.fields.flatMap((field) => variables(field.type))
            : type._tag === 'Stream' || type._tag === 'Sequence'
              ? variables(type.element)
              : type._tag === 'Named'
                ? type.arguments.flatMap(variables)
                : type._tag === 'Function'
                  ? [...type.parameters.flatMap(variables), ...variables(type.result)]
                  : [];

    Palette.primitives.forEach((primitive) => {
      expect(new Set(primitive.typeParameters).size).toBe(primitive.typeParameters.length);
      expect(
        [...primitive.inputs, ...primitive.outputs, ...primitive.parameters]
          .flatMap((port) => variables(port.type))
          .filter((name) => !primitive.typeParameters.includes(name)),
      ).toStrictEqual([]);
    });
  });
});

describe('find', () => {
  it('finds a primitive the palette offers by its name', () => {
    expect(
      Option.map(Palette.find('MealyMachine.series'), (primitive) =>
        primitive.inputs.map((port) => port.name),
      ),
    ).toStrictEqual(Option.some(['first', 'second']));
  });

  it('finds nothing for a name the palette does not offer', () => {
    expect(Palette.find('MealyMachine.unknown')).toStrictEqual(Option.none());
  });

  it('finds a box of the plumbing by its name', () => {
    expect(
      Option.map(Palette.find('Wiring.pair'), (primitive) => Palette.categoryOf(primitive)),
    ).toStrictEqual(Option.some('signals'));
  });
});

describe('plumbing', () => {
  it('is a list of primitives as their schema describes them, none named as a primitive of the palette', () => {
    const names = [...Palette.primitives, ...Palette.plumbing].map((primitive) => primitive.name);

    expect(Palette.plumbing.every(Schema.is(Palette.Primitive))).toBe(true);
    expect(new Set(names).size).toBe(names.length);
  });
});

describe('offered', () => {
  it('offers the plumbing and the boxes the checker of production takes where no checker elaborates Lean, and every primitive where one does', () => {
    expect(Palette.offered(false).map((primitive) => primitive.name)).toStrictEqual([
      ...Palette.primitives
        .filter((primitive) => primitive.leaf)
        .map((primitive) => primitive.name),
      ...Palette.plumbing.map((primitive) => primitive.name),
    ]);
    expect(Palette.offered(true)).toHaveLength(Palette.primitives.length + Palette.plumbing.length);
  });
});

describe('ofBox', () => {
  it('places a box of a machine as a box of signals in a diagram of signals, with the state of its machine where it holds more than nothing', () => {
    const ports = (
      expert: boolean,
      boxes: ReadonlyArray<{ readonly primitive: string }>,
      name: string,
    ) =>
      Option.map(Palette.ofBox(expert, boxes, name), (primitive) => ({
        inputs: primitive.inputs.map((port) => port.name),
        outputs: primitive.outputs.map((port) => port.name),
        parameters: primitive.parameters.map((port) => port.name),
      }));
    const signals = [{ primitive: 'Wiring.input' }];

    expect(ports(true, [], 'MealyMachine.scale')).toStrictEqual(
      Option.some({ inputs: [], outputs: ['machine'], parameters: ['factor'] }),
    );
    expect(ports(true, signals, 'MealyMachine.scale')).toStrictEqual(
      Option.some({ inputs: ['input'], outputs: ['output'], parameters: ['factor'] }),
    );
    expect(ports(true, signals, 'MealyMachine.make')).toStrictEqual(
      Option.some({ inputs: ['input'], outputs: ['output'], parameters: ['structure', 'state'] }),
    );
    expect(ports(true, signals, 'MealyMachine.series')).toStrictEqual(
      Option.some({ inputs: ['first', 'second'], outputs: ['machine'], parameters: [] }),
    );
  });

  it('places a leaf as a box of signals in production before any box of the plumbing is placed, as every design is a diagram of signals there', () => {
    expect(
      Option.map(
        Palette.ofBox(false, [{ primitive: 'MealyMachine.scale' }], 'MealyMachine.scale'),
        (primitive) => ({
          inputs: primitive.inputs.map((port) => port.name),
          outputs: primitive.outputs.map((port) => port.name),
        }),
      ),
    ).toStrictEqual(Option.some({ inputs: ['input'], outputs: ['output'] }));
    expect(Palette.isSignals(false, [])).toBe(true);
    expect(Palette.isSignals(true, [])).toBe(false);
  });
});

describe('delay', () => {
  it('marks the delay apart from every other primitive and box of the plumbing', () => {
    expect(
      [...Palette.primitives, ...Palette.plumbing]
        .filter((primitive) => primitive.delay)
        .map((primitive) => primitive.title),
    ).toStrictEqual(['Delay']);
  });
});

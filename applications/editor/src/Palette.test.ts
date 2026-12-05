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

  it('finds a box of the plumbing by its name, the product of the core in a group of its own', () => {
    expect(
      Option.map(Palette.find('Wiring.pair'), (primitive) => Palette.categoryOf(primitive)),
    ).toStrictEqual(Option.some('product'));
    expect(
      Option.map(Palette.find('Wiring.delay'), (primitive) => Palette.categoryOf(primitive)),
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
  it('offers the operations, the plumbing and the boxes the checker of production takes where no checker elaborates Lean, and every primitive where one does', () => {
    expect(Palette.offered(false).map((primitive) => primitive.name)).toStrictEqual([
      ...Palette.primitives
        .filter((primitive) => primitive.leaf)
        .map((primitive) => primitive.name),
      'Operation.add',
      'Operation.subtract',
      'Operation.multiply',
      'Operation.divide',
      'Operation.minimum',
      'Operation.maximum',
      'Operation.lessThan',
      'Operation.atMost',
      'Operation.equal',
      'Operation.and',
      'Operation.or',
      'Operation.not',
      'Operation.implies',
      'Operation.exclusiveOr',
      'Operation.equivalent',
      'Operation.difference',
      'Operation.if',
      'Derived.accumulator',
      'Derived.nand',
      'Derived.nor',
      'Derived.multiplexer',
      'Derived.halfAdder',
      'Derived.fullAdder',
      ...Palette.plumbing.map((primitive) => primitive.name),
    ]);
    expect(Palette.offered(true)).toHaveLength(
      Palette.primitives.length +
        Palette.operations.length +
        Palette.derived.length +
        Palette.plumbing.length,
    );
    expect(
      Option.map(Palette.find('Operation.add'), (primitive) => Palette.categoryOf(primitive)),
    ).toStrictEqual(Option.some('field'));
    expect(
      Option.map(Palette.find('Operation.exclusiveOr'), (primitive) =>
        Palette.categoryOf(primitive),
      ),
    ).toStrictEqual(Option.some('booleanAlgebra'));
    expect(
      Option.map(Palette.find('Operation.if'), (primitive) => Palette.categoryOf(primitive)),
    ).toStrictEqual(Option.some('conditional'));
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

    expect(ports(true, [], 'MealyMachine.ofFunction')).toStrictEqual(
      Option.some({ inputs: [], outputs: ['machine'], parameters: ['f'] }),
    );
    expect(ports(true, signals, 'MealyMachine.ofFunction')).toStrictEqual(
      Option.some({ inputs: ['input'], outputs: ['output'], parameters: ['f'] }),
    );
    expect(ports(true, signals, 'MealyMachine.make')).toStrictEqual(
      Option.some({ inputs: ['input'], outputs: ['output'], parameters: ['structure', 'state'] }),
    );
    expect(ports(true, signals, 'MealyMachine.series')).toStrictEqual(
      Option.some({ inputs: ['first', 'second'], outputs: ['machine'], parameters: [] }),
    );
  });

  it('places a box of a machine as a box of signals in production before any box of the plumbing is placed, as every design is a diagram of signals there, and an operation makes a diagram of signals where the checker elaborates Lean', () => {
    expect(
      Option.map(
        Palette.ofBox(false, [{ primitive: 'MealyMachine.ofFunction' }], 'MealyMachine.ofFunction'),
        (primitive) => ({
          inputs: primitive.inputs.map((port) => port.name),
          outputs: primitive.outputs.map((port) => port.name),
        }),
      ),
    ).toStrictEqual(Option.some({ inputs: ['input'], outputs: ['output'] }));
    expect(Palette.isSignals(false, [])).toBe(true);
    expect(Palette.isSignals(true, [])).toBe(false);
    expect(Palette.isSignals(true, [{ primitive: 'Operation.add' }])).toBe(true);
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

describe('isOfMode', () => {
  it('offers in Circuits the plumbing, the Boolean algebra and the gates and adders built of it alone', () => {
    expect(
      Palette.offered(true)
        .filter((primitive) => Palette.isOfMode('circuits', primitive))
        .map((primitive) => primitive.name),
    ).toStrictEqual([
      'Operation.and',
      'Operation.or',
      'Operation.not',
      'Operation.implies',
      'Operation.exclusiveOr',
      'Operation.equivalent',
      'Operation.difference',
      'Derived.nand',
      'Derived.nor',
      'Derived.multiplexer',
      'Derived.halfAdder',
      'Derived.fullAdder',
      ...Palette.plumbing.map((primitive) => primitive.name),
    ]);
  });

  it('offers in Signals every primitive but the gates and adders that only a circuit takes', () => {
    expect(
      Palette.offered(true)
        .filter((primitive) => !Palette.isOfMode('signals', primitive))
        .map((primitive) => primitive.name),
    ).toStrictEqual([
      'Derived.nand',
      'Derived.nor',
      'Derived.multiplexer',
      'Derived.halfAdder',
      'Derived.fullAdder',
    ]);
  });
});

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
});

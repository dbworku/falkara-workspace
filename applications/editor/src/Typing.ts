import { Array, HashMap, Match, Option, Result, Schema } from 'effect';

import * as Design from '#src/Design';
import * as Palette from '#src/Palette';

/** A substitution of types for type variables, by the names of the variables. No type it gives holds a variable it substitutes, so that one application of it gives every type in full. */
export type Substitution = HashMap.HashMap<string, Palette.Type>;

/** A schema of a wire the design cannot take: one whose two types do not unify, with the type its output port gives and the type its input port takes, both after the substitution of the wires drawn before it; or one that closes a loop of wires through no delay, which would have a value of a step depend on itself. */
export const Refusal = Schema.Union([
  Schema.TaggedStruct('Mismatch', {
    /** The wire whose types do not unify. */
    wire: Design.Wire,
    /** The type the output port of the wire gives. */
    from: Palette.Type,
    /** The type the input port of the wire takes. */
    to: Palette.Type,
  }),
  Schema.TaggedStruct('Loop', {
    /** The wire that closes the loop. */
    wire: Design.Wire,
  }),
]);

/** A wire the design cannot take. */
export type Refusal = typeof Refusal.Type;

/** Gives the types a type is made of, in their order, the types of the parameters of a function before that of its result. */
const children = (type: Palette.Type): ReadonlyArray<Palette.Type> =>
  Match.valueTags(type, {
    Variable: (): ReadonlyArray<Palette.Type> => [],
    Rational: () => [],
    Boolean: () => [],
    String: () => [],
    Unit: () => [],
    Product: ({ first, second }) => [first, second],
    Record: ({ fields }) => fields.map((field) => field.type),
    Stream: ({ element }) => [element],
    Sequence: ({ element }) => [element],
    Named: ({ arguments: types }) => types,
    Function: ({ parameters, result }) => [...parameters, result],
  });

/** Gives the names of the type variables of a type, a name once for every place it holds. */
const variables = (type: Palette.Type): ReadonlyArray<string> =>
  type._tag === 'Variable' ? [type.name] : children(type).flatMap(variables);

/** Counts the levels of a type, one for a type made of no other. */
const depth = (type: Palette.Type): number => 1 + Math.max(0, ...children(type).map(depth));

/** Tells whether two types are made by the same constructor, so that they unify where the types they are made of unify in their order: the same case, and the same name, the same names of fields, or the same count of arguments or parameters where the case has them. */
const isSameConstructor = (left: Palette.Type, right: Palette.Type): boolean =>
  Match.valueTags(left, {
    Variable: ({ name }) => right._tag === 'Variable' && right.name === name,
    Rational: () => right._tag === 'Rational',
    Boolean: () => right._tag === 'Boolean',
    String: () => right._tag === 'String',
    Unit: () => right._tag === 'Unit',
    Product: () => right._tag === 'Product',
    Record: ({ name, fields }) =>
      right._tag === 'Record' &&
      right.name === name &&
      right.fields.length === fields.length &&
      fields.every((field, index) => right.fields[index]?.name === field.name),
    Stream: () => right._tag === 'Stream',
    Sequence: () => right._tag === 'Sequence',
    Named: ({ name, arguments: types }) =>
      right._tag === 'Named' && right.name === name && right.arguments.length === types.length,
    Function: ({ parameters }) =>
      right._tag === 'Function' && right.parameters.length === parameters.length,
  });

/** Applies a substitution to a type: every type variable it substitutes gives way to its type, every other stays. */
export const apply = (substitution: Substitution, type: Palette.Type): Palette.Type =>
  Match.valueTags(type, {
    Variable: (variable): Palette.Type =>
      Option.getOrElse(HashMap.get(substitution, variable.name), () => variable),
    Rational: (rational) => rational,
    Boolean: (boolean) => boolean,
    String: (string) => string,
    Unit: (unit) => unit,
    Product: ({ first, second }): Palette.Type => ({
      _tag: 'Product',
      first: apply(substitution, first),
      second: apply(substitution, second),
    }),
    Record: ({ name, fields }): Palette.Type => ({
      _tag: 'Record',
      name,
      fields: fields.map((field) => ({ name: field.name, type: apply(substitution, field.type) })),
    }),
    Stream: ({ element }): Palette.Type => ({
      _tag: 'Stream',
      element: apply(substitution, element),
    }),
    Sequence: ({ element }): Palette.Type => ({
      _tag: 'Sequence',
      element: apply(substitution, element),
    }),
    Named: ({ name, arguments: types }): Palette.Type => ({
      _tag: 'Named',
      name,
      arguments: types.map((argument) => apply(substitution, argument)),
    }),
    Function: ({ parameters, result }): Palette.Type => ({
      _tag: 'Function',
      parameters: parameters.map((parameter) => apply(substitution, parameter)),
      result: apply(substitution, result),
    }),
  });

/** Renames the type parameters of a primitive in a type of one of its ports by the id of a box of it, so that the boxes of one primitive share no type variable. */
export const rename = (
  id: string,
  primitive: Palette.Primitive,
  type: Palette.Type,
): Palette.Type =>
  apply(
    HashMap.fromIterable(
      primitive.typeParameters.map((name) => [
        name,
        { _tag: 'Variable', name: `${id}.${name}` } satisfies Palette.Type,
      ]),
    ),
    type,
  );

/** Extends a substitution by a type for a type variable, which it applies to every type the substitution gives; or nothing when the type holds the variable, as no finite type is a part of itself. */
const bind = (
  substitution: Substitution,
  name: string,
  type: Palette.Type,
): Option.Option<Substitution> =>
  variables(type).includes(name)
    ? Option.none()
    : Option.some(
        HashMap.set(
          HashMap.map(substitution, (given) => apply(HashMap.make([name, type]), given)),
          name,
          type,
        ),
      );

/** Unifies two types under a substitution, within a count of levels it descends at most, which falls by one at every level, so that it ends whatever the types. A variable of the type taken is bound before one of the type given, so that a wire names its types by the box it leaves. */
const unifyWithin = (
  fuel: number,
  from: Palette.Type,
  to: Palette.Type,
  substitution: Substitution,
): Option.Option<Substitution> => {
  // The type given, as the substitution gives it in full.
  const given = apply(substitution, from);
  // The type taken, as the substitution gives it in full.
  const taken = apply(substitution, to);
  return taken._tag === 'Variable'
    ? given._tag === 'Variable' && given.name === taken.name
      ? Option.some(substitution)
      : bind(substitution, taken.name, given)
    : given._tag === 'Variable'
      ? bind(substitution, given.name, taken)
      : fuel === 0 || !isSameConstructor(given, taken)
        ? Option.none()
        : Array.reduce(
            Array.zip(children(given), children(taken)),
            Option.some(substitution),
            (unified, [first, second]) =>
              Option.flatMap(unified, (extended) => unifyWithin(fuel - 1, first, second, extended)),
          );
};

/**
 * Unifies the type an output port gives with the type an input port takes under a substitution, first order and with the occurs check: the substitution extended so that it makes the two types one; or nothing when no substitution does.
 *
 * Every level it descends lies in one of the two types as the substitution gives them in full, every variable of which is bound once at most on a path from the top, as no type holds a variable it is bound to. So no type it reaches is deeper than one more than the count of their variables times the deeper of the two, which bounds the levels it descends.
 */
export const unify = (
  from: Palette.Type,
  to: Palette.Type,
  substitution: Substitution,
): Option.Option<Substitution> =>
  unifyWithin(
    (new Set([...variables(apply(substitution, from)), ...variables(apply(substitution, to))])
      .size +
      1) *
      (Math.max(depth(apply(substitution, from)), depth(apply(substitution, to))) + 1),
    from,
    to,
    substitution,
  );

/** Finds the type of a port of a box of a design, its type parameters renamed by the id of the box, if the design has the box, the palette or the plumbing has its primitive, and the primitive, as the design places it by whether the checker elaborates the texts of Lean, has the port on that side. */
const typeOf = (
  design: Design.Design,
  expert: boolean,
  port: Design.Port,
  side: 'inputs' | 'outputs',
): Option.Option<Palette.Type> =>
  Option.flatMap(
    Array.findFirst(design.boxes, (box) => box.id === port.box),
    (box) =>
      Option.flatMap(Palette.ofBox(expert, design.boxes, box.primitive), (primitive) =>
        Option.map(
          Array.findFirst(primitive[side], (candidate) => candidate.name === port.port),
          (found) => rename(box.id, primitive, found.type),
        ),
      ),
  );

/** Tells whether a box reaches another along wires, one wire after another from the box each enters, which a count of rounds as large as the number of the wires bounds, as every round that reaches a box more takes one wire more. */
const reaches = (wires: ReadonlyArray<Design.Wire>, from: string, to: string): boolean =>
  Array.reduce(Array.range(0, wires.length), [from], (reached) =>
    Array.dedupe([
      ...reached,
      ...wires.filter((wire) => reached.includes(wire.from.box)).map((wire) => wire.to.box),
    ]),
  ).includes(to);

/**
 * Solves the types of a design, by whether the checker elaborates the texts of Lean: unifies, wire by wire in the order they were drawn, the type the output port of each gives with the type its input port takes, every type parameter renamed by the id of its box, the boxes of a diagram of signals placed as `Palette.ofBox` places them. Gives the substitution that makes the types of every wire one; or the first wire whose types do not unify, with both types after the substitution of the wires before it; or the first wire that closes a loop of the wires before it through no delay, as a delay alone gives a value its input took at the step before rather than within the step, and a design of machines has none.
 *
 * A wire into or out of a box whose primitive or port the palette lacks, as in a design file written for a later theory, binds nothing, as the editor knows no type of it. Lean decides whether a design is typed, so a design this accepts and Lean refuses is refused.
 */
export const solve = (
  design: Design.Design,
  expert: boolean,
): Result.Result<Substitution, Refusal> =>
  Array.reduce<readonly [number, Design.Wire], Result.Result<Substitution, Refusal>>(
    Array.map(design.wires, (wire, index) => [index, wire] as const),
    Result.succeed(HashMap.empty()),
    (solved, [index, wire]) =>
      Result.flatMap(solved, (substitution): Result.Result<Substitution, Refusal> => {
        // The wires before it and itself, but every wire that leaves a delay, which no loop within a step runs through.
        const within = design.wires
          .slice(0, index + 1)
          .filter(
            (drawn) =>
              !design.boxes.some(
                (box) =>
                  box.id === drawn.from.box &&
                  Option.exists(
                    Palette.ofBox(expert, design.boxes, box.primitive),
                    (primitive) => primitive.delay,
                  ),
              ),
          );
        return within.includes(wire) && reaches(within, wire.to.box, wire.from.box)
          ? Result.fail({ _tag: 'Loop', wire })
          : Option.match(
              Option.all({
                from: typeOf(design, expert, wire.from, 'outputs'),
                to: typeOf(design, expert, wire.to, 'inputs'),
              }),
              {
                onNone: () => Result.succeed(substitution),
                onSome: ({ from, to }) =>
                  Option.match(unify(from, to, substitution), {
                    onNone: () =>
                      Result.fail({
                        _tag: 'Mismatch',
                        wire,
                        from: apply(substitution, from),
                        to: apply(substitution, to),
                      }),
                    onSome: Result.succeed,
                  }),
              },
            );
      }),
  );

/** Writes a type where it is an operand of another, in parentheses unless it is a variable, a type made of no other, a record, or a declaration applied to nothing. */
const formatOperand = (type: Palette.Type): string =>
  children(type).length === 0 || type._tag === 'Record' ? format(type) : `(${format(type)})`;

/** Writes a type as a person reads it: a type variable after a question mark, as Lean writes one it has yet to solve, a declaration before its arguments, a pair as a product, and a function from its parameters to its result. */
export const format = (type: Palette.Type): string =>
  Match.valueTags(type, {
    Variable: ({ name }) => `?${name}`,
    Rational: () => 'Rational',
    Boolean: () => 'Boolean',
    String: () => 'String',
    Unit: () => 'Unit',
    Product: ({ first, second }) => `${formatOperand(first)} × ${formatOperand(second)}`,
    Record: ({ fields }) =>
      `{ ${fields.map((field) => `${field.name}: ${format(field.type)}`).join(', ')} }`,
    Stream: ({ element }) => `Stream ${formatOperand(element)}`,
    Sequence: ({ element }) => `Sequence ${formatOperand(element)}`,
    Named: ({ name, arguments: types }) => [name, ...types.map(formatOperand)].join(' '),
    Function: ({ parameters, result }) =>
      [...parameters.map(formatOperand), format(result)].join(' → '),
  });

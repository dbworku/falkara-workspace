import { Array, Option, type Rational, Schema } from 'effect';

import * as Theory from '#src/Palette.theory';
import type { ValueEncoded } from '#src/Value.theory';

/** A type of a port or a parameter of a primitive as the theory states it, one case to each type term of the core of the translator. */
export type Type =
  | {
      readonly _tag: 'Variable';
      /** The name of the type parameter of the primitive, or of a box once the editor has renamed it. */
      readonly name: string;
    }
  | { readonly _tag: 'Rational' }
  | { readonly _tag: 'Boolean' }
  | { readonly _tag: 'String' }
  | { readonly _tag: 'Unit' }
  | {
      readonly _tag: 'Product';
      /** The type of the first component of a pair. */
      readonly first: Type;
      /** The type of the second component of a pair. */
      readonly second: Type;
    }
  | {
      readonly _tag: 'Record';
      /** The name of the declaration that presents the product by its fields. */
      readonly name: string;
      /** The fields of the product, in their order. */
      readonly fields: ReadonlyArray<{
        /** The name of the field. */
        readonly name: string;
        /** The type of the field. */
        readonly type: Type;
      }>;
    }
  | {
      readonly _tag: 'Stream';
      /** The type of every element of the infinite stream. */
      readonly element: Type;
    }
  | {
      readonly _tag: 'Sequence';
      /** The type of every element of the stream that may end. */
      readonly element: Type;
    }
  | {
      readonly _tag: 'Named';
      /** The name of the declaration of the theory, such as `MealyMachine`. */
      readonly name: string;
      /** The types the declaration is applied to, in the order of its parameters. */
      readonly arguments: ReadonlyArray<Type>;
    }
  | {
      readonly _tag: 'Function';
      /** The types of the parameters, in their order. */
      readonly parameters: ReadonlyArray<Type>;
      /** The type of what the function gives. */
      readonly result: Type;
    };

/** A schema of a type of a port or a parameter of a primitive as the theory states it, one case to each type term of the core of the translator. */
export const Type: Schema.Codec<Type> = Schema.Union([
  Schema.TaggedStruct('Variable', { name: Schema.String }),
  Schema.TaggedStruct('Rational', {}),
  Schema.TaggedStruct('Boolean', {}),
  Schema.TaggedStruct('String', {}),
  Schema.TaggedStruct('Unit', {}),
  Schema.TaggedStruct('Product', {
    first: Schema.suspend((): Schema.Codec<Type> => Type),
    second: Schema.suspend((): Schema.Codec<Type> => Type),
  }),
  Schema.TaggedStruct('Record', {
    name: Schema.String,
    fields: Schema.Array(
      Schema.Struct({ name: Schema.String, type: Schema.suspend((): Schema.Codec<Type> => Type) }),
    ),
  }),
  Schema.TaggedStruct('Stream', { element: Schema.suspend((): Schema.Codec<Type> => Type) }),
  Schema.TaggedStruct('Sequence', { element: Schema.suspend((): Schema.Codec<Type> => Type) }),
  Schema.TaggedStruct('Named', {
    name: Schema.String,
    arguments: Schema.Array(Schema.suspend((): Schema.Codec<Type> => Type)),
  }),
  Schema.TaggedStruct('Function', {
    parameters: Schema.Array(Schema.suspend((): Schema.Codec<Type> => Type)),
    result: Schema.suspend((): Schema.Codec<Type> => Type),
  }),
]);

/** A schema of a port or a parameter of a primitive: its name and the type of what it takes or gives. */
export const Port = Schema.Struct({
  /** The name of the port or the parameter, which a wire or a box names it by. */
  name: Schema.String,
  /** The type of what the port takes or gives, in the type parameters of the primitive. */
  type: Type,
});

/** A port or a parameter of a primitive. */
export type Port = typeof Port.Type;

/** A schema of a primitive of the theory as the editor offers it: what it is called, what it does, what a box of it takes and gives, and the texts that declare it. */
export const Primitive = Schema.Struct({
  /** The name of the primitive relative to the namespace of the package, which a box of the design file names it by. */
  name: Schema.String,
  /** The full name of the declaration of the theory, which the elaborator of Lean resolves. */
  declaration: Schema.String,
  /** What the palette and a box call the primitive. */
  title: Schema.String,
  /** What the primitive makes, in a sentence. */
  description: Schema.String,
  /** The names of the type parameters the types of the ports and the parameters are stated in, the state spaces of bundled kinds included. */
  typeParameters: Schema.Array(Schema.String),
  /** The input ports, from the top, each of which takes one wire. */
  inputs: Schema.Array(Port),
  /** The output ports, from the top. */
  outputs: Schema.Array(Port),
  /** What the primitive takes besides its inputs, set in the inspector. */
  parameters: Schema.Array(Port),
  /** Whether a box of the primitive is one the checker of production takes: one with no type parameter and no input, which gives a machine at its one output, `machine`, and whose every parameter takes a value, so that the kernel of Lean checks it without elaborating a text. */
  leaf: Schema.Boolean,
  /** Whether the primitive is the delay of a diagram of signals, which gives at every step what its input took at the step before, so that a loop of wires through it closes over a step rather than within one. */
  delay: Schema.Boolean,
  /** The ports and the parameters of a box of the primitive in a diagram of signals, as the compiler of the checker takes it as a leaf, where they differ from those of the primitive: for a primitive that takes no input and gives a machine alone, the inputs of the machine at `input`, its outputs at `output`, and beside its parameters the state its machine starts from, `state`, where that state holds more than nothing. */
  signals: Schema.optionalKey(
    Schema.Struct({
      /** The input ports, each of which takes the wire of one signal. */
      inputs: Schema.Array(Port),
      /** The output ports, each of which gives one signal. */
      outputs: Schema.Array(Port),
      /** The parameters, those of the primitive and those the checker reads besides. */
      parameters: Schema.Array(Port),
    }),
  ),
  /** The texts that declare the primitive. */
  source: Schema.Struct({
    /** The text of the definition in Lean. */
    lean: Schema.String,
    /** The signature of the counterpart in TypeScript. */
    effect: Schema.String,
  }),
});

/** A primitive of the theory as the editor offers it. */
export type Primitive = typeof Primitive.Type;

/** A schema of the structures of Mathlib that the operations belong to, which the palette groups them by: the field of the rational numbers, their linear order and decided equality, the Boolean algebra of the booleans, and the choice of a value by a boolean. */
export const OperationCategory = Schema.Literals([
  'field',
  'order',
  'booleanAlgebra',
  'conditional',
]);

/** A structure of Mathlib that an operation belongs to. */
export type OperationCategory = typeof OperationCategory.Type;

/** An operation upon signals as the editor offers it: its primitive, a box that takes its operands at its input ports and gives the value at `output`, the structure of Mathlib it belongs to, and the function that computes it, as the target Effect writes it. */
export type Operation = {
  /** The primitive of the operation. */
  readonly primitive: Primitive;
  /** The structure of Mathlib the operation belongs to, which the program `palette` writes from the theory. */
  readonly category: OperationCategory;
  /** The value of the operation at its operands, one to each input port of its primitive, in their order, each of the type of its port; the type takes every function the program `palette` writes, so a caller checks the operands against the ports. */
  readonly operate: (...operands: never) => Rational.Rational | boolean;
};

/**
 * The primitives the palette offers, in the order of their declarations in the theory: the Mealy machines of Simulation, their behavior, their steps, and the machines that a machine maps into or that two machines compose into, as `theory/Falkara/Simulation` states them and `@falkara/simulation` exports them. Every type is stated at the identity monad, the state space of a machine a type parameter of its own, as `MealyMachine<Input, Output, State>` of the package keeps it.
 *
 * The program `palette` writes them from the theory, `lake exe palette Simulation ../applications/editor/src/Palette.theory.ts ../applications/checker/assets/Simulation.export Falkara.Simulation.Coalgebra.MealyMachine` from `theory`, with the image of the checker: every primitive is a declaration of the theory, its input ports the arguments of a bundled kind, its parameters the other explicit arguments, and nothing else in the editor names a primitive.
 */
export { primitives } from '#src/Palette.theory';

/**
 * The plumbing of a diagram of signals: its inputs and its outputs, the delay, marked as such, and the pair of two signals and its components, each with the ports and the parameters that the compiler of the checker gives its kind. A diagram of signals wires them with the boxes of machines that a machine of a box takes its inputs from and gives its outputs to, and the checker compiles it into one machine, `theory/Checker/Design/Wiring.lean`; no declaration of the theory states them, so they have no text in Lean or Effect.
 */
export { plumbing } from '#src/Palette.theory';

/**
 * The operations upon signals: of the field of the rational numbers, the addition, the subtraction, the multiplication and the division, and of their order, the minimum and the maximum, each the function of Mathlib at the rational numbers, the division 0 where the divisor is 0, as Mathlib states it; the comparisons of two rational numbers, less than, at most and equal, each a boolean; of the Boolean algebra of the booleans, the conjunction, the disjunction and the negation, and the material implication, the exclusive or and the equivalence, the Heyting implication, the symmetric difference and the bi-implication of Mathlib; and If, which gives the first of two rational numbers where a boolean holds and the second where it does not. A box of an operation takes its operands at its input ports, `first` and `second` for two, and gives the value at `output`, and the checker compiles it into the machine of the function that applies the operation to them, `theory/Checker/Design/Wiring.lean`; its text in Lean is the operation at the operands, and its text in Effect the function that the target Effect writes for it, which a run computes it by.
 */
export { operations } from '#src/Palette.theory';

/** A derived form of a diagram of signals as the editor offers it: its primitive, a box whose input and output ports are the inputs and the outputs of its diagram, each by the id of its box there, and the boxes and the wires of the diagram that the box stands for, every value as the schema `Value` encodes it. */
export type Derived = {
  /** The primitive of the derived form. */
  readonly primitive: Primitive;
  /** The boxes of its diagram, each by its id, its primitive and the values of its parameters. */
  readonly boxes: ReadonlyArray<{
    readonly id: string;
    readonly primitive: string;
    readonly values: Readonly<Record<string, ValueEncoded>>;
  }>;
  /** The wires of its diagram. */
  readonly wires: ReadonlyArray<{
    readonly from: { readonly box: string; readonly port: string };
    readonly to: { readonly box: string; readonly port: string };
  }>;
};

/**
 * The derived forms of a diagram of signals, each a box that stands for a diagram of other boxes, as a derived form of a language stands for a phrase of its core: the accumulator, the running sum of a signal of rational numbers. The theory states them in `theory/Checker/Design/Derived.lean`, where the checker unfolds every derived box before it compiles a design, and the program `palette` writes them; `Design.unfold` unfolds them the same way in the editor, where a run and the action Expand need the boxes of their diagrams.
 */
export { derived } from '#src/Palette.theory';

/** The identity of the image of the theory that the checker of production holds, the hash of its bytes, as the program `palette` wrote the palette with it, which the checker gives at `/design/capabilities`: a checker of another image checks the designs against another theory. */
export { image } from '#src/Palette.theory';

/** Finds the primitive of a name, if the palette, the plumbing, the operations or the derived forms offer it. */
export const find = (name: string): Option.Option<Primitive> =>
  Array.findFirst(
    [
      ...Theory.primitives,
      ...Theory.plumbing,
      ...Theory.operations.map((operation) => operation.primitive),
      ...Theory.derived.map((form) => form.primitive),
    ],
    (primitive) => primitive.name === name,
  );

/** The primitives the palette offers, by whether the checker elaborates the texts of Lean: every primitive, the operations, the derived forms and the plumbing where it does, as the program `design` does in development, and otherwise only the primitives the checker of production takes, whose every parameter is a value, the operations, the derived forms, whose diagrams hold nothing else, and the plumbing. */
export const offered = (expert: boolean): ReadonlyArray<Primitive> => [
  ...Theory.primitives.filter((primitive) => expert || primitive.leaf),
  ...Theory.operations.map((operation) => operation.primitive),
  ...Theory.derived.map((form) => form.primitive),
  ...Theory.plumbing,
];

/** Tells whether boxes, by the names of their primitives, make a diagram of signals, by whether the checker elaborates the texts of Lean: always where it does not, as in production, where every design is a diagram of signals, even before a box of the plumbing is placed; and where it does, as the program `design` does in development, whether one of them is of the plumbing, an operation or a derived form, as only a diagram of signals has any. Its wires then carry signals, and a box of a machine takes and gives the signals of its machine, as `ofBox` gives it. */
export const isSignals = (
  expert: boolean,
  boxes: ReadonlyArray<{ readonly primitive: string }>,
): boolean =>
  !expert ||
  boxes.some((box) =>
    [
      ...Theory.plumbing,
      ...Theory.operations.map((operation) => operation.primitive),
      ...Theory.derived.map((form) => form.primitive),
    ].some((primitive) => primitive.name === box.primitive),
  );

/**
 * The primitive of a box among boxes, by its name, as the boxes place it, by whether the checker elaborates the texts of Lean, if the palette or the plumbing offers it.
 *
 * In a diagram of signals, `isSignals`, a box of a primitive that gives the ports of a box of signals, `signals`, takes and gives those, as the program `palette` writes them from the compiler of the checker. Every other box, and every box of a design of machines, takes and gives what its primitive does.
 */
export const ofBox = (
  expert: boolean,
  boxes: ReadonlyArray<{ readonly primitive: string }>,
  name: string,
): Option.Option<Primitive> =>
  Option.map(find(name), (primitive) =>
    primitive.signals === undefined || !isSignals(expert, boxes)
      ? primitive
      : {
          ...primitive,
          inputs: primitive.signals.inputs,
          outputs: primitive.signals.outputs,
          parameters: primitive.signals.parameters,
        },
  );

/** A schema of the modes of the editor, each a domain that a diagram is built in, whose boxes the palette alone offers while it is chosen, so that boxes of different domains never meet in one diagram: the signals of values, rational numbers and booleans, of machines and their runs, and the circuits of bits, the gates of the Boolean algebra of the booleans, the registers that the delay gives, and the circuits built of them. */
export const Mode = Schema.Literals(['signals', 'circuits']);

/** A mode of the editor. */
export type Mode = typeof Mode.Type;

/** The modes in the order the switches show them, each with its title, what it is in a few words, as its segment on the start screen says it under its title, and a sentence of what it is for, the title of that segment for the pointer and its description. */
export const modes: ReadonlyArray<{
  readonly mode: Mode;
  readonly title: string;
  readonly summary: string;
  readonly description: string;
}> = [
  {
    mode: 'signals',
    title: 'Signals',
    summary: 'Numbers, step by step',
    description: 'Values that change step by step: sums, delays and thresholds of numbers.',
  },
  {
    mode: 'circuits',
    title: 'Circuits',
    summary: 'Bits through gates',
    description: 'Bits through gates and registers: adders, multiplexers and parity.',
  },
];

/**
 * The mode a step before or after a mode in the order the switches show them, or the first or the last where the step goes past either end, as a slider stops at its ends.
 *
 * @param mode The mode the step starts from.
 * @param step -1 for the mode before, 1 for the mode after.
 */
export const modeBeside = (mode: Mode, step: -1 | 1): Mode => {
  const index = modes.findIndex((entry) => entry.mode === mode);
  return modes[Math.min(Math.max(index + step, 0), modes.length - 1)]?.mode ?? mode;
};

// Whether a type carries bits alone: a boolean, a type parameter, which a wire fixes, and a pair or a stream of such.
const isOfBits = (type: Type): boolean =>
  type._tag === 'Boolean' ||
  type._tag === 'Variable' ||
  (type._tag === 'Product' && isOfBits(type.first) && isOfBits(type.second)) ||
  (type._tag === 'Stream' && isOfBits(type.element));

/** Whether a primitive is a circuit, read from the types of its ports and its parameters as the theory states them, so that no file of the editor names a primitive: whether every one of them carries bits alone, as the plumbing, the operations of the Boolean algebra and the gates and adders built of them do. */
export const isCircuit = (primitive: Primitive): boolean =>
  [...primitive.inputs, ...primitive.outputs, ...primitive.parameters].every((port) =>
    isOfBits(port.type),
  );

/** Whether a mode offers a primitive: Circuits every circuit, `isCircuit`; Signals every primitive but the derived forms that are circuits, the gates and adders that only a circuit takes, while the plumbing and the Boolean algebra serve both. */
export const isOfMode = (mode: Mode, primitive: Primitive): boolean =>
  mode === 'circuits'
    ? isCircuit(primitive)
    : !(
        isCircuit(primitive) &&
        Theory.derived.some((form) => form.primitive.name === primitive.name)
      );

/** A schema of the categories the palette groups the primitives in: first the operations upon the signals of a diagram, which a diagram takes most, by the structure of Mathlib they belong to, and the derived forms built of them, then in the order a design flows the machines made from nothing but their parameters, the machines one machine is transformed into, the machines two machines compose into, the runs of a machine, whose output is a stream, then the product of the core, the pair and its components, and the rest of the plumbing of the signals of a diagram. */
export const Category = Schema.Literals([
  ...OperationCategory.literals,
  'derived',
  'machines',
  'transformations',
  'compositions',
  'runs',
  'product',
  'signals',
]);

/** A category the palette groups primitives in. */
export type Category = typeof Category.Type;

/** The categories in the order the palette shows them, each with its title. */
export const categories: ReadonlyArray<{ readonly category: Category; readonly title: string }> = [
  { category: 'field', title: 'Field' },
  { category: 'order', title: 'Order' },
  { category: 'booleanAlgebra', title: 'Boolean algebra' },
  { category: 'conditional', title: 'Conditional' },
  { category: 'derived', title: 'Derived' },
  { category: 'machines', title: 'Machines' },
  { category: 'transformations', title: 'Transformations' },
  { category: 'compositions', title: 'Compositions' },
  { category: 'runs', title: 'Runs' },
  { category: 'product', title: 'Product' },
  { category: 'signals', title: 'Signals' },
];

/** Whether a primitive matches a search: whether its title or the title of its category holds the search, without the spaces around it, in any case; every primitive matches an empty search. */
export const matches = (primitive: Primitive, search: string): boolean =>
  [
    primitive.title,
    categories.find(({ category }) => category === categoryOf(primitive))?.title ?? '',
  ].some((text) => text.toLowerCase().includes(search.trim().toLowerCase()));

/** The category of a primitive, as the theory states it, whatever ports a diagram of signals gives a box of it, so that no file of the editor names a primitive: of the plumbing, the product of the core where it is a declaration of the product of Mathlib, `Prod`, and the signals otherwise, the structure of Mathlib an operation belongs to, as the program `palette` writes it, the derived forms where it is one, else, read from the types of its ports, a run where an output is a stream, else by how many inputs it takes, a machine where none, a transformation where one, and a composition where more. */
export const categoryOf = (primitive: Primitive): Category => {
  // The primitive as the theory states it, a primitive the palette lacks as it is.
  const stated = Option.getOrElse(find(primitive.name), () => primitive);
  const operation = Theory.operations.find((operation) => operation.primitive.name === stated.name);
  return Theory.plumbing.some((plumbing) => plumbing.name === stated.name)
    ? stated.declaration.startsWith('Prod.')
      ? 'product'
      : 'signals'
    : operation !== undefined
      ? operation.category
      : Theory.derived.some((form) => form.primitive.name === stated.name)
        ? 'derived'
        : stated.outputs.some((port) => port.type._tag === 'Stream')
          ? 'runs'
          : stated.inputs.length === 0
            ? 'machines'
            : stated.inputs.length === 1
              ? 'transformations'
              : 'compositions';
};

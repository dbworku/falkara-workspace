import { Array, Option, Schema } from 'effect';

import * as Theory from '#src/Palette.theory';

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

/**
 * The primitives the palette offers, in the order of their declarations in the theory: the Mealy machines of Simulation, their behavior, their steps, and the machines that a machine maps into or that two machines compose into, as `theory/Falkara/Simulation` states them and `@falkara/simulation` exports them. Every type is stated at the identity monad, the state space of a machine a type parameter of its own, as `MealyMachine<Input, Output, State>` of the package keeps it.
 *
 * The program `palette` writes them from the theory, `lake exe palette Simulation ../applications/editor/src/Palette.theory.ts ../applications/checker/assets/Simulation.export Falkara.Simulation.Coalgebra.MealyMachine` from `theory`, with the image of the checker: every primitive is a declaration of the theory, its input ports the arguments of a bundled kind, its parameters the other explicit arguments, and nothing else in the editor names a primitive.
 */
export { primitives } from '#src/Palette.theory';

/**
 * The plumbing of a diagram of signals: its inputs and its outputs, the delay, and the pair of two signals and its components, each with the ports that the compiler of the checker gives its kind. A diagram of signals wires them with the boxes of machines that a machine of a box takes its inputs from and gives its outputs to, and the checker compiles it into one machine, `theory/Checker/Design/Wiring.lean`; no declaration of the theory states them, so they have no text in Lean or Effect.
 */
export { plumbing } from '#src/Palette.theory';

/** The identity of the image of the theory that the checker of production holds, the hash of its bytes, as the program `palette` wrote the palette with it, which the checker gives at `/design/capabilities`: a checker of another image checks the designs against another theory. */
export { image } from '#src/Palette.theory';

/** The names of every way that Lean refuses a design, as the program `palette` wrote the palette, which the schema of a refusal of `Diagnostics.theory.ts` reads. */
export { refusalKinds } from '#src/Palette.theory';

/** Finds the primitive of a name, if the palette or the plumbing offers it. */
export const find = (name: string): Option.Option<Primitive> =>
  Array.findFirst(
    [...Theory.primitives, ...Theory.plumbing],
    (primitive) => primitive.name === name,
  );

/** The primitives the palette offers, by whether the checker elaborates the texts of Lean: every primitive and the plumbing where it does, as the program `design` does in development, and otherwise the plumbing and only the primitives the checker of production takes, whose every parameter is a value. */
export const offered = (expert: boolean): ReadonlyArray<Primitive> => [
  ...Theory.primitives.filter((primitive) => expert || primitive.leaf),
  ...Theory.plumbing,
];

/** Tells whether boxes, by the names of their primitives, make a diagram of signals: whether one of them is of the plumbing, as only a diagram of signals has any. Its wires then carry signals, and a box of a machine takes and gives the signals of its machine, as `ofBox` gives it. */
export const isSignals = (boxes: ReadonlyArray<{ readonly primitive: string }>): boolean =>
  boxes.some((box) => Theory.plumbing.some((primitive) => primitive.name === box.primitive));

/**
 * The primitive of a box among boxes, by its name, as the boxes place it, if the palette or the plumbing offers it.
 *
 * In a diagram of signals a box of a primitive that takes no input and gives a machine alone, at its one output `machine`, is a box of signals, as the compiler of the checker takes it: it takes the inputs of its machine at the input `input` and gives its outputs at the output `output`, and takes besides its parameters the state its machine starts from, `state`, where that state holds more than nothing. Every other box, and every box of a design of machines, takes and gives what its primitive does.
 */
export const ofBox = (
  boxes: ReadonlyArray<{ readonly primitive: string }>,
  name: string,
): Option.Option<Primitive> =>
  Option.map(find(name), (primitive) => {
    const [output] = primitive.outputs;
    const [input, given, state] = output?.type._tag === 'Named' ? output.type.arguments : [];
    return !isSignals(boxes) ||
      primitive.inputs.length !== 0 ||
      primitive.outputs.length !== 1 ||
      output?.name !== 'machine' ||
      input === undefined ||
      given === undefined ||
      state === undefined
      ? primitive
      : {
          ...primitive,
          inputs: [{ name: 'input', type: input }],
          outputs: [{ name: 'output', type: given }],
          parameters: [
            ...primitive.parameters,
            ...(state._tag === 'Unit' ? [] : [{ name: 'state', type: state }]),
          ],
        };
  });

/** Tells whether a primitive is a delay: one of the plumbing that takes an input and gives at its output what a parameter of the same type gives it first, and its input at the step before thereafter, so that a loop of wires through it closes over a step rather than within one. */
export const isDelay = (primitive: Primitive): boolean =>
  Theory.plumbing.some((plumbing) => plumbing.name === primitive.name) &&
  primitive.inputs.length === 1 &&
  primitive.outputs.length === 1 &&
  primitive.outputs.some((output) =>
    primitive.parameters.some((parameter) =>
      Schema.toEquivalence(Type)(parameter.type, output.type),
    ),
  );

/** A schema of the categories the palette groups the primitives in, in the order a design flows: the machines made from nothing but their parameters, the machines one machine is transformed into, the machines two machines compose into, the runs of a machine, whose output is a stream, and the plumbing of the signals of a diagram. */
export const Category = Schema.Literals([
  'machines',
  'transformations',
  'compositions',
  'runs',
  'signals',
]);

/** A category the palette groups primitives in. */
export type Category = typeof Category.Type;

/** The categories in the order the palette shows them, each with its title. */
export const categories: ReadonlyArray<{ readonly category: Category; readonly title: string }> = [
  { category: 'machines', title: 'Machines' },
  { category: 'transformations', title: 'Transformations' },
  { category: 'compositions', title: 'Compositions' },
  { category: 'runs', title: 'Runs' },
  { category: 'signals', title: 'Signals' },
];

/** Whether a primitive matches a search: whether its title or the title of its category holds the search, without the spaces around it, in any case; every primitive matches an empty search. */
export const matches = (primitive: Primitive, search: string): boolean =>
  [
    primitive.title,
    categories.find(({ category }) => category === categoryOf(primitive))?.title ?? '',
  ].some((text) => text.toLowerCase().includes(search.trim().toLowerCase()));

/** The category of a primitive, read from the types of its ports as the theory states them, whatever ports a diagram of signals gives a box of it, so that no file of the editor names a primitive: the signals where it is of the plumbing, else a run where an output is a stream, else by how many inputs it takes, a machine where none, a transformation where one, and a composition where more. */
export const categoryOf = (primitive: Primitive): Category => {
  // The primitive as the theory states it, a primitive the palette lacks as it is.
  const stated = Option.getOrElse(find(primitive.name), () => primitive);
  return Theory.plumbing.some((plumbing) => plumbing.name === stated.name)
    ? 'signals'
    : stated.outputs.some((port) => port.type._tag === 'Stream')
      ? 'runs'
      : stated.inputs.length === 0
        ? 'machines'
        : stated.inputs.length === 1
          ? 'transformations'
          : 'compositions';
};

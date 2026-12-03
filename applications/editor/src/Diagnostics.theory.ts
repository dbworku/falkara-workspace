// Written by the design program from `Translator.Schema.diagnostics`, so every change by hand is lost when the design program runs.
import { Schema } from 'effect';

import * as Value from '#src/Value';

/** The names of every way that Lean refuses a design. */
export const refusalKinds = [
  'designJson',
  'unknownPrimitive',
  'unknownPort',
  'missingInput',
  'missingParameter',
  'cyclicDesign',
  'parameterSyntax',
  'parameterType',
  'wireMismatch',
  'undeterminedType',
  'kernelRefusal',
  'untranslatable',
  'designConstructor',
  'loopWithoutDelay',
  'notAPair',
  'noInput',
  'noOutput',
  'elaborationUnavailable',
] as const;

/** A refusal of a design: the way that Lean refuses it, the box, the port, and the parameter that it names where it names them, and its message. */
export const Refusal = Schema.Struct({
  /** The way that Lean refuses the design. */
  kind: Schema.Literals(refusalKinds),
  /** The id of the box that the refusal names, where it names one. */
  box: Schema.optionalKey(Schema.String),
  /** The name of the port of the box that the refusal names, the input port where it names a wire into it, where it names one. */
  port: Schema.optionalKey(Schema.String),
  /** The name of the parameter of the box that the refusal names, where it names one. */
  parameter: Schema.optionalKey(Schema.String),
  /** What Lean says of the refusal, for a person to read. */
  message: Schema.String,
});

/** A refusal of a design: the way that Lean refuses it, the box, the port, and the parameter that it names where it names them, and its message. */
export type Refusal = typeof Refusal.Type;

/** What the diagnostics say of a box that the kernel of Lean checks and the program `design` translates. */
export const Term = Schema.Struct({
  /** The term of the box in Lean, which the kernel checks. */
  lean: Schema.String,
  /** The expression of the box in Effect. */
  effect: Schema.String,
  /** The name that the program of the design binds the expression to and exports. */
  binding: Schema.String,
});

/** What the diagnostics say of a box that the kernel of Lean checks and the program `design` translates. */
export type Term = typeof Term.Type;

/** A function of the plumbing of a diagram of signals, which gives a value from its argument by its components: the argument itself, the first or the second component of what a selection gives, the pair of what two selections give, or the value of a constant box, whatever the argument. */
export type Selection =
  | { readonly _tag: 'Whole' }
  | {
      readonly _tag: 'First';
      /** The selection of whose value the first component is taken. */
      readonly of: Selection;
    }
  | {
      readonly _tag: 'Second';
      /** The selection of whose value the second component is taken. */
      readonly of: Selection;
    }
  | {
      readonly _tag: 'Pair';
      /** The selection of the first component of the pair. */
      readonly first: Selection;
      /** The selection of the second component of the pair. */
      readonly second: Selection;
    }
  | {
      readonly _tag: 'Constant';
      /** The id of the constant box whose value the selection gives. */
      readonly id: string;
    };

/** A function of the plumbing of a diagram of signals, which gives a value from its argument by its components: the argument itself, the first or the second component of what a selection gives, the pair of what two selections give, or the value of a constant box, whatever the argument. */
export const Selection: Schema.Codec<Selection> = Schema.Union([
  Schema.TaggedStruct('Whole', {}),
  Schema.TaggedStruct('First', { of: Schema.suspend((): Schema.Codec<Selection> => Selection) }),
  Schema.TaggedStruct('Second', { of: Schema.suspend((): Schema.Codec<Selection> => Selection) }),
  Schema.TaggedStruct('Pair', {
    first: Schema.suspend((): Schema.Codec<Selection> => Selection),
    second: Schema.suspend((): Schema.Codec<Selection> => Selection),
  }),
  Schema.TaggedStruct('Constant', { id: Schema.String }),
]);

/** A type of the values of a signal, as a target writes it apart from Lean: a rational number, a boolean, the one value, or the pair of the values of two types. */
export type ValueType =
  | { readonly _tag: 'Rational' }
  | { readonly _tag: 'Boolean' }
  | { readonly _tag: 'Unit' }
  | {
      readonly _tag: 'Pair';
      /** The type of the first component of the pair. */
      readonly first: ValueType;
      /** The type of the second component of the pair. */
      readonly second: ValueType;
    };

/** A type of the values of a signal, as a target writes it apart from Lean: a rational number, a boolean, the one value, or the pair of the values of two types. */
export const ValueType: Schema.Codec<ValueType> = Schema.Union([
  Schema.TaggedStruct('Rational', {}),
  Schema.TaggedStruct('Boolean', {}),
  Schema.TaggedStruct('Unit', {}),
  Schema.TaggedStruct('Pair', {
    first: Schema.suspend((): Schema.Codec<ValueType> => ValueType),
    second: Schema.suspend((): Schema.Codec<ValueType> => ValueType),
  }),
]);

/** A term of the grammar of the wiring of machines, which the checker compiles a diagram of signals into: the machine of a leaf box by its id, the identity machine, the machine of a function of the plumbing, two machines in series or side by side, and the feedback of a machine, with the type of the values that the plumbing carries, which a target writes the plumbing by. */
export type Wiring =
  | {
      readonly _tag: 'Box';
      /** The id of the leaf box whose machine the term is. */
      readonly id: string;
    }
  | {
      readonly _tag: 'Identity';
      /** The type of the values that the machine gives as it takes them. */
      readonly type: ValueType;
    }
  | {
      readonly _tag: 'OfFunction';
      /** The type of the inputs that the function of the plumbing takes. */
      readonly domain: ValueType;
      /** The function of the plumbing that the machine applies to every input. */
      readonly selection: Selection;
    }
  | {
      readonly _tag: 'Series';
      /** The machine whose outputs the second takes as its inputs. */
      readonly first: Wiring;
      /** The machine that takes the outputs of the first. */
      readonly second: Wiring;
    }
  | {
      readonly _tag: 'Parallel';
      /** The machine of the first components of the inputs and the outputs. */
      readonly first: Wiring;
      /** The machine of the second components of the inputs and the outputs. */
      readonly second: Wiring;
    }
  | {
      readonly _tag: 'Feedback';
      /** The machine whose second part of every output is fed back as the second part of its next input. */
      readonly body: Wiring;
    };

/** A term of the grammar of the wiring of machines, which the checker compiles a diagram of signals into: the machine of a leaf box by its id, the identity machine, the machine of a function of the plumbing, two machines in series or side by side, and the feedback of a machine, with the type of the values that the plumbing carries, which a target writes the plumbing by. */
export const Wiring: Schema.Codec<Wiring> = Schema.Union([
  Schema.TaggedStruct('Box', { id: Schema.String }),
  Schema.TaggedStruct('Identity', { type: ValueType }),
  Schema.TaggedStruct('OfFunction', { domain: ValueType, selection: Selection }),
  Schema.TaggedStruct('Series', {
    first: Schema.suspend((): Schema.Codec<Wiring> => Wiring),
    second: Schema.suspend((): Schema.Codec<Wiring> => Wiring),
  }),
  Schema.TaggedStruct('Parallel', {
    first: Schema.suspend((): Schema.Codec<Wiring> => Wiring),
    second: Schema.suspend((): Schema.Codec<Wiring> => Wiring),
  }),
  Schema.TaggedStruct('Feedback', { body: Schema.suspend((): Schema.Codec<Wiring> => Wiring) }),
]);

/** The state that a term of the wiring starts from: the one state of a machine of a function or of an identity machine, the state of a leaf box or the initial value of a delay box by its id, or the pair of two states. */
export type State =
  | { readonly _tag: 'Unit' }
  | {
      readonly _tag: 'Box';
      /** The id of the leaf box whose state it is. */
      readonly id: string;
    }
  | {
      readonly _tag: 'Delay';
      /** The id of the delay box whose initial value it is. */
      readonly id: string;
    }
  | {
      readonly _tag: 'Pair';
      /** The first state of the pair. */
      readonly first: State;
      /** The second state of the pair. */
      readonly second: State;
    };

/** The state that a term of the wiring starts from: the one state of a machine of a function or of an identity machine, the state of a leaf box or the initial value of a delay box by its id, or the pair of two states. */
export const State: Schema.Codec<State> = Schema.Union([
  Schema.TaggedStruct('Unit', {}),
  Schema.TaggedStruct('Box', { id: Schema.String }),
  Schema.TaggedStruct('Delay', { id: Schema.String }),
  Schema.TaggedStruct('Pair', {
    first: Schema.suspend((): Schema.Codec<State> => State),
    second: Schema.suspend((): Schema.Codec<State> => State),
  }),
]);

/** The run of a diagram of signals that Lean accepts: the term that the checker compiles it into, the state that the term starts from, the input boxes in the order of the product of the inputs, and the first values of its outputs, which the kernel of Lean computes, against which a run of the term is checked. */
export const Run = Schema.Struct({
  /** The term of the wiring that the diagram compiles into. */
  term: Wiring,
  /** The state that the term starts from. */
  state: State,
  /** The ids of the input boxes, in the order of the product of the inputs. */
  inputs: Schema.Array(Schema.String),
  /** The first values of the outputs of the diagram, as the kernel of Lean computes them. */
  outputs: Schema.Array(Value.Value),
});

/** The run of a diagram of signals that Lean accepts: the term that the checker compiles it into, the state that the term starts from, the input boxes in the order of the product of the inputs, and the first values of its outputs, which the kernel of Lean computes, against which a run of the term is checked. */
export type Run = typeof Run.Type;

/** The diagnostics of a design, which the program `design` writes and the checker answers alike: whether Lean accepts the design, every refusal, the type and the term of every box that Lean checks, by the id of the box, and the run of a diagram of signals that Lean accepts. */
export const Diagnostics = Schema.Struct({
  /** The name of the design, which the name of its file gives. */
  design: Schema.String,
  /** Whether Lean accepts the design, which it does where it refuses no part of it. */
  accepted: Schema.Boolean,
  /** The refusals of the design, in the order that Lean meets them. */
  refusals: Schema.Array(Refusal),
  /** The type in Lean of the term of every box that the kernel of Lean checks, by the id of the box. */
  types: Schema.Record(Schema.String, Schema.String),
  /** What the diagnostics say of every box that the kernel of Lean checks and the program `design` translates, by the id of the box. */
  terms: Schema.Record(Schema.String, Term),
  /** The run of a diagram of signals that Lean accepts, none for a design and for a refused diagram. */
  run: Schema.optionalKey(Run),
});

/** The diagnostics of a design, which the program `design` writes and the checker answers alike: whether Lean accepts the design, every refusal, the type and the term of every box that Lean checks, by the id of the box, and the run of a diagram of signals that Lean accepts. */
export type Diagnostics = typeof Diagnostics.Type;

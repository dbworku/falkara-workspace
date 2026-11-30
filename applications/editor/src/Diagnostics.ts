import { Effect, Schema } from 'effect';

import * as Palette from '#src/Palette';
import * as Value from '#src/Value';

/** A schema of the ways Lean refuses a design, by the names that the translator gives them as it writes the palette, so that the editor reads every refusal the theory makes and no other. */
export const Kind = Schema.Literals(Palette.refusalKinds);

/** A way the translator refuses a design. */
export type Kind = typeof Kind.Type;

/** A schema of a refusal of a design by the translator: the way it refuses, the box, the port and the parameter it names where it names them, and what it says. */
export const Refusal = Schema.Struct({
  /** The way the translator refuses the design. */
  kind: Kind,
  /** The id of the box the refusal names, if it names one. */
  box: Schema.optionalKey(Schema.String),
  /** The name of the port of the box the refusal names, the input port where it names a wire into it, if it names one. */
  port: Schema.optionalKey(Schema.String),
  /** The name of the parameter of the box the refusal names, if it names one. */
  parameter: Schema.optionalKey(Schema.String),
  /** What the translator says of the refusal, for a person to read. */
  message: Schema.String,
});

/** A refusal of a design by the translator. */
export type Refusal = typeof Refusal.Type;

/** A schema of the term of a box as the translator writes it: the term the kernel of Lean checked, the expression of Effect the translator writes for it, and the name the program of the design binds the expression to. */
export const Term = Schema.Struct({
  /** The term of the box in Lean, which the kernel checked. */
  lean: Schema.String,
  /** The expression of the box in Effect, which the translator writes from the term. */
  effect: Schema.String,
  /** The name the program of the design binds the expression to and exports. */
  binding: Schema.String,
});

/** The term of a box as the translator writes it. */
export type Term = typeof Term.Type;

/** A function of the plumbing of a diagram of signals, which gives a value from its argument by its components: the argument itself, the first or the second component of what a selection gives, or the pair of what two selections give. */
export type Selection =
  | { readonly _tag: 'Whole' }
  | {
      readonly _tag: 'First';
      /** The selection whose value the first component is taken of. */
      readonly of: Selection;
    }
  | {
      readonly _tag: 'Second';
      /** The selection whose value the second component is taken of. */
      readonly of: Selection;
    }
  | {
      readonly _tag: 'Pair';
      /** The selection of the first component of the pair. */
      readonly first: Selection;
      /** The selection of the second component of the pair. */
      readonly second: Selection;
    };

/** A schema of a function of the plumbing of a diagram of signals, as the checker writes it in the run of a diagram. */
export const Selection: Schema.Codec<Selection> = Schema.Union([
  Schema.TaggedStruct('Whole', {}),
  Schema.TaggedStruct('First', { of: Schema.suspend((): Schema.Codec<Selection> => Selection) }),
  Schema.TaggedStruct('Second', { of: Schema.suspend((): Schema.Codec<Selection> => Selection) }),
  Schema.TaggedStruct('Pair', {
    first: Schema.suspend((): Schema.Codec<Selection> => Selection),
    second: Schema.suspend((): Schema.Codec<Selection> => Selection),
  }),
]);

/** A term of the grammar of the wiring of machines, which the checker compiles a diagram of signals into: the machine of a leaf box by its id, the identity machine, the machine of a function of the plumbing, two machines in series or side by side, and the feedback of a machine. */
export type Wiring =
  | {
      readonly _tag: 'Box';
      /** The id of the leaf box whose machine the term is. */
      readonly id: string;
    }
  | { readonly _tag: 'Identity' }
  | {
      readonly _tag: 'OfFunction';
      /** The function of the plumbing the machine applies to every input. */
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

/** A schema of a term of the grammar of the wiring of machines, as the checker writes it in the run of a diagram, without its types. */
export const Wiring: Schema.Codec<Wiring> = Schema.Union([
  Schema.TaggedStruct('Box', { id: Schema.String }),
  Schema.TaggedStruct('Identity', {}),
  Schema.TaggedStruct('OfFunction', { selection: Selection }),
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

/** The state a term of the wiring starts from: the one state of a machine of a function or of an identity machine, the state of a leaf box or the initial value of a delay box by its id, or the pair of two states. */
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

/** A schema of the state a term of the wiring starts from, as the checker writes it in the run of a diagram. */
export const State: Schema.Codec<State> = Schema.Union([
  Schema.TaggedStruct('Unit', {}),
  Schema.TaggedStruct('Box', { id: Schema.String }),
  Schema.TaggedStruct('Delay', { id: Schema.String }),
  Schema.TaggedStruct('Pair', {
    first: Schema.suspend((): Schema.Codec<State> => State),
    second: Schema.suspend((): Schema.Codec<State> => State),
  }),
]);

/** A schema of the run of a diagram of signals that Lean accepts: the term the checker compiled it into, the state the term starts from, the input boxes in the order of the product of the inputs, and the first values of its outputs, which the kernel of Lean computed, against which a run of the term is checked. */
export const Run = Schema.Struct({
  /** The term of the wiring the diagram compiles into. */
  term: Wiring,
  /** The state the term starts from. */
  state: State,
  /** The ids of the input boxes, in the order of the product of the inputs. */
  inputs: Schema.Array(Schema.String),
  /** The first values of the outputs of the diagram, as the kernel of Lean computed them. */
  outputs: Schema.Array(Value.Value),
});

/** The run of a diagram of signals that Lean accepts. */
export type Run = typeof Run.Type;

/**
 * A schema of the diagnostics of a design, the file `<Name>.design.diagnostics.json` or `<Name>.wiring.diagnostics.json` that the mode `design` of the translator writes, which the checker of production answers alike: whether Lean accepts the design, every refusal, the type and the term of every box it elaborated, by the id of the box, and the run of a diagram of signals that Lean accepts.
 *
 * A file without `terms`, as the translator wrote before it wrote terms and the checker of production writes, which holds no text of Lean or Effect, reads as one that gives no term.
 */
export const Diagnostics = Schema.Struct({
  /** The name of the design, which the name of its file gives. */
  design: Schema.String,
  /** Whether Lean accepts the design, so that the translator wrote its program. */
  accepted: Schema.Boolean,
  /** The refusals of the design, in the order the translator met them. */
  refusals: Schema.Array(Refusal),
  /** The type in Lean of the term of every box the translator elaborated, by the id of the box. */
  types: Schema.Record(Schema.String, Schema.String),
  /** The term of every box the kernel of Lean checked, by the id of the box. */
  terms: Schema.Record(Schema.String, Term).pipe(Schema.withDecodingDefaultKey(Effect.succeed({}))),
  /** The run of a diagram of signals that Lean accepts; none for a design of machines or one that Lean refuses. */
  run: Schema.optionalKey(Run),
});

/** The diagnostics of a design. */
export type Diagnostics = typeof Diagnostics.Type;

/** A schema of the diagnostics of a design as the JSON text the translator writes. */
export const DiagnosticsJson = Schema.fromJsonString(Diagnostics);

/** The diagnostics a JSON text holds; or a failure with the reason when the text is not JSON or not diagnostics. */
export const fromJson = Schema.decodeExit(DiagnosticsJson);

/** A schema of the first elements of every stream of the program of a design, each as Lean writes a value of its type, by the id of the box whose binding is the stream. */
export const Outputs = Schema.Record(Schema.String, Schema.Array(Schema.String));

/** The first elements of every stream of the program of a design. */
export type Outputs = typeof Outputs.Type;

/** A schema of what the development server answers to a check of a design, at `/design/check`, and to a run, at `/design/run`: the diagnostics of the design, and for a run the first elements of every stream of its program, none where Lean refuses the design, as it has no program. */
export const Answer = Schema.Struct({
  /** The diagnostics the translator wrote of the design. */
  diagnostics: Diagnostics,
  /** The first elements of every stream of the program, by the id of the box, where the design was run. */
  outputs: Schema.NullOr(Outputs),
});

/** What the development server answers to a check or a run of a design. */
export type Answer = typeof Answer.Type;

/** A schema of what the development server answers as its JSON text. */
export const AnswerJson = Schema.fromJsonString(Answer);

/** A schema of what a checker answers to a check or a run of a design: the answer of the development server, or the diagnostics alone, as the checker of production answers, which runs no program of a design. */
export const Answered = Schema.Union([Answer, Diagnostics]);

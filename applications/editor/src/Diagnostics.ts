import { Effect, Schema } from 'effect';

/** A schema of the ways the translator refuses a design, by the names its `Refusal` gives them. */
export const Kind = Schema.Literals([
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
]);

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

/**
 * A schema of the diagnostics of a design, the file `<Name>.design.diagnostics.json` that the mode `design` of the translator writes: whether Lean accepts the design, every refusal, and the type and the term of every box it elaborated, by the id of the box.
 *
 * A file without `terms`, as the translator wrote before it wrote terms, reads as one that gives no term.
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

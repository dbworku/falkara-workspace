import { Effect, Schema } from 'effect';

import * as Theory from '#src/Diagnostics.theory';

/** The names of every way that Lean refuses a design, `DesignRefusal.kinds` of the theory, which the schema of a refusal reads, so that the editor and the theory never drift. */
export { refusalKinds } from '#src/Diagnostics.theory';

/**
 * A schema of a refusal of a design by Lean: the way it refuses, one of `refusalKinds`, the box, the port and the parameter it names where it names them, and what it says.
 *
 * The theory states the diagnostics once, in `theory/Design/Schema.lean`, and the program `design` writes their schemas into `Diagnostics.theory.ts`, `lake exe design schemas ../applications/editor/src` from `theory`, so that the editor reads what Lean writes and no other.
 */
export { Refusal } from '#src/Diagnostics.theory';

/** A schema of the term of a box as Lean writes it: the term the kernel of Lean checked, the expression of Effect the program `design` writes for it, and the name the program of the design binds the expression to. */
export { Term } from '#src/Diagnostics.theory';

/** A schema of a function of the plumbing of a diagram of signals, as the checker writes it in the run of a diagram. */
export { Selection } from '#src/Diagnostics.theory';

/** A schema of a term of the grammar of the wiring of machines, as the checker writes it in the run of a diagram, without its types. */
export { Wiring } from '#src/Diagnostics.theory';

/** A schema of the state a term of the wiring starts from, as the checker writes it in the run of a diagram. */
export { State } from '#src/Diagnostics.theory';

/** A schema of the run of a diagram of signals that Lean accepts, against whose first outputs a run of its term is checked. */
export { Run } from '#src/Diagnostics.theory';

/**
 * A schema of the diagnostics of a design, the file `<Name>.design.diagnostics.json` or `<Name>.wiring.diagnostics.json` that the program `design` writes, which the checker of production answers alike, as the theory states them.
 *
 * A file without `terms`, as the program `design` wrote before it wrote terms, reads as one that gives no term.
 */
export const Diagnostics = Schema.Struct({
  ...Theory.Diagnostics.fields,
  terms: Theory.Diagnostics.fields.terms.pipe(Schema.withDecodingDefaultKey(Effect.succeed({}))),
});

/** The diagnostics of a design. */
export type Diagnostics = typeof Diagnostics.Type;

/** A schema of the diagnostics of a design as the JSON text the program `design` writes. */
export const DiagnosticsJson = Schema.fromJsonString(Diagnostics);

/** The diagnostics a JSON text holds; or a failure with the reason when the text is not JSON or not diagnostics. */
export const fromJson = Schema.decodeExit(DiagnosticsJson);

/** A schema of the first elements of every stream of the program of a design, each as Lean writes a value of its type, by the id of the box whose binding is the stream. */
export const Outputs = Schema.Record(Schema.String, Schema.Array(Schema.String));

/** The first elements of every stream of the program of a design. */
export type Outputs = typeof Outputs.Type;

/** A schema of what the development server answers to a check of a design, at `/design/check`, and to a run, at `/design/run`: the diagnostics of the design, and for a run the first elements of every stream of its program, none where Lean refuses the design, as it has no program. */
export const Answer = Schema.Struct({
  /** The diagnostics the program `design` wrote of the design. */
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

/** A schema of what a checker answers, at `/design/program`, where Lean accepts a design: its program and the test of the program, as the program `design` writes them, the test none where the design has no stream, with the path of the program without its extension, such as `Accumulator.wiring`, which the test imports it by, so that the files are named `<module>.ts` and `<module>.test.ts`. */
export const Program = Schema.Struct({
  /** The path of the program without its extension, as the test imports it. */
  module: Schema.String,
  /** The program of the design. */
  program: Schema.String,
  /** The test of the program, none where the design has no stream. */
  test: Schema.NullOr(Schema.String),
});

/** The program of a design and its test, as a checker gives them. */
export type Program = typeof Program.Type;

/** A schema of what a checker answers, at `/design/program` with the status 422, where it gives a design no program: the diagnostics that say why. */
export const ProgramRefused = Schema.TaggedStruct('ProgramRefused', {
  /** The diagnostics of the design. */
  diagnostics: Diagnostics,
});

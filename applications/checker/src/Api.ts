import { CheckerUnavailable, ImageRejected, ProgramRefused } from '@falkara/kernel';
import { Effect, Schema } from 'effect';
import { HttpApi, HttpApiEndpoint, HttpApiGroup, HttpApiSchema } from 'effect/http-api';

/** The kernel of Lean refused the image of the theory the checker holds, or could not be instantiated, crashed, or answered otherwise than its protocol says, each with its reason and answered with 503, and gives a diagram of signals no program, with its diagnostics and answered with 422, as the kernel states them. */
export { CheckerUnavailable, ImageRejected, ProgramRefused };

/** A schema of what the checker offers the editor: it checks a design, runs it, and gives its program, it elaborates no text of Lean, as an expert mode would need, and the identity of the image it holds, which the editor compares with the one its palette was written from. */
export const Capabilities = Schema.Struct({
  /** The checker checks a design. */
  check: Schema.Literal(true),
  /** The checker runs a design, as its diagnostics give the outputs that the kernel of Lean computed. */
  run: Schema.Literal(true),
  /** The checker gives the program of a diagram of signals and its test. */
  program: Schema.Literal(true),
  /** The checker elaborates no text of Lean. */
  expert: Schema.Literal(false),
  /** The identity of the image the checker holds, the hash of its bytes in hexadecimal. */
  image: Schema.String,
});

/** A schema of the name of a design, which the checker reads the design file under and names the design by: a letter, then letters, digits and underscores, 64 at most, so that it is a name of a file and holds no dot, `Design` where the request names none. */
const Name = Schema.String.check(Schema.isPattern(/^[A-Za-z][A-Za-z0-9_]{0,63}$/)).pipe(
  Schema.withDecodingDefaultKey(Effect.succeed('Design')),
);

/** A schema of a design file as the editor posts it, JSON, which the checker reads as it is. */
const DesignFile = Schema.Uint8Array.pipe(
  HttpApiSchema.asUint8Array({ contentType: 'application/json' }),
);

/** A schema of the program of a design and its test, the texts that the program `design` writes, with the path of the program without its extension, `<Name>.wiring` for a diagram of signals, which the test imports it by, so that the files are named `<module>.ts` and `<module>.test.ts`. */
export const Program = Schema.Struct({
  /** The path of the program without its extension, as the test imports it. */
  module: Schema.String,
  /** The program of the design. */
  program: Schema.String,
  /** The test of the program. */
  test: Schema.String,
});

/** The paths of the checker under `/design`, beside the editor on its domain. */
export class Design extends HttpApiGroup.make('design')
  .add(
    HttpApiEndpoint.get('capabilities', '/capabilities', {
      success: Capabilities,
      error: [ImageRejected, CheckerUnavailable],
    }),
    HttpApiEndpoint.post('check', '/check', {
      query: { name: Name },
      payload: DesignFile,
      success: Schema.Json,
      error: [ImageRejected, CheckerUnavailable],
    }),
    HttpApiEndpoint.post('run', '/run', {
      query: { name: Name },
      payload: DesignFile,
      success: Schema.Json,
      error: [ImageRejected, CheckerUnavailable],
    }),
    HttpApiEndpoint.post('program', '/program', {
      query: { name: Name },
      payload: DesignFile,
      success: Program,
      error: [ProgramRefused, ImageRejected, CheckerUnavailable],
    }),
  )
  .prefix('/design') {}

/** The API of the checker. */
export class Api extends HttpApi.make('checker').add(Design) {}

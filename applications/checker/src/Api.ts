import { Effect, Schema } from 'effect';
import { HttpApi, HttpApiEndpoint, HttpApiGroup, HttpApiSchema } from 'effect/http-api';

/** The kernel of Lean refused the image of the theory the checker holds, for a reason, so that the checker checks no design until the image changes. */
export class ImageRejected extends Schema.TaggedError<
  ImageRejected,
  { readonly brand: unique symbol }
>()(
  'ImageRejected',
  {
    /** What the checker says of the refusal, for a person to read. */
    reason: Schema.String,
  },
  { httpApiStatus: 503 },
) {}

/** The checker could not be instantiated, crashed, or answered otherwise than its protocol says, for a reason; the next request instantiates it anew. */
export class CheckerUnavailable extends Schema.TaggedError<
  CheckerUnavailable,
  { readonly brand: unique symbol }
>()(
  'CheckerUnavailable',
  {
    /** What went wrong, for a person to read. */
    reason: Schema.String,
  },
  { httpApiStatus: 503 },
) {}

/** A schema of what the checker offers the editor: it checks a design and runs it, it elaborates no text of Lean, as an expert mode would need, and the identity of the image it holds, which the editor compares with the one its palette was written from. */
export const Capabilities = Schema.Struct({
  /** The checker checks a design. */
  check: Schema.Literal(true),
  /** The checker runs a design, as its diagnostics give the outputs that the kernel of Lean computed. */
  run: Schema.Literal(true),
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
  )
  .prefix('/design') {}

/** The API of the checker. */
export class Api extends HttpApi.make('checker').add(Design) {}

import { Context, Effect, Layer, Option, Schema } from 'effect';
import { HttpClient, HttpClientResponse } from 'effect/http';

/** A schema of what the checker beside the editor offers, as it answers `/design/capabilities`: whether it checks a design and runs it, whether it elaborates the texts of Lean, as the program `design` does in development and the checker of production does not, and the identity of the image of the theory it holds. */
export const Offer = Schema.Struct({
  /** Whether the checker checks a design. */
  check: Schema.Boolean,
  /** Whether the checker runs a design. */
  run: Schema.Boolean,
  /** Whether the checker gives the program of a design and the test of the program, none where it is older than the path that gives them, and so gives none. */
  program: Schema.optionalKey(Schema.Boolean),
  /** Whether the checker elaborates the texts of Lean, so that a parameter may be written in Lean and the palette offers every primitive. */
  expert: Schema.Boolean,
  /** The identity of the image of the theory the checker holds, which the editor compares with the one its palette was written from. */
  image: Schema.String,
});

/** What the checker beside the editor offers. */
export type Offer = typeof Offer.Type;

/** What the checker beside the editor offers, asked once as the editor starts: the page offers what the deployment can do, by observation, with no flag of the build. */
export class Capabilities extends Context.Service<
  Capabilities,
  {
    /** What the checker offers, or nothing where none answers: the static site answers 404 where no checker is deployed, a checker that cannot check answers 503, and a request may fail on the network. */
    readonly read: Effect.Effect<Option.Option<Offer>>;
  }
>()('editor/Capabilities') {
  /** What the checker of the same origin offers, by a request to `/design/capabilities` over the HTTP client of Effect, whose answer must have a status of success and be an offer. */
  static readonly layer = Layer.effect(
    Capabilities,
    Effect.gen(function* () {
      const client = (yield* HttpClient.HttpClient).pipe(HttpClient.filterStatusOk);
      return Capabilities.of({
        read: client
          .get('/design/capabilities')
          .pipe(Effect.flatMap(HttpClientResponse.schemaBodyJson(Offer)), Effect.option),
      });
    }),
  );

  /** What a test gives in place of the checker: an offer, or nothing as where no checker answers. */
  static readonly layerTest = (offer: Option.Option<Offer>) =>
    Layer.succeed(Capabilities)(Capabilities.of({ read: Effect.succeed(offer) }));
}

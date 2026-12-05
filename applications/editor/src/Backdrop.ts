import * as stylex from '@stylexjs/stylex';
import { Clock, Duration, Effect, Option, Queue, Schema, Stream } from 'effect';
import { Component, Mount, UiSchema } from 'effect/ui';
import { Html } from 'effect/ui/html';

import * as Palette from '#src/Palette';
import { styled } from '#src/Styled';

/** How long the living background takes to come in once it is ready, and to leave with the start screen. */
export const fade = Duration.millis(300);

/** How long the hues of the background take to shift to those of a mode chosen. */
const shift = Duration.millis(600);

/** How many times smaller on each side the field is drawn than the window it fills, which the browser scales up as it composes the page: the field is soft color with no edge or detail, so a quarter of the size looks the same and the GPU draws a sixteenth of the pixels for every frame. */
const reduction = 4;

/** The colors the living background drifts through, as the scheme the canvas is drawn in gives them: the ground it rests on, the warm paper and the two hues of the mode close to it. */
interface Colors {
  readonly ground: string;
  readonly paper: string;
  readonly first: string;
  readonly second: string;
}

/** The styles of the living background, every color from `stylex.env`. */
const styles = stylex.create({
  // The background lies under everything on the canvas and takes no pointer, strongest in the middle and falling off to the plain ground at the edges of the panel, so that the palette and the inspector meet the ground they meet on a canvas with boxes. Its element carries the colors it drifts through in properties that paint nothing on it, the color of its text, its caret, the decoration of its text and its outline, which the browser resolves in the scheme of the canvas, and eases the two hues of the mode into those of another over `shift`, at once where the person asks for less motion.
  backdrop: {
    position: 'absolute',
    inset: 0,
    overflow: 'hidden',
    pointerEvents: 'none',
    // Centred on the question of the start screen where it says where that lies, `--question-y`, so that the question sits in its brightest, calmest part.
    maskImage:
      'radial-gradient(50% 50% at 50% var(--question-y, 50%), black 30%, transparent 100%)',
    color: stylex.env.color.driftPaper,
    outlineColor: stylex.env.color.ground,
    outlineStyle: 'none',
    transitionDuration: { default: '600ms', '@media (prefers-reduced-motion: reduce)': '0s' },
    transitionProperty: 'caret-color, text-decoration-color',
    transitionTimingFunction: 'ease-in-out',
  },
  // The hues of Signals: the rose of the field and the sky of the order.
  signals: {
    caretColor: stylex.env.color.driftField,
    textDecorationColor: stylex.env.color.driftOrder,
  },
  // The hues of Circuits: the olive of the Boolean algebra and the green of signals.
  circuits: {
    caretColor: stylex.env.color.driftBooleanAlgebra,
    textDecorationColor: stylex.env.color.driftSignals,
  },
});

// The colors the element of the background carries, resolved in the scheme the canvas is drawn in now, midway through a shift of the mode as it is.
const colorsOf = (node: HTMLElement): Colors => {
  const style = getComputedStyle(node);
  return {
    ground: style.outlineColor,
    paper: style.color,
    first: style.caretColor,
    second: style.textDecorationColor,
  };
};

// The palette of the field: the ground, then the drift colors, so that the field blends between the ground and colors close to it and never leaves the band they span.
const stopsOf = ({ ground, paper, first, second }: Colors) => [
  { color: ground, position: 0 },
  { color: paper, position: 0.35 },
  { color: first, position: 0.65 },
  { color: second, position: 1 },
];

// The next frame the browser draws.
const nextFrame = Effect.callback<void>((resume) => {
  const frame = requestAnimationFrame(() => resume(Effect.void));
  return Effect.sync(() => cancelAnimationFrame(frame));
});

/** The id of the one component of the field, which a change of the scheme updates. */
const fieldId = 'drift';

/**
 * The field of the background: the mesh gradient of the `shaders` package, a few large swaths of soft color that wander from their places and blend into each other with no edge, a whole drift taking some 25 seconds, turning slightly about the middle; still where the person asks for less motion, a single frame of it.
 *
 * @param colors The colors it drifts through.
 * @param still Whether it is drawn as one still frame.
 */
const presetOf = (colors: Colors, still: boolean) => ({
  components: [
    {
      type: 'MeshGradient',
      id: fieldId,
      props: {
        stops: stopsOf(colors),
        count: 4,
        smoothness: 4,
        variation: 0,
        swirl: 0.15,
        drift: 0.6,
        wrapping: 0,
        speed: still ? 0 : 0.5,
        seed: 7,
      },
    },
  ],
});

// Waits for the first paint and the turn after it, so that nothing of the background delays the editor becoming usable.
const afterFirstPaint = Effect.callback<void>((resume) => {
  const frame = requestAnimationFrame(() => {
    setTimeout(() => resume(Effect.void), 0);
  });
  return Effect.sync(() => cancelAnimationFrame(frame));
});

// Every change of the scheme the canvas is drawn in: the choice the editor sets on the root, and the scheme of the system it follows until a choice is made.
const schemeChanges = Stream.callback<void>((queue) =>
  Effect.acquireRelease(
    Effect.sync(() => {
      const offer = () => {
        Queue.offerUnsafe(queue, undefined);
      };
      const observer = new MutationObserver(offer);
      observer.observe(document.documentElement, { attributeFilter: ['data-scheme'] });
      const system = matchMedia('(prefers-color-scheme: dark)');
      system.addEventListener('change', offer);
      return { observer, system, offer };
    }),
    ({ observer, system, offer }) =>
      Effect.sync(() => {
        observer.disconnect();
        system.removeEventListener('change', offer);
      }),
  ),
);

// Every time the tab is hidden or shown again, whether it is hidden; made where the background is drawn, as the document exists only in the browser.
const hiddenChanges = () =>
  Stream.fromEventListener(document, 'visibilitychange').pipe(Stream.map(() => document.hidden));

/**
 * Draws the field on a canvas of its own in the element, for as long as its Scope lasts: it comes in over `fade` once the GPU has drawn it, pauses while the tab is hidden, takes the colors of the scheme anew whenever the scheme changes, and as its Scope closes leaves over `fade`, and only then is destroyed, its device released, and its canvas removed. Where the GPU fails to start, its canvas stays transparent, and the plain ground shows.
 *
 * @param node The element of the background.
 * @param library The `shaders` package, loaded.
 * @param modes The mode chosen, as it changes, whose hues the field shifts to over `shift`.
 */
const drift = (
  node: HTMLElement,
  library: typeof import('shaders/js'),
  modes: Stream.Stream<Palette.Mode>,
) =>
  Effect.gen(function* () {
    const still = matchMedia('(prefers-reduced-motion: reduce)').matches;
    const canvas = yield* Effect.acquireRelease(
      Effect.sync(() => {
        const created = document.createElement('canvas');
        // Laid out at a `reduction` of the size of the element and scaled up to fill it, so that the shader, which sizes its drawing by the layout of its canvas, draws the smaller field.
        created.style.cssText = `position:absolute;top:0;left:0;width:${100 / reduction}%;height:${100 / reduction}%;transform:scale(${reduction});transform-origin:0 0;opacity:0;transition:opacity ${still ? 0 : Duration.toMillis(fade)}ms ease-out`;
        node.append(created);
        return created;
      }),
      (created) => Effect.sync(() => created.remove()),
    );
    const shader = yield* Effect.acquireRelease(
      Effect.tryPromise(() =>
        library.createShader(canvas, presetOf(colorsOf(node), still), {
          colorSpace: 'srgb',
          toneMapping: 'linear',
          disableTelemetry: true,
          onReady: () => {
            canvas.style.opacity = '1';
          },
          onError: () => {
            canvas.style.opacity = '0';
          },
        }),
      ),
      (started) =>
        Effect.gen(function* () {
          canvas.style.opacity = '0';
          yield* Effect.sleep(still ? Duration.zero : fade);
          started.destroy();
        }),
    );
    yield* Stream.runForEach(hiddenChanges(), (hidden) =>
      Effect.sync(() => (hidden ? shader.pause() : shader.resume())),
    ).pipe(Effect.forkScoped);
    yield* Stream.runForEach(schemeChanges, () =>
      Effect.sync(() => shader.update(fieldId, { stops: stopsOf(colorsOf(node)) })),
    ).pipe(Effect.forkScoped);
    // A mode chosen eases the element into its hues, which the field follows frame by frame for as long as the shift takes; a mode chosen meanwhile starts the following anew.
    yield* modes.pipe(
      Stream.changes,
      Stream.drop(1),
      Stream.runForEach(() =>
        Effect.gen(function* () {
          const start = yield* Clock.currentTimeMillis;
          let now = start;
          while (now - start <= Duration.toMillis(shift) + 50) {
            yield* nextFrame;
            shader.update(fieldId, { stops: stopsOf(colorsOf(node)) });
            now = yield* Clock.currentTimeMillis;
          }
        }),
      ),
      Effect.forkScoped,
    );
    return yield* Effect.never;
  });

/**
 * Hands the element of the background to the field while the start screen shows: after the first paint it loads the `shaders` package, which the editor loads nowhere else, and where the browser has WebGPU it draws the field each time the start screen shows and lets it go each time it is left. Without WebGPU, or where the package does not load, it draws nothing, and the plain ground shows.
 */
const AttachBackdrop = Mount.make(
  'AttachBackdrop',
  { args: { active: Schema.Boolean, mode: Palette.Mode } },
  (node: HTMLElement, _args, changes) =>
    Effect.gen(function* () {
      yield* afterFirstPaint;
      const library = yield* Effect.tryPromise(() => import('shaders/js')).pipe(Effect.option);
      if (Option.isNone(library) || !library.value.isWebGPUSupported()) return Component.noop;
      yield* changes.pipe(
        Stream.map(({ active }) => active),
        Stream.changes,
        Stream.switchMap((active) =>
          active
            ? Stream.fromEffect(
                Effect.scoped(
                  drift(node, library.value, changes.pipe(Stream.map(({ mode }) => mode))),
                ).pipe(Effect.ignore),
              )
            : Stream.empty,
        ),
        Stream.runDrain,
      );
      return Component.noop;
    }),
);

/**
 * The living background of the start screen, a component of its own, so that the mount that draws it belongs to it and no test of the editor waits on it: a slow field of soft color behind the column of the start screen, built of the colors of the editor alone and close to the ground in both schemes. The prerendered document draws its element empty, so the plain ground shows until the field is ready and comes in.
 */
export const Backdrop = Html.component({
  name: 'Backdrop',
  props: Schema.Struct({
    /** Whether the start screen shows, so that the field is drawn. */
    active: Schema.Boolean,
    /** The mode chosen, whose hues the field drifts through. */
    mode: Palette.Mode,
  }),
  model: Schema.Struct({}),
  message: UiSchema.TaggedEnum({}),
}).make({
  init: () => ({}),
  update: {},
  view: (h) =>
    styled(
      h.div
        .attr('aria-hidden', 'true')
        .onMount(AttachBackdrop({ active: h.props.active, mode: h.props.mode })),
      styles.backdrop,
      h.props.mode === 'circuits' ? styles.circuits : styles.signals,
    ),
});

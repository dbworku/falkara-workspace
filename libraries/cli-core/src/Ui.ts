import {
  Context,
  Duration,
  Effect,
  Exit,
  Fiber,
  Function,
  Inspectable,
  Layer,
  Logger,
  type LogLevel,
  References,
  Schedule,
  Terminal,
} from 'effect';
import { CliOutput, Prompt, TerminalCapabilities } from 'effect/cli';

/**
 * How much a run of text stands out.
 *
 * Named by role rather than by colour, so the renderer decides whether that
 * means cyan, bold, or nothing at all.
 */
export type Emphasis = 'plain' | 'strong' | 'subtle' | 'accent';

/**
 * A run of text and how much it stands out.
 */
export interface Segment {
  readonly text: string;
  readonly emphasis: Emphasis;
}

/**
 * A line, as the pieces it is emphasised in.
 */
export type Line = ReadonlyArray<Segment>;

/**
 * A segment carrying no emphasis.
 *
 * @param text The text to carry.
 */
export const plain = (text: string): Segment => ({ text, emphasis: 'plain' });

/**
 * A segment the reader's eye should land on.
 *
 * @param text The text to carry.
 */
export const strong = (text: string): Segment => ({ text, emphasis: 'strong' });

/**
 * A segment that recedes behind the rest of its line.
 *
 * @param text The text to carry.
 */
export const subtle = (text: string): Segment => ({ text, emphasis: 'subtle' });

/**
 * A segment marked as the tool's own voice.
 *
 * @param text The text to carry.
 */
export const accent = (text: string): Segment => ({ text, emphasis: 'accent' });

// The help pointed at is the help for where the reader already is, so a splash inside a domain does not send them back to the top.
const usage = (command: string): Line => [
  subtle('Run '),
  accent(`${command} --help`),
  subtle(' for usage. Press '),
  accent('Control+C'),
  subtle(' to exit.'),
];

/**
 * What the announcement says besides the name.
 */
export interface BannerOptions {
  readonly subtitle?: string | undefined;
  readonly footer?: ReadonlyArray<Line> | undefined;
}

/**
 * Everything a Falkara command draws, and the only way it draws it.
 *
 * Presentation only: what a run *finds* is logged through Effect, and the
 * logger installed by {@link layer} draws those entries in the same voice.
 * Nothing here mentions colour or animation — those are properties of the
 * layer provided, not branches inside a handler, because a branch per styled
 * string is a branch that will eventually be forgotten, and the forgotten one
 * writes escape bytes into someone's build log.
 */
export class Ui extends Context.Service<
  Ui,
  {
    readonly banner: (title: string, options?: BannerOptions) => Effect.Effect<void>;
    readonly line: (line: Line) => Effect.Effect<void>;
    /**
     * Runs `work`, reporting it as a labelled step.
     */
    readonly step: <A, E, R>(label: string, work: Effect.Effect<A, E, R>) => Effect.Effect<A, E, R>;
    readonly blank: Effect.Effect<void>;
  }
>()('@falkara/cli-core/Ui') {}

/**
 * How a Falkara binary announces itself.
 *
 * One splash rather than one per binary: two executables wording it
 * differently would read as two tools. Only the command in the closing line
 * differs, because only that is a property of where a run stands.
 *
 * @param command Where the run stands, as it would be typed.
 */
export const splash = (command: string): Effect.Effect<void, never, Ui> =>
  Effect.flatMap(Ui, (ui) =>
    Effect.andThen(
      ui.banner('Falkara CLI', {
        subtitle: 'Where do we go from here?',
        footer: [usage(command)],
      }),
      ui.blank,
    ),
  );

// Two implementations rather than a flag checked at each call site, for the same reason the service says nothing about colour.
interface Palette {
  readonly bold: (value: string) => string;
  readonly dim: (value: string) => string;
  readonly cyan: (value: string) => string;
  readonly yellow: (value: string) => string;
  readonly green: (value: string) => string;
  readonly red: (value: string) => string;
}

// Named once because a prompt theme is given them raw; Effect keeps its own `Ansi` constants internal.
const ink = {
  bold: '\x1b[1m',
  dim: '\x1b[2m',
  cyan: '\x1b[36m',
  yellow: '\x1b[33m',
  green: '\x1b[32m',
  red: '\x1b[31m',
} as const;

const reset = '\x1b[0m';

const styled: Palette = {
  bold: (value) => `${ink.bold}${value}${reset}`,
  dim: (value) => `${ink.dim}${value}${reset}`,
  cyan: (value) => `${ink.cyan}${value}${reset}`,
  yellow: (value) => `${ink.yellow}${value}${reset}`,
  green: (value) => `${ink.green}${value}${reset}`,
  red: (value) => `${ink.red}${value}${reset}`,
};

const bare: Palette = {
  bold: Function.identity,
  dim: Function.identity,
  cyan: Function.identity,
  yellow: Function.identity,
  green: Function.identity,
  red: Function.identity,
};

const emphasise = (palette: Palette, segment: Segment): string => {
  switch (segment.emphasis) {
    case 'plain':
      return segment.text;
    case 'strong':
      return palette.bold(segment.text);
    case 'subtle':
      return palette.dim(segment.text);
    case 'accent':
      return palette.cyan(segment.text);
    default:
      return Function.absurd(segment.emphasis);
  }
};

const levelMark = (palette: Palette, level: LogLevel.LogLevel): string => {
  switch (level) {
    case 'Fatal':
    case 'Error':
      return palette.red('✖');
    case 'Warn':
      return palette.yellow('!');
    case 'Info':
      return palette.cyan('·');
    case 'Debug':
    case 'Trace':
    case 'All':
    case 'None':
      return palette.dim('·');
    default:
      return Function.absurd(level);
  }
};

// Draws a log entry as `  mark message subject`, in the palette the rest of the output uses, so a finding and the ceremony around it read as one voice. `subject` is the annotation a caller attaches for what the entry is about: a file, a variable, a target.
const loggerFor = (palette: Palette): Logger.Logger<unknown, void> =>
  Logger.withConsoleLog(
    Logger.make(({ logLevel, message, fiber }) => {
      const text = (Array.isArray(message) ? message : [message])
        .map((part) => Inspectable.toStringUnknown(part))
        .join(' ');
      const { subject } = fiber.getRef(References.CurrentLogAnnotations);
      const about =
        subject === undefined ? '' : ` ${palette.dim(Inspectable.toStringUnknown(subject))}`;
      return `  ${levelMark(palette, logLevel)} ${text}${about}`;
    }),
  );

const spinnerFrames = ['⠋', '⠙', '⠹', '⠸', '⠼', '⠴', '⠦', '⠧', '⠇', '⠏'] as const;

const frameAt = (index: number): string =>
  spinnerFrames[index % spinnerFrames.length] ?? spinnerFrames[0];

// Read from the `Exit` rather than assumed, so a step that failed is never reported with a tick.
const outcomeMark = (palette: Palette, exit: Exit.Exit<unknown, unknown>): string =>
  Exit.isSuccess(exit) ? palette.green('✔') : palette.red('✖');

const owl = ['   ___', '  (o o)', ' (  V  )', '  -m-m-'] as const;

// The owl, the title and the subtitle share the border, beside rather than under; a footer sits below the portrait behind a blank row. Widths are measured on the unstyled text, so escape bytes never skew the padding.
const splashRows = (
  palette: Palette,
  title: string,
  options?: BannerOptions,
): ReadonlyArray<string> => {
  const artWidth = Math.max(...owl.map(CliOutput.displayWidth));
  const beside = (art: string, text: string, styled: string) => ({
    text: `${palette.cyan(art)}   ${styled} `,
    width: artWidth + 3 + CliOutput.displayWidth(text) + 1,
  });
  const portrait = owl.map((row, index) => {
    const art = row.padEnd(artWidth);
    if (index === 1) {
      return beside(art, title, palette.bold(title));
    }
    if (index === 2 && options?.subtitle !== undefined) {
      return beside(art, options.subtitle, options.subtitle);
    }
    return { text: palette.cyan(art), width: artWidth };
  });
  const rows =
    options?.footer === undefined
      ? portrait
      : [
          ...portrait,
          { text: '', width: 0 },
          ...options.footer.map((line) => ({
            text: ` ${line.map((segment) => emphasise(palette, segment)).join('')} `,
            width: CliOutput.displayWidth(line.map((segment) => segment.text).join('')) + 2,
          })),
        ];
  const inner = Math.max(...rows.map((row) => row.width));
  const rule = '─'.repeat(inner);
  const edge = (row: { readonly text: string; readonly width: number }) =>
    `${palette.cyan('│')}${row.text}${' '.repeat(inner - row.width)}${palette.cyan('│')}`;
  return [palette.cyan(`╭${rule}╮`), ...rows.map(edge), palette.cyan(`╰${rule}╯`)];
};

/**
 * How the flow is presented.
 *
 * The two answers are independent: CI is watched by nobody but often renders
 * colour, and a slow pipe into a file is neither.
 */
export interface Presentation {
  readonly animate: boolean;
  readonly colour: boolean;
}

// Every variant announces a step when it starts and marks how it ended; they differ in whether the running indicator is redrawn in place or left standing as a line a log can keep.
const make = Effect.fnUntraced(function* (presentation: Presentation) {
  const terminal = yield* Terminal.Terminal;
  const palette = presentation.colour ? styled : bare;
  const { animate } = presentation;

  // A CLI has no meaningful recovery from an unwritable terminal.
  const display = (text: string) => Effect.orDie(terminal.display(text));

  const paced = (text: string, delay: Duration.Duration) =>
    animate ? Effect.andThen(display(text), Effect.sleep(delay)) : display(text);

  return Ui.of({
    blank: display('\n'),

    banner: (title, options) =>
      Effect.forEach(
        splashRows(palette, title, options),
        (row) => paced(`${row}\n`, Duration.millis(60)),
        { discard: true },
      ),

    line: (line) => display(`${line.map((segment) => emphasise(palette, segment)).join('')}\n`),

    step: (label, work) =>
      animate
        ? Effect.gen(function* () {
            let frame = 0;
            // Suspended so every repeat advances the frame; building the string eagerly would redraw a single frame forever.
            const tick = Effect.suspend(() =>
              display(`\r\x1b[2K  ${palette.cyan(frameAt(frame++))} ${label}`),
            );
            const animation = yield* Effect.forkChild(
              Effect.repeat(tick, Schedule.spaced(Duration.millis(80))),
            );
            // `onExit` rather than `ensuring`: the outcome decides the mark. The spinner is stopped before that line is drawn, so no pending frame overwrites it.
            return yield* Effect.onExit(work, (exit) =>
              Effect.andThen(
                Fiber.interrupt(animation),
                display(`\r\x1b[2K  ${outcomeMark(palette, exit)} ${label}\n`),
              ),
            );
          })
        : // The label lands before the work runs, so a slow step is attributable in a log while it is still going.
          Effect.andThen(
            display(`  ${palette.dim('…')} ${label}\n`),
            Effect.onExit(work, (exit) => display(`  ${outcomeMark(palette, exit)} ${label}\n`)),
          ),
  });
});

// Prompts render themselves rather than speaking through `Ui`, so left alone they would arrive in a second visual language. Only what a prompt says in Falkara's voice is answered here; every other glyph is left to `makeTheme`, which already picks the set the terminal can draw.
const themeFor = (presentation: Presentation): Prompt.Theme =>
  Prompt.makeTheme({
    // Nothing marks a question, before or after it. Empty rather than a space, because a symbol left empty takes its spacing with it. `pointerSmall` also marks a failed validation, which then stays carried by its colour alone — one symbol cannot be two symbols.
    prefix: '',
    pointerSmall: '',
    // Overridden on every platform, because a mark that changed shape between terminals would not be a mark this tool made; a dot is in the oldest code page a Windows console falls back to.
    pointer: '•',
    // A description already sits in the muted colour beside its choice; the row keeps one space of its own.
    descriptionSeparator: '',
    // The renderer spaces this off from both sides and adds another before the answer, so a label ends in its own colon instead.
    ellipsis: '',
    // Pinned from the presentation rather than detected, so a prompt goes plain exactly when the rest of the UI does.
    colors: presentation.colour,
    primaryColor: ink.cyan,
    mutedColor: ink.dim,
    successColor: ink.green,
    errorColor: ink.red,
    submittedColor: ink.bold,
  });

/**
 * Fixes the presentation, for tests and for callers that already know.
 *
 * Carries the prompt theme and the logger besides the {@link Ui} itself: the
 * three are one answer to how a run looks, and a caller that could take one
 * without the others is a caller whose output would disagree with itself.
 * Providing a `Reference` and a logger asks nothing of the type.
 *
 * @param presentation How output is to be delivered.
 */
export const layerWith = (presentation: Presentation): Layer.Layer<Ui, never, Terminal.Terminal> =>
  Layer.mergeAll(
    Layer.effect(Ui)(make(presentation)),
    Layer.succeed(Prompt.Theme)(themeFor(presentation)),
    Logger.layer([loggerFor(presentation.colour ? styled : bare)]),
  );

/**
 * Chooses a presentation from {@link TerminalCapabilities}, so the decision to animate,
 * the decision to colour and the decision to prompt cannot disagree about the
 * same terminal.
 */
export const layer: Layer.Layer<Ui, never, Terminal.Terminal> = Layer.unwrap(
  Effect.map(TerminalCapabilities.TerminalCapabilities, (capabilities) =>
    layerWith({ animate: capabilities.canAnimate, colour: capabilities.canColor }),
  ),
);

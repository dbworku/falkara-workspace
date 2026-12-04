import { type EffectFunctor, MealyMachine } from '@falkara/simulation';
import * as Simulation from '@falkara/simulation';
import { Array, Data, Effect, Option, Predicate, Rational, Record, Stream } from 'effect';

import * as Design from '#src/Design';
import type * as Diagnostics from '#src/Diagnostics';
import * as Palette from '#src/Palette';
import type * as Value from '#src/Value';

/** A signal of a diagram as Falkara Simulation holds it: a rational number, a boolean, a pair of signals as a tuple, or the one value of the unit, `undefined`. */
export type Signal = Rational.Rational | boolean | readonly [Signal, Signal] | undefined;

/** Why a run of the term of a diagram gives no outputs: a fault of the program, as the checker checked the term with the kernel of Lean, which a run never shows as output. */
export class Fault extends Data.TaggedError('Fault')<{
  /** What went wrong, in a sentence. */
  readonly reason: string;
}> {}

/** A machine of the run: every input, output and state a signal, every step an effect that fails with a fault. */
type Machine<Input = Signal, Output = Signal, State = Signal> = MealyMachine.MealyMachine<
  Input,
  Output,
  State,
  EffectFunctor.EffectFunctor<Fault, never>
>;

/** Whether a signal is a pair of signals. */
const isPair = (signal: Signal): signal is readonly [Signal, Signal] => Array.isArray(signal);

/** Whether a value a function of Falkara Simulation gave is a signal. */
const isSignal = (value: unknown): value is Signal =>
  value === undefined ||
  Predicate.isBoolean(value) ||
  Rational.isRational(value) ||
  (Array.isArray(value) && value.length === 2 && isSignal(value[0]) && isSignal(value[1]));

/** The export of a module or a member of an object by its name, if it has one. */
const memberOf = (container: unknown, name: string): Option.Option<unknown> =>
  Predicate.isObject(container) && Predicate.hasProperty(container, name)
    ? Option.some(container[name])
    : Option.none();

/** The signal of a value of a parameter of a box: a rational number, a boolean, or a pair of signals; a stream is no signal. */
const signalOf = (value: Value.Value): Option.Option<Signal> =>
  Rational.isRational(value) || Predicate.isBoolean(value)
    ? Option.some(value)
    : 'first' in value
      ? Option.zipWith(
          signalOf(value.first),
          signalOf(value.second),
          (first, second) => [first, second] as const,
        )
      : Option.none();

/** The signal a function of the plumbing gives from a signal in a design, the value of a constant box of the design whatever the signal, the signal itself where it takes a component of a signal that is no pair, and `undefined` for a constant box with no value, which the comparison with the kernel of Lean then finds. */
const select = (
  design: Design.Design,
  selection: Diagnostics.Selection,
  signal: Signal,
): Signal => {
  const inner =
    selection._tag === 'First' || selection._tag === 'Second'
      ? select(design, selection.of, signal)
      : signal;
  return selection._tag === 'Whole'
    ? signal
    : selection._tag === 'Constant'
      ? Option.getOrUndefined(
          Option.flatMap(
            Array.findFirst(design.boxes, (box) => box.id === selection.id),
            (box) => Option.flatMap(Record.get(box.values ?? {}, 'value'), signalOf),
          ),
        )
      : selection._tag === 'Pair'
        ? [select(design, selection.first, signal), select(design, selection.second, signal)]
        : isPair(inner)
          ? inner[selection._tag === 'First' ? 0 : 1]
          : inner;
};

/** The fault of a run whose machine meets a signal of another shape than it takes, which the checker never gives a term of. */
const shapeFault = new Fault({
  reason: 'A machine of the program meets a signal of another shape than it takes.',
});

/** The machine of signals that a machine of Falkara Simulation over other types is, taking its inputs and its states from signals of their shapes and failing with a fault on any other. */
const widen = <Input, Output extends Signal, State>(
  machine: Machine<Input, Output, State>,
  inputOf: (signal: Signal) => Option.Option<Input>,
  stateOf: (signal: Signal) => Option.Option<State>,
  signalOfState: (state: State) => Signal,
): Machine =>
  MealyMachine.makeEffect<Signal, Signal, Signal, Fault, never>({
    structure: (state: Signal) => (input: Signal) =>
      Option.match(Option.all([inputOf(input), stateOf(state)]), {
        onNone: () => Effect.fail(shapeFault),
        onSome: ([taken, held]) =>
          Effect.map(machine.structure(held)(taken), ({ output, next }) => ({
            output,
            next: signalOfState(next),
          })),
      }),
  });

/** The input of a signal that is any signal. */
const anySignal = (signal: Signal): Option.Option<Signal> => Option.some(signal);

/** The input or the state of a signal that is a pair. */
const pairOf = (signal: Signal): Option.Option<readonly [Signal, Signal]> =>
  isPair(signal) ? Option.some(signal) : Option.none();

/** The state of a signal that is the one value of the unit. */
const unitOf = (signal: Signal): Option.Option<void> =>
  signal === undefined ? Option.some(undefined) : Option.none();

/** The machine of a leaf box: the function of Falkara Simulation that the name of its primitive names, `MealyMachine.ofFunction` for `MealyMachine.ofFunction`, applied to the signal of the value of every parameter in the order the palette gives them, every step checked to give signals. Where the function is missing, a parameter has no value, or a step throws or gives something else, the run fails with a fault. */
const leafOf = (box: Design.Box): Effect.Effect<Machine, Fault> =>
  Effect.gen(function* () {
    const missing = new Fault({ reason: `Falkara Simulation has no machine for \`${box.id}\`.` });
    const primitive = yield* Effect.fromOption(Palette.find(box.primitive)).pipe(
      Effect.mapError(() => missing),
    );
    const parameters = yield* Effect.fromOption(
      Option.all(
        primitive.parameters.map(({ name }) =>
          Option.flatMap(Record.get(box.values ?? {}, name), signalOf),
        ),
      ),
    ).pipe(Effect.mapError(() => missing));
    const make = yield* Effect.fromOption(
      Array.reduce(primitive.name.split('.'), Option.some<unknown>(Simulation), (found, name) =>
        Option.flatMap(found, (container) => memberOf(container, name)),
      ).pipe(Option.filter(Predicate.isFunction)),
    ).pipe(Effect.mapError(() => missing));
    const machine: unknown = yield* Effect.try({
      try: () => Reflect.apply(make, undefined, parameters),
      catch: () => missing,
    });
    const structure = yield* Effect.fromOption(
      Option.filter(memberOf(machine, 'structure'), Predicate.isFunction),
    ).pipe(Effect.mapError(() => missing));
    return MealyMachine.makeEffect({
      structure: (state: Signal) => (input: Signal) =>
        Effect.try({
          try: (): unknown =>
            Reflect.apply(Reflect.apply(structure, machine, [state]), undefined, [input]),
          catch: () => new Fault({ reason: `The machine of \`${box.id}\` fails on a step.` }),
        }).pipe(
          Effect.flatMap((step) =>
            Option.match(
              Option.all([
                Option.filter(memberOf(step, 'output'), isSignal),
                Option.filter(memberOf(step, 'next'), isSignal),
              ]),
              {
                onNone: () => Effect.fail(shapeFault),
                onSome: ([output, next]) => Effect.succeed({ output, next }),
              },
            ),
          ),
        ),
    });
  });

/** The operands in a signal, as many as a count, as the compiler of the checker pairs them to the right: the signal itself for one, else the first component of a pair and the operands of its second for one fewer; or none where the signal is no such pair. */
const operandsOf = (signal: Signal, count: number): Option.Option<ReadonlyArray<Signal>> =>
  count <= 1
    ? Option.some([signal])
    : isPair(signal)
      ? Option.map(operandsOf(signal[1], count - 1), (rest) => [signal[0], ...rest])
      : Option.none();

/** The machine of a box of an operation: every step gives the value of the function that the palette gives the operation at the operands of its input, one to each input port, each of the type of its port, a rational number or a boolean, upon the one value of the unit, and fails with a fault upon a signal of another shape or a value that is no signal. */
const operationOf = (operation: Palette.Operation): Machine =>
  MealyMachine.makeEffect<Signal, Signal, Signal, Fault, never>({
    structure: () => (input: Signal) =>
      Option.match(
        Option.filter(operandsOf(input, operation.primitive.inputs.length), (operands) =>
          Array.zip(operation.primitive.inputs, operands).every(([port, operand]) =>
            port.type._tag === 'Rational'
              ? Rational.isRational(operand)
              : port.type._tag === 'Boolean' && Predicate.isBoolean(operand),
          ),
        ),
        {
          onNone: () => Effect.fail(shapeFault),
          onSome: (operands) =>
            Option.match(
              Option.filter(
                Option.some<unknown>(Reflect.apply(operation.operate, undefined, operands)),
                isSignal,
              ),
              {
                onNone: () => Effect.fail(shapeFault),
                onSome: (output) => Effect.succeed({ output, next: undefined }),
              },
            ),
        },
      ),
  });

/** The machine of a term of the wiring, by the combinators of Falkara Simulation at the monad of Effect, every leaf by its box in the design, an operation by its function. */
const machineOf = (
  design: Design.Design,
  term: Diagnostics.Wiring,
): Effect.Effect<Machine, Fault> =>
  term._tag === 'Box'
    ? Effect.flatMap(
        Effect.fromOption(Array.findFirst(design.boxes, (box) => box.id === term.id)).pipe(
          Effect.mapError(() => new Fault({ reason: `The design has no box \`${term.id}\`.` })),
        ),
        (box) =>
          Option.match(
            Array.findFirst(
              Palette.operations,
              (operation) => operation.primitive.name === box.primitive,
            ),
            {
              onNone: () => leafOf(box),
              onSome: (operation) => Effect.succeed(operationOf(operation)),
            },
          ),
      )
    : term._tag === 'Identity'
      ? Effect.succeed(
          widen(
            MealyMachine.identityEffect<Signal, Fault, never>(),
            anySignal,
            unitOf,
            () => undefined,
          ),
        )
      : term._tag === 'OfFunction'
        ? Effect.succeed(
            widen(
              MealyMachine.ofFunctionEffect<Signal, Signal, Fault, never>((input) =>
                select(design, term.selection, input),
              ),
              anySignal,
              unitOf,
              () => undefined,
            ),
          )
        : term._tag === 'Feedback'
          ? Effect.map(machineOf(design, term.body), (body) =>
              widen(
                MealyMachine.feedbackEffect<Signal, Signal, Signal, Signal, Fault, never>(
                  // The body takes every pair of an input and the value fed back as the signal it is, and gives the pair of an output and the value fed back.
                  MealyMachine.makeEffect({
                    structure: (state: Signal) => (input: readonly [Signal, Signal]) =>
                      Effect.flatMap(body.structure(state)(input), ({ output, next }) =>
                        isPair(output) ? Effect.succeed({ output, next }) : Effect.fail(shapeFault),
                      ),
                  }),
                ),
                anySignal,
                pairOf,
                (state) => state,
              ),
            )
          : Effect.map(
              Effect.all([machineOf(design, term.first), machineOf(design, term.second)]),
              ([first, second]) =>
                term._tag === 'Series'
                  ? widen(
                      MealyMachine.seriesEffect(first, second),
                      anySignal,
                      pairOf,
                      (state) => state,
                    )
                  : widen(
                      MealyMachine.parallelEffect(first, second),
                      pairOf,
                      pairOf,
                      (state) => state,
                    ),
            );

/** The state a term of the wiring starts from as a signal: the unit for a machine of a function or the identity machine, the value of the parameter `state` of a leaf box where it takes one, the unit otherwise, and the initial value of a delay box. */
const stateOf = (design: Design.Design, state: Diagnostics.State): Option.Option<Signal> =>
  state._tag === 'Unit'
    ? Option.some(undefined)
    : state._tag === 'Pair'
      ? Option.zipWith(
          stateOf(design, state.first),
          stateOf(design, state.second),
          (first, second) => [first, second] as const,
        )
      : Option.flatMap(
          Array.findFirst(design.boxes, (box) => box.id === state.id),
          (box) =>
            Option.match(
              Record.get(box.values ?? {}, state._tag === 'Delay' ? 'initial' : 'state'),
              {
                onNone: () => (state._tag === 'Box' ? Option.some(undefined) : Option.none()),
                onSome: signalOf,
              },
            ),
        );

/** The first inputs of a diagram, as many as a count: at every step the right-nested pair of the values of its input boxes in their order, each the value its stream opens with at the step or the value it goes on with after. */
const inputsOf = (
  design: Design.Design,
  inputs: ReadonlyArray<string>,
  count: number,
): Option.Option<ReadonlyArray<Signal>> =>
  Option.flatMap(
    Option.all(
      inputs.map((id) =>
        Option.flatMap(
          Array.findFirst(design.boxes, (box) => box.id === id),
          (box) =>
            Option.flatMap(Record.get(box.values ?? {}, 'inputs'), (stream) =>
              !Predicate.isBoolean(stream) && 'opening' in stream
                ? Option.all(
                    Array.makeBy(count, (step) => signalOf(stream.opening[step] ?? stream.rest)),
                  )
                : Option.none(),
            ),
        ),
      ),
    ),
    (streams) =>
      Array.matchRight(streams, {
        onEmpty: () => Option.none(),
        onNonEmpty: (init, last) =>
          Option.some(
            Array.makeBy(count, (step) =>
              Array.reduceRight(
                init,
                last[step],
                (rest: Signal, stream) => [stream[step], rest] as const,
              ),
            ),
          ),
      }),
  );

/** Whether two signals are the same: the same rational number, the same boolean, the same unit, or pairs of the same signals. */
const isSame = (first: Signal, second: Signal): boolean =>
  Rational.isRational(first) && Rational.isRational(second)
    ? Rational.equals(first, second)
    : isPair(first) && isPair(second)
      ? isSame(first[0], second[0]) && isSame(first[1], second[1])
      : (Predicate.isBoolean(first) || first === undefined) && first === second;

/**
 * The first outputs of the run of a diagram that Lean accepts: its term run by the combinators of Falkara Simulation from the state of the run upon as many inputs as the kernel of Lean gave outputs, every leaf the function of Falkara Simulation its primitive names, and checked against the outputs of the kernel in the same answer. The run fails with a fault where it gives no outputs or other outputs than the kernel, as a run that differs from the kernel is a fault of the program, which the editor never shows as output.
 *
 * The run is the one place the editor interprets the grammar of the wiring, by hand and with no proof that it means what the term means in Lean; the comparison with the kernel on every run is what holds it to Lean, on the first outputs alone.
 */
export const run = (
  design: Design.Design,
  given: Diagnostics.Run,
): Effect.Effect<ReadonlyArray<Signal>, Fault> =>
  Effect.gen(function* () {
    const kernel = yield* Effect.fromOption(Option.all(given.outputs.map(signalOf))).pipe(
      Effect.mapError(
        () => new Fault({ reason: 'The kernel of Lean gives an output of no signal.' }),
      ),
    );
    const noValue = new Fault({ reason: 'A box of the run takes no value of its parameter.' });
    // The term names the boxes of the diagrams of derived boxes, as the checker unfolds them before it compiles the design.
    const unfolded = Design.unfold(Palette.derived)(design);
    const machine = yield* machineOf(unfolded, given.term);
    const state = yield* Effect.fromOption(stateOf(unfolded, given.state)).pipe(
      Effect.mapError(() => noValue),
    );
    const inputs = yield* Effect.fromOption(inputsOf(unfolded, given.inputs, kernel.length)).pipe(
      Effect.mapError(() => noValue),
    );
    const outputs = yield* Stream.runCollect(
      MealyMachine.behaviorEffect(machine, state, Stream.fromIterable(inputs)),
    );
    return yield* Option.match(
      Array.findFirstIndex(
        kernel,
        (expected, index) =>
          !Option.exists(Array.get(outputs, index), (output) => isSame(output, expected)),
      ),
      {
        onNone: () => Effect.succeed(outputs),
        onSome: (index) =>
          Effect.fail(
            new Fault({
              reason: `The program gives another value than the kernel of Lean at output ${index + 1}, so the editor shows none of its outputs.`,
            }),
          ),
      },
    );
  });

/** The text of a signal as Lean writes a value: a whole number as it is, a fraction by its numerator and its denominator, a boolean as `true` or `false`, a pair between parentheses, and the unit as `()`. */
export const textOf = (signal: Signal): string =>
  Rational.isRational(signal)
    ? signal.denominator === 1n
      ? `${signal.numerator}`
      : `${signal.numerator}/${signal.denominator}`
    : Predicate.isBoolean(signal)
      ? `${signal}`
      : isPair(signal)
        ? `(${textOf(signal[0])}, ${textOf(signal[1])})`
        : '()';

/** The outputs of a run by the output boxes of the diagram, in the order of the design, each the component of every output that the right-nested pair of the outputs gives it, as text. */
export const outputsOf = (
  design: Design.Design,
  outputs: ReadonlyArray<Signal>,
): Diagnostics.Outputs => {
  // The output boxes are the plumbing that gives no output.
  const boxes = design.boxes.filter((box) =>
    Option.exists(
      Palette.find(box.primitive),
      (primitive) => primitive.declaration === '' && primitive.outputs.length === 0,
    ),
  );
  const componentOf = (signal: Signal, index: number, count: number): Signal =>
    count === 1
      ? signal
      : isPair(signal)
        ? index === 0
          ? signal[0]
          : componentOf(signal[1], index - 1, count - 1)
        : signal;
  return Record.fromEntries(
    boxes.map((box, index) => [
      box.id,
      outputs.map((output) => textOf(componentOf(output, index, boxes.length))),
    ]),
  );
};

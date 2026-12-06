module

meta import Translator.Translate
import Binding.Effect.Cli.Filename
import Falkara.Linter.Bibliography -- shake: keep
import Translation.Rules

import all Falkara.Cli.Filename
import all TranslatorTest.Fixture.Bell
import all TranslatorTest.Fixture.Carillon
import all TranslatorTest.Fixture.Clock
import all TranslatorTest.Fixture.Coordinate
import all TranslatorTest.Fixture.Point
import all TranslatorTest.Fixture.Walker
import TranslatorTest.Fixture.Instances
import all Mathlib.CategoryTheory.Endofunctor.Algebra
import all Mathlib.CategoryTheory.Functor.Basic

/-!
# Translate

The module defines the checks of the files that the translator writes for the modules of the theory,
every function and every instance with its implementation, by its body or by the equation of its
functor that the fixture {module}`TranslatorTest.Fixture.Instances` gives. A module whose structure
names a structure of another module imports that structure as a value, as its schema names the
schema of the other, and imports from Effect only the modules its declarations name. A module with a
value imports from Effect the module whose function writes the value as a value. A module whose
structures take type parameters or a function writes them as interfaces, imports the structure of
another module that an interface names as a type, and imports nothing from Effect where its
declarations name no module of Effect, and a function that a field gives takes its arguments at
once. A module with functors gives every functor the instance of its class of functors, a function
of an instance of every functor among its type parameters, and its root, the clockwork, the brand,
{lit}`pipe`, the primitive constructor, and the guard, with {lit}`Pipeable` and {lit}`Predicate` of
Effect as values, and every clock a primitive constructor that reads {lit}`pipe` and the brand of
the clockwork. A module whose bundled structure applies a functor of another module to a structure
that the theory labels extends the label at the functor, imports both from their module, the module
of the label as a value for {lit}`pipe` and the brand of its primitive constructor, and builds the
structure by a primitive constructor of its own, and its function of a bundled structure and a state
takes a type parameter for the state space and a stream of Effect for a stream of Mathlib. A module
whose bundled structure takes a type constructor as a parameter with a default value writes the
parameter as a type lambda after the state space, with the type lambda of the identity functor for
the identity monad as its default, and a constructor at the default, and writes a type constructor
of an effect as the type lambda of an effect of Effect, whose instance maps an effect as that of a
functor. Its function of two bundled structures names their state spaces after their parameters,
gives its result the state space its definition gives, and takes as well the signature without its
first parameter, whose function takes the type parameters that the first parameter alone names, and
its stream of coproducts holds results of Effect. The module of filenames of Falkara Cli writes its
values and every condition from its definition, by the rules of the strings, the characters, and the
lists, and filters its refinement by the condition of the module itself.
-/

/--
info: // Written by the translator from `TranslatorTest.Fixture.Point`, so every change by hand is lost when the translator runs.
import { Brand, Option, Schema } from 'effect';

import * as Coordinate from '#src/Fixture/Coordinate';

/** A schema of a point, which decodes its first coordinate. */
export const Point = Schema.Struct({
/** The first coordinate of the point. */
first: Coordinate.Coordinate,
}).pipe(Schema.brand('Point'));

/** A point by its first coordinate. */
export type Point = typeof Point.Type;

/** Brands a point from its first coordinate without a check. */
export const make = Brand.nominal<Point>();

/** Gives the point at a coordinate. */
export const pointAt = (
coordinate: Coordinate.Coordinate,
): Option.Option<Point> => Option.some(make({ first: coordinate }));
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.fileOf `TranslatorTest `Geometry `TranslatorTest.Fixture.Point)

/--
info: // Written by the translator from `TranslatorTest.Fixture.Coordinate`, so every change by hand is lost when the translator runs.
import { Brand, Rational, Schema } from 'effect';

/** A schema of a coordinate of a point, which decodes its value. */
export const Coordinate = Schema.Struct({
/** The value of the coordinate. */
value: Schema.Rational,
}).pipe(Schema.brand('Coordinate'));

/** A coordinate of a point. */
export type Coordinate = typeof Coordinate.Type;

/** Brands a coordinate from its value without a check. */
export const make = Brand.nominal<Coordinate>();

/** The coordinate whose value is 1. */
export const unit: Coordinate = make({ value: Rational.fromBigInt(1n) });

/** The coordinate shifted by an offset. */
export function shift(coordinate: Coordinate, offset: Rational.Rational): Coordinate;
export function shift(offset: Rational.Rational): (coordinate: Coordinate) => Coordinate;
export function shift(
...args: readonly [Coordinate, Rational.Rational] | readonly [Rational.Rational]
): Coordinate | ((coordinate: Coordinate) => Coordinate) {
if (args.length === 1) {
const offset = args[0];
return (piped) => shift(piped, offset);
} else {
const coordinate = args[0];
const offset = args[1];
return make({ value: Rational.sum(coordinate.value, offset) });
}
}
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.fileOf `TranslatorTest `Geometry `TranslatorTest.Fixture.Coordinate)

/--
info: // Written by the translator from `TranslatorTest.Fixture.Walker`, so every change by hand is lost when the translator runs.
import type * as Coordinate from '#src/Fixture/Coordinate';

/** A step of a walk, the state it reaches and the trace it leaves. */
export interface Step<out State, out Trace> {
/** The state the step reaches. */
readonly state: State;
/** The trace the step leaves. */
readonly trace: Trace;
}

/** Creates a step from the state it reaches and the trace it leaves. */
export const step = <State, Trace>(fields: Step<State, Trace>) => fields;

/** A function that gives the step from a state upon an input. */
export type StepMove<in out State, in Input, out Trace> = (currentState: State, input: Input) => Step<State, Trace>;

/** A walker that takes a step upon every input. */
export interface Walker<in out State, in Input, out Trace> {
/** The function that gives the step of the walker from a state upon an input. */
readonly move: StepMove<State, Input, Trace>;
}

/** Creates a walker from the function that gives its step. */
export const make = <State, Input, Trace>(fields: Walker<State, Input, Trace>) => fields;

/** Gives the state a walker reaches from a state upon an input. */
export const next = <State, Input, Trace>(
walker: Walker<State, Input, Trace>,
state: State,
input: Input,
): State => walker.move(state, input).state;

/** A course that turns every coordinate into another. */
export interface Course {
/** The function that gives the coordinate the course turns a coordinate into. */
readonly turn: (coordinate: Coordinate.Coordinate) => Coordinate.Coordinate;
}

/** Creates a course from the function that turns a coordinate. */
export const course = (fields: Course) => fields;
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.fileOf `TranslatorTest `Geometry `TranslatorTest.Fixture.Walker)

/--
info: // Written by the translator from `TranslatorTest.Fixture.Clock`, so every change by hand is lost when the translator runs.
import { Function, type HKT, Pipeable, Predicate } from 'effect';

/** A clock that ticks from every state to its next state. */
export interface Clock<in out V> {
/** structure morphism of the coalgebra */
readonly str: (v: V) => V;
}

/** Creates a clock from the function that gives its next state. */
export const make = <V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => V;
}): Clock<V> => of(fields);

/** Creates a clockwork from its fields, as every other constructor of a clockwork does. */
export const of = <V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => V;
}): Clock<V> => ({ str: fields.str, pipe: clockworkPipeMethod, [clockworkTypeId]: clockworkTypeId });

/** A clock that chimes and ticks from every state to its next state. */
export interface ChimingClock<out B, in out V> {
/** structure morphism of the coalgebra */
readonly str: (v: V) => readonly [B, V];
}

/** Creates a chiming clock from the function that gives its chime and its next state. */
export const chimingClock = <B, V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => readonly [B, V];
}): ChimingClock<B, V> => chimingClockOf(fields);

/** Creates a clockwork from its fields, as every other constructor of a clockwork does. */
export const chimingClockOf = <B, V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => readonly [B, V];
}): ChimingClock<B, V> => ({ str: fields.str, pipe: clockworkPipeMethod, [clockworkTypeId]: clockworkTypeId });
export const clockworkTypeId = '~@translatortest/Clockwork';
export function clockworkPipeMethod(
this: unknown,
): unknown {
return Pipeable.pipeArguments(this, arguments);
}

/** A clockwork that moves every state by a functor. */
export interface Clockwork<out F extends HKT.TypeLambda, in out V> extends Pipeable.Pipeable {
readonly [clockworkTypeId]: typeof clockworkTypeId;
/** structure morphism of the coalgebra */
readonly str: (v: V) => HKT.Kind<F, never, never, never, V>;
}

/** Creates a clockwork from the function that moves a state by its functor. */
export const clockwork = <F extends HKT.TypeLambda>(_f: Gear<F>) => <V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => HKT.Kind<F, never, never, never, V>;
}): Clockwork<F, V> => clockworkOf(fields);

/** Creates a clockwork from its fields, as every other constructor of a clockwork does. */
export const clockworkOf = <F extends HKT.TypeLambda, V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => HKT.Kind<F, never, never, never, V>;
}): Clockwork<F, V> => ({ str: fields.str, pipe: clockworkPipeMethod, [clockworkTypeId]: clockworkTypeId });

/** Tells whether a value is a clockwork. */
export const isClockwork = (u: unknown): u is Clockwork<HKT.TypeLambda, unknown> => Predicate.hasProperty(u, clockworkTypeId);

/** The functor of the chimes, which gives a chime and the next state. */
export interface ChimeFunctor<out B> extends HKT.TypeLambda {
readonly type: readonly [B, this['Target']];
}

/** Gives the gear of the functor of the chimes, which maps the next state and keeps the chime. */
export const chimeFunctor = <B>(): Gear<ChimeFunctor<B>> => gear<ChimeFunctor<B>>({ map: (f) => (value) => [value[0], f(value[1])] as const });

/** The curried functor of the chimes, which maps every type of chimes to the functor of the chimes. */
export interface ChimesFunctor<out X> extends HKT.TypeLambda {
readonly type: readonly [X, this['Target']];
}

/** Gives the gear of the functor of the chimes at a type of chimes. */
export const chimesFunctor = <X>(): Gear<ChimesFunctor<X>> => gear<ChimesFunctor<X>>({ map: (f) => (value) => [value[0], f(value[1])] as const });

/** The curried functor of the dials, which maps every type of settings to the functor that turns a setting into the next state. */
export interface DialsFunctor<in Setting> extends HKT.TypeLambda {
readonly type: (setting: Setting) => this['Target'];
}

/** Gives the gear of the functor of the dials at a type of settings. */
export const dialsFunctor = <Setting>(): Gear<DialsFunctor<Setting>> => gear<DialsFunctor<Setting>>({ map: (f) => (value) => (setting) => f(value(setting)) });

/** A gear, a functor that a clockwork moves its states by. */
export interface Gear<in out Motion extends HKT.TypeLambda> extends HKT.TypeClass<Motion> {
/** The action of a functor on morphisms. */
readonly map: <X, Y>(f: (x: X) => Y) => (value: HKT.Kind<Motion, never, never, never, X>) => HKT.Kind<Motion, never, never, never, Y>;
}

/** Creates a gear from its action on morphisms. */
export const gear = <Motion extends HKT.TypeLambda>(fields: Gear<Motion>) => fields;

/** Gives the axioms of a gear as predicates that tell whether a gear keeps them. */
export const gearAxioms = <Motion extends HKT.TypeLambda>(
instance: Gear<Motion>,
equivalence: <X>(self: HKT.Kind<Motion, never, never, never, X>, that: HKT.Kind<Motion, never, never, never, X>) => boolean,
) => ({
/** A functor preserves identity morphisms. */
map_id: <X>(value: HKT.Kind<Motion, never, never, never, X>): boolean => equivalence<X>(instance.map<X, X>(Function.identity<X>)(value), Function.identity<HKT.Kind<Motion, never, never, never, X>>(value)),
/** A functor preserves composition. */
map_comp: <X, Y, Z>(f: (x: X) => Y, g: (y: Y) => Z, value: HKT.Kind<Motion, never, never, never, X>): boolean => equivalence<Z>(instance.map<X, Z>(Function.flow(f, g))(value), Function.flow(instance.map<X, Y>(f), instance.map<Y, Z>(g))(value)),
});

/** A gear train, which moves every state by one gear and then by another. */
export interface GearTrain<in out Driver extends HKT.TypeLambda, out Follower extends HKT.TypeLambda> extends HKT.TypeLambda {
readonly type: HKT.Kind<Follower, never, never, never, HKT.Kind<Driver, never, never, never, this['Target']>>;
}

/** Gives the gear of a gear train from the gears of its driver and its follower. */
export const gearTrain = <Driver extends HKT.TypeLambda, Follower extends HKT.TypeLambda>(driver: Gear<Driver>, follower: Gear<Follower>): Gear<GearTrain<Driver, Follower>> => gear<GearTrain<Driver, Follower>>({ map: (f) => (value) => follower.map(driver.map(f))(value) });
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.fileOf `TranslatorTest `Geometry `TranslatorTest.Fixture.Clock)

/--
info: // Written by the translator from `TranslatorTest.Fixture.Bell`, so every change by hand is lost when the translator runs.
import { Effect, Function, Stream } from 'effect';

import * as Clock from '#src/Fixture/Clock';

/** A bell that rings a chime and moves to its next state. */
export interface Bell<out B, in out V> extends Clock.Clockwork<Clock.ChimesFunctor<B>, V> {
/** structure morphism of the coalgebra */
readonly str: (v: V) => readonly [B, V];
}

/** Creates a bell from the function that gives its chime and its next state. */
export const make = <B, V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => readonly [B, V];
}): Bell<B, V> => of(fields);

/** Creates a clockwork from its fields, as every other constructor of a clockwork does. */
export const of = <B, V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => readonly [B, V];
}): Bell<B, V> => ({ str: fields.str, pipe: Clock.clockworkPipeMethod, [Clock.clockworkTypeId]: Clock.clockworkTypeId });

/** The peal of a bell, the stream of the chimes that it rings from a state on. */
export const peal = <B, V>(
bell: Bell<B, V>,
state: V,
): Stream.Stream<B> => Stream.unfold(state, Function.flow(bell.str, Effect.succeed));

/** The answer of a bell to the chimes it hears, every chime it hears with the chime it rings. */
export function answer<B, V, E = never, R = never>(bell: Bell<B, V>, state: V, heard: Stream.Stream<B, E, R>): Stream.Stream<readonly [B, B], E, R>;
export function answer<B, V>(bell: Bell<B, V>, state: V): <E = never, R = never>(heard: Stream.Stream<B, E, R>) => Stream.Stream<readonly [B, B], E, R>;
export function answer<B, V, E, R>(
bell: Bell<B, V>,
state: V,
heard?: Stream.Stream<B, E, R>,
): Stream.Stream<readonly [B, B], E, R> | ((heard: Stream.Stream<B, E, R>) => Stream.Stream<readonly [B, B], E, R>) {
if (heard === undefined) return (piped) => answer(bell, state, piped);
return Stream.zip(heard, peal(bell, state));
}
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.fileOf `TranslatorTest `Geometry `TranslatorTest.Fixture.Bell)

/--
info: // Written by the translator from `TranslatorTest.Fixture.Carillon`, so every change by hand is lost when the translator runs.
import { Effect, Function, type HKT, Result, Stream } from 'effect';

import * as Clock from '#src/Fixture/Clock';

/** The resting functor, which moves no state. */
export interface RestingFunctor extends HKT.TypeLambda {
readonly type: this['Target'];
}

/** Gives the gear of the resting functor, which maps every state as it is. */
export const restingFunctor = (): Clock.Gear<RestingFunctor> => Clock.gear<RestingFunctor>({ map: (f) => (value) => f(value) });

/** A belfry, the monad of the peals that read a rope of type `R` and either fail with a crack of type `E` or ring. */
export interface Belfry<out E, out R> extends HKT.TypeLambda {
readonly type: Effect.Effect<this['Target'], E, R>;
}

/** Gives the gear of a belfry, which maps the chime that a peal rings. */
export const belfry = <E, R>(): Clock.Gear<Belfry<E, R>> => Clock.gear<Belfry<E, R>>({ map: (f) => (value) => Effect.map(value, f) });

/** A carillon that rings a chime and moves to its next state in a monad. */
export interface Carillon<in out B, in out V, out m extends HKT.TypeLambda = RestingFunctor> extends Clock.Clockwork<Clock.GearTrain<Clock.ChimesFunctor<B>, m>, V> {
/** structure morphism of the coalgebra */
readonly str: (v: V) => HKT.Kind<m, never, never, never, readonly [B, V]>;
}

/** Creates a carillon that rings at once from the function that gives its chime and its next state. */
export const make = <B, V>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => HKT.Kind<RestingFunctor, never, never, never, readonly [B, V]>;
}): Carillon<B, V> => of(fields);

/** Creates a clockwork from its fields, as every other constructor of a clockwork does. */
export const of = <B, V, m extends HKT.TypeLambda = RestingFunctor>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => HKT.Kind<m, never, never, never, readonly [B, V]>;
}): Carillon<B, V, m> => ({ str: fields.str, pipe: Clock.clockworkPipeMethod, [Clock.clockworkTypeId]: Clock.clockworkTypeId });

/** Creates a carillon that rings in a peal from the function that gives the peal of its chime and its next state. */
export const makeEffect = <B, V, E, R>(fields: {
/** structure morphism of the coalgebra */
readonly str: (v: V) => HKT.Kind<Belfry<E, R>, never, never, never, readonly [B, V]>;
}): Carillon<B, V, Belfry<E, R>> => of(fields);

/** The rounds of a carillon, every chime that it rings with the next state. */
export const rounds = <B, V>(
carillon: Carillon<B, V>,
state: V,
): Stream.Stream<readonly [B, V]> => Stream.unfold(state, Function.flow((current: V) => {
const step = carillon.str(current);
return [step, step[1]] as const;
}, Effect.succeed));

/** The carillon that rings two carillons side by side and keeps the chime of the first after a choice, upon the pairs of their states. */
export function pair<B, FirstV, SecondV>(first: Carillon<B, FirstV>, second: Carillon<B, SecondV>, choice: (chime: B) => B): Carillon<B, readonly [FirstV, SecondV]>;
export function pair<B, SecondV>(second: Carillon<B, SecondV>, choice: (chime: B) => B): <FirstV>(first: Carillon<B, FirstV>) => Carillon<B, readonly [FirstV, SecondV]>;
export function pair<B, FirstV, SecondV>(
...args: readonly [Carillon<B, FirstV>, Carillon<B, SecondV>, (chime: B) => B] | readonly [Carillon<B, SecondV>, (chime: B) => B]
): Carillon<B, readonly [FirstV, SecondV]> | ((first: Carillon<B, FirstV>) => Carillon<B, readonly [FirstV, SecondV]>) {
if (args.length === 2) {
const second = args[0];
const choice = args[1];
return (piped) => pair(piped, second, choice);
} else {
const first = args[0];
const second = args[1];
const choice = args[2];
return of({ str: ([firstState, secondState]: readonly [FirstV, SecondV]) => {
const firstStep = first.str(firstState);
const secondStep = second.str(secondState);
return [choice(firstStep[0]), [firstStep[1], secondStep[1]] as const] as const;
} });
}
}

/** The tolls of a carillon, a pause before every chime that it rings. */
export const tolls = <B, V>(
carillon: Carillon<B, V>,
state: V,
): Stream.Stream<Result.Result<B, void>> => Stream.map(rounds(carillon, state), (round) => Result.succeed(round[0]));
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.fileOf `TranslatorTest `Geometry `TranslatorTest.Fixture.Carillon)

/--
info: // Written by the translator from `Falkara.Cli.Filename`, so every change by hand is lost when the translator runs.
import { Array, Option, Schema } from 'effect';

/**
 * The greatest number of bytes in a filename that every system conforming to the X/Open System Interfaces accepts.
 *
 * @see https://doi.org/10.1109/IEEESTD.2024.10555529 {_XOPEN_NAME_MAX}
 */
export const maximumFilenameLength: number = 255;

/**
 * The names that Windows reserves for devices, alone or followed by an extension.
 *
 * @see https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions
 */
export const reservedNames: ReadonlyArray<string> = ['CON', 'PRN', 'AUX', 'NUL', 'COM1', 'COM2', 'COM3', 'COM4', 'COM5', 'COM6', 'COM7', 'COM8', 'COM9', 'LPT1', 'LPT2', 'LPT3', 'LPT4', 'LPT5', 'LPT6', 'LPT7', 'LPT8', 'LPT9'];

/**
 * The characters of the portable filename character set.
 *
 * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.265
 */
export const portableFilenameCharacters: ReadonlyArray<string> = ['A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'I', 'J', 'K', 'L', 'M', 'N', 'O', 'P', 'Q', 'R', 'S', 'T', 'U', 'V', 'W', 'X', 'Y', 'Z', 'a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l', 'm', 'n', 'o', 'p', 'q', 'r', 's', 't', 'u', 'v', 'w', 'x', 'y', 'z', '0', '1', '2', '3', '4', '5', '6', '7', '8', '9', '.', '_', '-'];

/**
 * Tells whether a character is in the portable filename character set.
 *
 * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.265
 */
export const isPortableFilenameCharacter = (
character: string,
): boolean => portableFilenameCharacters.includes(character);

/**
 * Tells whether a name is a portable filename, 1 to 255 characters of the portable filename character set.
 *
 * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.264
 */
export const isPortableFilename = (
name: string,
): boolean => {
const characters = globalThis.Array.from(name);
return 1 <= characters.length && characters.length <= maximumFilenameLength && characters.every((character) => isPortableFilenameCharacter(character));
};

/**
 * Tells whether a name starts with a hyphen-minus, which a program takes as an option when the name is passed as an argument on the command line.
 *
 * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.264
 */
export const hasLeadingHyphenMinus = (
name: string,
): boolean => Option.exists(Array.head(globalThis.Array.from(name)), (character) => character === '-');

/**
 * Tells whether a name ends with a period, which Windows drops from the name of a file or a directory.
 *
 * @see https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions
 */
export const hasTrailingPeriod = (
name: string,
): boolean => Option.exists(Array.last(globalThis.Array.from(name)), (character) => character === '.');

/**
 * Tells whether a name is one that Windows reserves for a device, alone or followed by an extension, in either case.
 *
 * @see https://learn.microsoft.com/en-us/windows/win32/fileio/naming-a-file#naming-conventions
 */
export const isReservedName = (
name: string,
): boolean => {
const characters = globalThis.Array.from(name);
return reservedNames.includes((<A>(values: ReadonlyArray<A>, predicate: (value: A) => boolean) => values.every(predicate) ? values : values.slice(0, values.findIndex((value) => !predicate(value))))(characters, (character) => character !== '.').map((character) => 'a' <= character && character <= 'z' ? character.toUpperCase() : character).join(''));
};

/**
 * Tells whether a name is a filename that names a file or a directory in the same way on every system, a portable filename that starts with no hyphen-minus, ends with no period, and is no name that Windows reserves.
 *
 * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.146
 */
export const isFilename = (
name: string,
): boolean => {
const state = globalThis.Array.from(name).reduce(([count, [portable, [leadingHyphenMinus, [_trailingPeriod, [extended, device]]]]]: readonly [number, readonly [boolean, readonly [boolean, readonly [boolean, readonly [boolean, string]]]]], character): readonly [number, readonly [boolean, readonly [boolean, readonly [boolean, readonly [boolean, string]]]]] => [count + 1, [portable && isPortableFilenameCharacter(character), [leadingHyphenMinus || count === 0 && character === '-', [character === '.', [extended || character === '.', extended || character === '.' ? device : device + ('a' <= character && character <= 'z' ? character.toUpperCase() : character)] as const] as const] as const] as const] as const, [0, [true, [false, [false, [false, ''] as const] as const] as const] as const] as const);
const count = state[0];
const portable = state[1][0];
const leadingHyphenMinus = state[1][1][0];
const trailingPeriod = state[1][1][1][0];
const device = state[1][1][1][1][1];
return 1 <= count && count <= maximumFilenameLength && portable && !leadingHyphenMinus && !trailingPeriod && !reservedNames.includes(device);
};

/**
 * A schema that decodes a filename from a string, failing where the string would name a file or a directory differently on some system.
 *
 * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.146
 */
export const Filename = Schema.String.pipe(Schema.check(Schema.makeFilter(isFilename)), Schema.brand('Filename'));

/**
 * A filename that names a file or a directory in the same way on every system.
 *
 * @see https://doi.org/10.1109/IEEESTD.2024.10555529 3.146
 */
export type Filename = typeof Filename.Type;
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  Translator.Lean.Source.recordAddresses
  IO.print (← Translator.fileOf `Falkara.Cli `Falkara.Cli `Falkara.Cli.Filename)

module

meta import Translator.Translate
import Falkara.Linter.Bibliography -- shake: keep
import Translation.Rules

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
once.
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

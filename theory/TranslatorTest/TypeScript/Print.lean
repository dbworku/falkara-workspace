module

meta import TypeScript.Print
meta import TypeScript.Name

/-!
# Print

The module defines the checks of the text of a module of TypeScript against the text that the
translator writes: a module of declarations with its header and its groups of imports, a module of
tests whose blocks set every documented test apart by a blank line, and the modules that read a
built-in object by its bare name where no name of the file hides it and after {lit}`globalThis`
otherwise, with the names that no binding takes for that reason.

## Implementation Notes

The checks compare the printed text with the text that the translator writes by {lit}`#guard_msgs`
on {lit}`#eval`, as {lit}`#guard` emits no message on success, which the linter
{option}`linter.hashCommand` of Mathlib refuses, and the expected TypeScript stands in each check
as the translator writes it.
-/

open Translator.TypeScript

/--
info: // Written by the translator from `TranslatorTest.Fixture.Point`, so every change by hand is lost when the translator runs.
import { Brand, type Option, Schema } from 'effect';

import * as Coordinate from '#src/Fixture/Coordinate.theory';
import type * as Module from '#src/Fixture/Point';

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
export type PointAt = (coordinate: Coordinate.Coordinate) => Option.Option<Point>;

/** A contract of the functions of the theory that the module `Fixture/Point` of the package implements. */
interface Contract {
/** Gives the point at a coordinate. */
readonly pointAt: PointAt;
}

/** A check of the module `Fixture/Point` of the package, which fails to compile where the module leaves a function of the contract out or gives the function another type. */
type _Implemented<Implementation extends Contract = typeof Module> = Implementation;
-/
#guard_msgs in
#eval IO.print (Module.print {
  header := "Written by the translator from `TranslatorTest.Fixture.Point`, so every \
    change by hand is lost when the translator runs."
  imports := [
    [.named false [⟨false, "Brand"⟩, ⟨true, "Option"⟩, ⟨false, "Schema"⟩] "effect"],
    [.namespaced false "Coordinate" "#src/Fixture/Coordinate.theory",
      .namespaced true "Module" "#src/Fixture/Point"]]
  statements := [
    .constant (some ⟨"A schema of a point, which decodes its first coordinate.", []⟩) true "Point"
      none
      (.call
        (.member
          (.call (.symbol (.effect "Schema" "Struct"))
            [.object [.mk (some ⟨"The first coordinate of the point.", []⟩) "first"
              (.member (.identifier "Coordinate") "Coordinate")]])
          "pipe")
        [.call (.symbol (.effect "Schema" "brand")) [.literal (.string "Point")]]),
    .typeAlias (some ⟨"A point by its first coordinate.", []⟩) true "Point" []
      (.query (.qualified "Point" "Type")),
    .constant (some ⟨"Brands a point from its first coordinate without a check.", []⟩) true "make"
      none
      (.call
        (.instantiation (.symbol (.effect "Brand" "nominal")) [.reference (.identifier "Point") []])
        []),
    .typeAlias (some ⟨"Gives the point at a coordinate.", []⟩) true "PointAt" []
      (.function []
        [.mk (.identifier "coordinate")
          (some (.reference (.qualified "Coordinate" "Coordinate") []))]
        (.reference (.symbol (.effect "Option" "Option")) [.reference (.identifier "Point") []])),
    .interface
      (some ⟨"A contract of the functions of the theory that the module `Fixture/Point` of the \
        package implements.", []⟩)
      false "Contract" [] none
      [.property (some ⟨"Gives the point at a coordinate.", []⟩) "pointAt"
        (.reference (.identifier "PointAt") [])],
    .typeAlias
      (some ⟨"A check of the module `Fixture/Point` of the package, which fails to compile where \
        the module leaves a function of the contract out or gives the function another type.", []⟩)
      false "_Implemented"
      [.mk .inferred "Implementation" (some (.reference (.identifier "Contract") []))
        (some (.query (.identifier "Module")))]
      (.reference (.identifier "Implementation") [])] })

/--
info: // Written by the translator from `TranslatorTest.Fixture.Point`, so every change by hand is lost when the translator runs.
import { describe, expect, it } from '@effect/vitest';
import { Equal, Option } from 'effect';

import * as Coordinate from '#src/Fixture/Coordinate';
import * as Point from '#src/Fixture/Point';

describe('Fixture/Point', () => {
/** The point at a coordinate is the point whose first coordinate it is. */
it.prop('pointAt_first', { coordinate: Coordinate.Coordinate }, ({ coordinate }) => {
const actual = Point.pointAt(coordinate);
const expected = Option.some(Point.make({ first: coordinate }));
expect(actual).toEqual(expected);
});

/** The points at two equal coordinates are equal. */
it.prop('pointAt_eq', { first: Coordinate.Coordinate, second: Coordinate.Coordinate }, ({ first, second }) => {
if (!Equal.equals(first, second)) {
return;
}
const actual = Point.pointAt(first);
const expected = Point.pointAt(second);
expect(actual).toEqual(expected);
});
});
-/
#guard_msgs in
#eval IO.print (Module.print {
  header := "Written by the translator from `TranslatorTest.Fixture.Point`, so every \
    change by hand is lost when the translator runs."
  imports := [
    [.named false [⟨false, "describe"⟩, ⟨false, "expect"⟩, ⟨false, "it"⟩] "@effect/vitest",
      .named false [⟨false, "Equal"⟩, ⟨false, "Option"⟩] "effect"],
    [.namespaced false "Coordinate" "#src/Fixture/Coordinate",
      .namespaced false "Point" "#src/Fixture/Point"]]
  statements := [
    .expression none
      (.call (.identifier "describe")
        [.literal (.string "Fixture/Point"),
          .arrow [] [] .inline none (.block [
            .expression
              (some ⟨"The point at a coordinate is the point whose first coordinate it is.", []⟩)
              (.call (.member (.identifier "it") "prop")
                [.literal (.string "pointAt_first"),
                  .object [.mk none "coordinate" (.member (.identifier "Coordinate") "Coordinate")],
                  .arrow [] [.mk (.object [("coordinate", .identifier "coordinate")]) none] .inline
                    none (.block [
                    .constant none false "actual" none
                      (.call (.member (.identifier "Point") "pointAt") [.identifier "coordinate"]),
                    .constant none false "expected" none
                      (.call (.symbol (.effect "Option" "some"))
                        [.call (.member (.identifier "Point") "make")
                          [.object [.mk none "first" (.identifier "coordinate")]]]),
                    .expression none
                      (.call (.member (.call (.identifier "expect") [.identifier "actual"])
                        "toEqual") [.identifier "expected"])])]),
            .expression (some ⟨"The points at two equal coordinates are equal.", []⟩)
              (.call (.member (.identifier "it") "prop")
                [.literal (.string "pointAt_eq"),
                  .object [
                    .mk none "first" (.member (.identifier "Coordinate") "Coordinate"),
                    .mk none "second" (.member (.identifier "Coordinate") "Coordinate")],
                  .arrow []
                    [.mk
                      (.object [("first", .identifier "first"), ("second", .identifier "second")])
                      none]
                    .inline none (.block [
                    .returnIf (.not (.call (.symbol (.effect "Equal" "equals"))
                      [.identifier "first", .identifier "second"])),
                    .constant none false "actual" none
                      (.call (.member (.identifier "Point") "pointAt") [.identifier "first"]),
                    .constant none false "expected" none
                      (.call (.member (.identifier "Point") "pointAt") [.identifier "second"]),
                    .expression none
                      (.call (.member (.call (.identifier "expect") [.identifier "actual"])
                        "toEqual") [.identifier "expected"])])])])])] })

/--
info: // Written by the translator.
import { Array } from 'effect';

export const characters = (name: string) => globalThis.Array.from(name);
export const lesser = (a: number, b: number) => Math.min(a, b);
export const custom = (a: number) => globalThis.Object.is(a, 0);
-/
#guard_msgs in
#eval IO.print (Module.print {
  header := "Written by the translator."
  imports := [[.named false [⟨false, "Array"⟩] "effect"]]
  statements := [
    .constant none true "characters" none
      (.arrow [] [.mk (.identifier "name") (some (.keyword .string))] .inline none
        (.expression (.call (.member (.symbol (.global "Array")) "from") [.identifier "name"]))),
    .constant none true "lesser" none
      (.arrow [] [.mk (.identifier "a") (some (.keyword .number)),
          .mk (.identifier "b") (some (.keyword .number))] .inline none
        (.expression (.call (.member (.symbol (.global "Math")) "min")
          [.identifier "a", .identifier "b"]))),
    .constant none true "custom" none
      (.arrow [] [.mk (.identifier "a") (some (.keyword .number))] .inline none
        (.expression (.call (.member (.symbol (.global "Object")) "is")
          [.identifier "a", .literal (.number 0)])))] })

/--
info: // Written by the translator.
export const Math = 1;
export const characters = (name: string) => Array.from(name);
export const lesser = (a: number, b: number) => globalThis.Math.min(a, b);
-/
#guard_msgs in
#eval IO.print (Module.print {
  header := "Written by the translator."
  imports := []
  statements := [
    .constant none true "Math" none (.literal (.number 1)),
    .constant none true "characters" none
      (.arrow [] [.mk (.identifier "name") (some (.keyword .string))] .inline none
        (.expression (.call (.member (.symbol (.global "Array")) "from") [.identifier "name"]))),
    .constant none true "lesser" none
      (.arrow [] [.mk (.identifier "a") (some (.keyword .number)),
          .mk (.identifier "b") (some (.keyword .number))] .inline none
        (.expression (.call (.member (.symbol (.global "Math")) "min")
          [.identifier "a", .identifier "b"])))] })

/-- info: [true, true, true, false] -/
#guard_msgs in
#eval IO.print (["Math", "Array", "globalThis", "math"].map isForbiddenBinder)

/-- info: ["(yes)", "(no)", "9007199254740993 === 9007199254740992 ? yes : no"] -/
#guard_msgs in
#eval
  let choose (a b : Nat) := Expression.conditional
    (.binary .strictEquals (.literal (.number a)) (.literal (.number b))) (.identifier "yes") (.identifier "no")
  [(choose 0 0).print, (choose 8 0).print, (choose (2^53 + 1) (2^53)).print]

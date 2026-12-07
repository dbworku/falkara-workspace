module

public import TranslatorTest.Fixture.Coordinate

meta import Translator.Translate
import Binding.Effect.ExportTypeScript
import Translation.Command
import Translation.Rules


/-!
# Declaration

The module defines the checks of the declarations of TypeScript that the declarations of the theory
take: a structure takes a branded schema with its fields, the type the schema decodes, and a
constructor that brands a value, a function takes a type of its signature, and a value takes a
constant that holds the value, a rational number as an integer or a quotient and a structure as its
constructor, from the right side of its equation where the rules give it one, all named without the
namespace of their module and with their documentation comments. A function value takes the name of
its type where its type is a type parameter, such as {lit}`state` for {lit}`State`, and {lit}`value`
otherwise. A value of a type with no value in TypeScript, a value of a structure of another module,
and a declaration that the theory never gives a counterpart in TypeScript take none.
-/

public section

namespace Geometry

/-- The structure that the checks write. -/
structure Point where
  /-- The first coordinate of the point. -/
  x : Rat
  /-- The second coordinate of the point. -/
  y : Rat

export_typescript Point
  r"The structure that the checks write."
  (x
    r"The first coordinate of the point.")
  (y
    r"The second coordinate of the point.")
  schema
    r"A schema of the structure that the checks write, which decodes its two coordinates."
  constructor
    r"Brands the structure that the checks write from its two coordinates without a check."

/-- The function that the checks write, a function of a structure. -/
def Point.sum (point : Point) : Rat :=
  point.x + point.y

export_typescript Point.sum
  r"The function that the checks write, a function of a structure."

/-- The function that the checks write. -/
def pointOf (coordinate : Rat) : Option Point :=
  some ⟨coordinate, coordinate⟩

export_typescript pointOf
  r"The function that the checks write."

/-- The rational value that the checks write. -/
def origin : Rat :=
  0

export_typescript origin
  r"The rational value that the checks write."

/-- The value of a structure that the checks write. -/
def corner : Point :=
  ⟨1 / 2, -3⟩

export_typescript corner
  r"The value of a structure that the checks write."

/-- The value that the checks write from its equation, as the kernel of Lean never reduces its
definition. -/
noncomputable def tenth : Rat :=
  Classical.choose (⟨1 / 10, rfl⟩ : ∃ value : Rat, value = 1 / 10)

export_typescript tenth
  r"The value that the checks write from its equation."

/-- The value that the checks write is a tenth. -/
theorem tenth_eq : tenth = 1 / 10 :=
  Classical.choose_spec (⟨1 / 10, rfl⟩ : ∃ value : Rat, value = 1 / 10)

/-- The value that the checks refuse, as an option has no value in TypeScript. -/
def missingCoordinate : Option Rat :=
  none

export_typescript missingCoordinate
  r"The value that the checks refuse, as an option has no value in TypeScript."

/-- The value that the checks refuse, as its structure lies in another module. -/
def unitCoordinate : Coordinate :=
  ⟨1⟩

export_typescript unitCoordinate
  r"The value that the checks refuse, as its structure lies in another module."

/-- The function that the checks leave unmarked. -/
def unmarkedFunction (coordinate : Rat) : Rat :=
  coordinate

end Geometry

translation_value Geometry.tenth Geometry.tenth_eq

/--
info: /** A schema of the structure that the checks write, which decodes its two coordinates. */
export const Point = Schema.Struct({
/** The first coordinate of the point. */
x: Schema.Rational,
/** The second coordinate of the point. */
y: Schema.Rational,
}).pipe(Schema.brand('Point'));

/** The structure that the checks write. */
export type Point = typeof Point.Type;

/** Brands the structure that the checks write from its two coordinates without a check. */
export const point = Brand.nominal<Point>();
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.Point)

/--
info: /** The function that the checks write, a function of a structure. */
export type PointSum = (point: Point) => Rational.Rational;
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.Point.sum)

/--
info: /** The function that the checks write. */
export type PointOf = (coordinate: Rational.Rational) => Option.Option<Point>;
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.pointOf)

/--
info: /** The rational value that the checks write. */
export const origin: Rational.Rational = Rational.fromBigInt(0n);
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.origin)

/--
info: /** The value of a structure that the checks write. */
export const corner: Point = point({ x: Rational.makeUnsafe(1n, 2n), y: Rational.fromBigInt(-3n) });
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.corner)

/--
info: /** The value that the checks write from its equation. */
export const tenth: Rational.Rational = Rational.makeUnsafe(1n, 10n);
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.tenth)

/-- error: `Geometry.missingCoordinate` has no value in TypeScript, as `Option Rat` has none. -/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.missingCoordinate)

/-- error: `Geometry.unitCoordinate` has no value in TypeScript, as `Geometry.Coordinate` lies in another module, whose constructor the file never imports. -/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.unitCoordinate)

/-- error: `Geometry.unmarkedFunction` has no declaration in TypeScript, as the theory never gives it a counterpart in TypeScript. -/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  IO.print (← Translator.declarationOf `Geometry ``Geometry.unmarkedFunction)

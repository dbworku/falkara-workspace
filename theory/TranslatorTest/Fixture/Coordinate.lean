module

import Binding.Effect.ExportTypeScript

/-!
# Coordinate

The module defines the structure that the checks of the translator name from another module of the
theory, a coordinate of a point, a value of the structure, the unit coordinate, and an operation
on coordinates.
-/

@[expose] public section

namespace Geometry

/-- A coordinate of a point. -/
structure Coordinate where
  /-- The value of the coordinate. -/
  value : Rat

export_typescript Coordinate
  r"A coordinate of a point."
  (value
    r"The value of the coordinate.")
  schema
    r"A schema of a coordinate of a point, which decodes its value."
  constructor
    r"Brands a coordinate from its value without a check."

/-- The coordinate whose value is 1. -/
def unit : Coordinate :=
  ⟨1⟩

export_typescript unit
  r"The coordinate whose value is 1."

/-- The coordinate shifted by an offset. -/
def Coordinate.shift (coordinate : Coordinate) (offset : Rat) : Coordinate :=
  ⟨coordinate.value + offset⟩

export_typescript Coordinate.shift
  r"The coordinate shifted by an offset."

end Geometry

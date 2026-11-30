module

public import TranslatorTest.Fixture.Coordinate

import Binding.Effect.ExportTypeScript

/-!
# Point

The module defines the structure and the function that the checks of the translator write, a point
by its first coordinate and the point at a coordinate, both of which name the coordinate of another
module of the theory, and the theorems that the checks write as tests, one with a constructor and
an option and one with a hypothesis.
-/

@[expose] public section

namespace Geometry

/-- A point by its first coordinate. -/
structure Point where
  /-- The first coordinate of the point. -/
  first : Coordinate

export_typescript Point
  r"A point by its first coordinate."
  (first
    r"The first coordinate of the point.")
  schema
    r"A schema of a point, which decodes its first coordinate."
  constructor
    r"Brands a point from its first coordinate without a check."

/-- Gives the point at a coordinate. -/
def pointAt (coordinate : Coordinate) : Option Point :=
  some ⟨coordinate⟩

export_typescript pointAt
  r"Gives the point at a coordinate."

/-- The point at a coordinate is the point whose first coordinate it is. -/
theorem pointAt_first (coordinate : Coordinate) : pointAt coordinate = some ⟨coordinate⟩ :=
  rfl

export_typescript pointAt_first
  r"The point at a coordinate is the point whose first coordinate it is."

/-- The points at two equal coordinates are equal. -/
theorem pointAt_eq (first second : Coordinate) (same : first = second) :
    pointAt first = pointAt second := by
  rw [same]

export_typescript pointAt_eq
  r"The points at two equal coordinates are equal."

end Geometry

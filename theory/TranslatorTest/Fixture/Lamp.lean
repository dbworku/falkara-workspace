module

import Binding.Effect.ExportTypeScript

/-!
# Lamp

The module defines a bundled structure, a lamp, and the lantern, which labels the lamp and which the
checks of the translator write from another module, with the clauses of the command
{lit}`export_typescript` that give the type of lights of the lamp the type parameter {lit}`Shade`
and its light the field {lit}`beam` with a comment of its own, and the comments of the primitive
constructor and of the guard of the lantern, which no other declaration labels the lamp beside.
-/

@[expose] public section

namespace Geometry

/-- A lamp that shows a light of its type of lights. -/
structure Lamp where
  /-- The type of the lights of the lamp. -/
  Light : Type
  /-- The light that the lamp shows. -/
  light : Light

/-- A lantern, a lamp that shows a light. -/
abbrev Lantern := Lamp

export_typescript Lantern
  r"A lantern, a lamp that shows a light."
  (Light → "Shade")
  (light → "beam"
    r"The beam that the lamp casts.")
  constructor
    r"Creates a lantern from the beam that it casts."
  primitiveConstructor
    r"Creates a lantern from its fields, as every other constructor of a lantern does."
  guard
    r"Tells whether a value is a lantern."

end Geometry

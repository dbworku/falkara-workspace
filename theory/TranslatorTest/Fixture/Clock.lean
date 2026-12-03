module

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Types.Products

import Binding.Effect.ExportTypeScript

/-!
# Clock

The module defines the bundled structures that the checks of the translator write, a clock, which is
a coalgebra of the identity functor on types of Mathlib: a field whose value is a type, its state
space, and a field whose value is a morphism of the category of types into the object of a functor,
its transition, and a chiming clock, which is a coalgebra of the functor $`X \mapsto B \times X`, a
transition into a pair, with a type parameter of its own, its chimes. The module defines as well a
clockwork, the coalgebra of Mathlib as it stands, with its category and its functor as parameters,
which labels the coalgebra of Mathlib and so is the root of every clock, with the comments of its
primitive constructor and of its guard, the functor of the chimes, a functor on types that the
checks write as a type lambda of Effect, and the curried functor of the chimes, the product functor
of Mathlib as it stands, which the checks write as a type lambda with a type parameter for the type
of chimes, the curried functor of the dials, the coyoneda embedding of Mathlib as it stands, which
maps the opposite of the types and which the checks write as a type lambda with a type parameter
for the type of settings, named {lit}`Setting` by a clause of the command
{lit}`export_typescript`, a gear, the functor of Mathlib as it stands, which the checks write as a
type class of Effect with its action on types named {lit}`Motion` by a clause of the command, and a
gear train, the composite of Mathlib as it stands, which the checks write as a type lambda with a
type parameter for each of its functors, named {lit}`Driver` and {lit}`Follower` by the command.
-/

@[expose] public section

namespace Geometry

open CategoryTheory

universe u

/-- A clock that ticks from every state to its next state. -/
abbrev Clock : Type (u + 1) :=
  Endofunctor.Coalgebra (𝟭 (Type u))

/-- A clock that chimes and ticks from every state to its next state. -/
abbrev ChimingClock (B : Type u) : Type (u + 1) :=
  Endofunctor.Coalgebra (Limits.Types.binaryProductFunctor.obj B)

/-- A clockwork that moves every state by a functor. -/
abbrev Clockwork := @Endofunctor.Coalgebra

/-- The functor of the chimes, which gives a chime and the next state. -/
abbrev ChimeFunctor (B : Type u) : Type u ⥤ Type u :=
  Limits.Types.binaryProductFunctor.obj B

/-- The curried functor of the chimes, which maps every type of chimes to the functor of the
chimes. -/
abbrev chimesFunctor := Limits.Types.binaryProductFunctor

/-- The curried functor of the dials, which maps every type of settings to the functor that turns a
setting into the next state. -/
abbrev dialsFunctor := @coyoneda

/-- A gear, a functor that a clockwork moves its states by. -/
abbrev Gear := @CategoryTheory.Functor

/-- A gear train, which moves every state by one gear and then by another. -/
abbrev GearTrain := @Functor.comp

export_typescript Clock
  r"A clock that ticks from every state to its next state."
  constructor
    r"Creates a clock from the function that gives its next state."

export_typescript ChimingClock
  r"A clock that chimes and ticks from every state to its next state."
  constructor
    r"Creates a chiming clock from the function that gives its chime and its next state."

export_typescript Clockwork
  r"A clockwork that moves every state by a functor."
  (str
    r"structure morphism of the coalgebra")
  constructor
    r"Creates a clockwork from the function that moves a state by its functor."
  primitiveConstructor
    r"Creates a clockwork from its fields, as every other constructor of a clockwork does."
  guard
    r"Tells whether a value is a clockwork."

export_typescript ChimeFunctor
  r"The functor of the chimes, which gives a chime and the next state."
  instance
    r"Gives the gear of the functor of the chimes, which maps the next state and keeps the
    chime."

export_typescript chimesFunctor
  r"The curried functor of the chimes, which maps every type of chimes to the functor of the
  chimes."
  instance
    r"Gives the gear of the functor of the chimes at a type of chimes."

export_typescript dialsFunctor
  r"The curried functor of the dials, which maps every type of settings to the functor that turns
  a setting into the next state."
  (k → "Setting")
  instance
    r"Gives the gear of the functor of the dials at a type of settings."

export_typescript Gear
  r"A gear, a functor that a clockwork moves its states by."
  (obj → "Motion")
  (map
    r"The action of a functor on morphisms.")
  (map_id
    r"A functor preserves identity morphisms.")
  (map_comp
    r"A functor preserves composition.")
  constructor
    r"Creates a gear from its action on morphisms."
  axioms
    r"Gives the axioms of a gear as predicates that tell whether a gear keeps them."

export_typescript GearTrain
  r"A gear train, which moves every state by one gear and then by another."
  (F → "Driver")
  (G → "Follower")
  instance
    r"Gives the gear of a gear train from the gears of its driver and its follower."

end Geometry

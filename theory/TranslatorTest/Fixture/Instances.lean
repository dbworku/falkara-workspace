module

public import TranslatorTest.Fixture.Organ

import Translation.Command

/-!
# Instances

The module states the action on a morphism of every functor of the fixtures that the checks of the
translator give an instance, as an equation at a value, which {name}`rfl` proves, and gives every
functor its equation, as {lit}`Translation.Instances` gives the functors of the theory theirs: the
functors of the chimes and of the tones apply the morphism to the second component, the functor of
the dials to the result of the function, the gear train applies the action of its follower on the
action of its driver, the resting functor applies the morphism, and the belfry maps the value by
the morphism.

## Implementation Notes

The equation binds the morphism {lit}`f`, the value {lit}`value`, and every functor that the
instance takes by the name that the instance takes it in a target, such as {lit}`Driver`, as the
equations of the theory do.
-/

@[expose] public section

namespace Geometry.Instances

open CategoryTheory

universe u

/-- The functor of the chimes applies a morphism to the next state. -/
theorem chime {B X Y : Type u} (f : X ⟶ Y) (value : (ChimeFunctor B).obj X) :
    ((ChimeFunctor B).map f) value = ((value : B × X).1, f (value : B × X).2) :=
  rfl

/-- The curried functor of the chimes applies a morphism to the next state. -/
theorem chimes {B X Y : Type u} (f : X ⟶ Y) (value : (chimesFunctor.obj B).obj X) :
    ((chimesFunctor.obj B).map f) value = ((value : B × X).1, f (value : B × X).2) :=
  rfl

/-- The curried functor of the tones applies a morphism to the next state. -/
theorem tones {Tone X Y : Type u} (f : X ⟶ Y) (value : (tonesFunctor.obj Tone).obj X) :
    ((tonesFunctor.obj Tone).map f) value = ((value : Tone × X).1, f (value : Tone × X).2) :=
  rfl

/-- The curried functor of the dials applies a morphism to the next state that a setting gives. -/
theorem dials {Setting X Y : Type u} (f : X ⟶ Y) (value : Setting ⟶ X) :
    ((dialsFunctor.obj (Opposite.op Setting)).map f) value =
      TypeCat.ofHom fun setting ↦ f (value setting) :=
  rfl

/-- The gear train applies the action of its follower on the action of its driver. -/
theorem gearTrain (Driver Follower : Type u ⥤ Type u) {X Y : Type u} (f : X ⟶ Y)
    (value : (GearTrain Driver Follower).obj X) :
    ((GearTrain Driver Follower).map f) value = (Follower.map (Driver.map f)) value :=
  rfl

/-- The resting functor applies a morphism. -/
theorem resting {X Y : Type u} (f : X ⟶ Y) (value : (restingFunctor (Type u)).obj X) :
    ((restingFunctor (Type u)).map f) value = f value :=
  rfl

/-- The belfry maps the value of a peal by a morphism. -/
theorem belfry {E R X Y : Type u} (f : X ⟶ Y) (value : (ofTypeFunctor (Belfry E R)).obj X) :
    ((ofTypeFunctor (Belfry E R)).map f) value =
      @Functor.map (ReaderT R (Except E)) _ _ _ f value :=
  rfl

end Geometry.Instances

translation_instance Geometry.ChimeFunctor Geometry.Instances.chime
translation_instance Geometry.chimesFunctor Geometry.Instances.chimes
translation_instance Geometry.tonesFunctor Geometry.Instances.tones
translation_instance Geometry.dialsFunctor Geometry.Instances.dials
translation_instance Geometry.GearTrain Geometry.Instances.gearTrain
translation_instance Geometry.restingFunctor Geometry.Instances.resting
translation_instance Geometry.Belfry Geometry.Instances.belfry

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Simulation.Functor
public import Falkara.Simulation.Functor.BinaryCoproductFunctor
public import Falkara.Simulation.Functor.BinaryProductFunctor
public import Falkara.Simulation.Functor.EffectFunctor
public import Falkara.Simulation.Functor.ExponentFunctor

import Falkara.TranslationRule

/-!
# Instances

The module states the action on a morphism of every functor that the theory gives an instance, as
an equation at a value, which `rfl` proves, and gives every functor its equation, which a
translator reads as the body of the instance of the functor: the identity applies the morphism,
the composite applies the action of its second functor on the action of its first, the constant
functor keeps the value, the functor of the binary products applies the morphism to the second
component, the functor of the exponents to the result of the function, and the functors of the
binary coproducts and of the effects map the value by the morphism. A test checks the laws of every
instance at the value that its equation binds, and of the composite at a sample, the functor of a
Mealy machine, the composite of the functor of the binary products and then the functor of the
exponents.

## Implementation Notes

The action of a functor of Mathlib on a morphism is a field of the functor, written in the terms of
Mathlib, such as the lift of a cone of the binary products, which no rule reads, so the module
states the action at a value in the terms that the rules read, and the kernel of Lean checks that
the equation holds by `rfl`. The equation binds the morphism `f`, the value `value`, and every
functor and every type parameter that the instance takes by the name that the instance takes it in
a target, such as `FirstEndofunctor` and `R`, so a test gives the requirements of a computation
the type parameter of their name.

The value of a composite is the value of a functor that is a variable of its equation, which has no
data, so a test checks its laws at a sample, a composite of two functors with instances, which the
theory itself composes for a Mealy machine.

The value of a binary product takes the object of the functor, so its components are the fields
that the declaration of the functor names, and the map of a binary coproduct and of an effect names
its functor, the sums and the computations that read requirements and may fail, as Lean infers no
functor from the object of the functor of Mathlib.

The module lies apart from the theory, as the equations serve a translator alone, as the rules of
`Falkara.Translation.Rules` do.
-/

@[expose] public section

namespace Falkara.Translation.Instances

open CategoryTheory

universe u

/-- The identity functor applies a morphism. -/
theorem identity {X Y : Type u} (f : X ⟶ Y) (value : (Simulation.Functor.id (Type u)).obj X) :
    ((Simulation.Functor.id (Type u)).map f) value = f value :=
  rfl

/-- The composite of two functors applies the action of the second functor on the action of the
first. -/
theorem composite (FirstEndofunctor SecondEndofunctor : Type u ⥤ Type u) {X Y : Type u}
    (f : X ⟶ Y) (value : (Simulation.Functor.comp FirstEndofunctor SecondEndofunctor).obj X) :
    ((Simulation.Functor.comp FirstEndofunctor SecondEndofunctor).map f) value =
      (SecondEndofunctor.map (FirstEndofunctor.map f)) value :=
  rfl

/-- A constant functor keeps the value. -/
theorem constant {Constant X Y : Type u} (f : X ⟶ Y)
    (value : ((Simulation.Functor.const (Type u)).obj Constant).obj X) :
    (((Simulation.Functor.const (Type u)).obj Constant).map f) value = value :=
  rfl

/-- The functor of the binary products applies a morphism to the second component. -/
theorem binaryProduct {Factor X Y : Type u} (f : X ⟶ Y)
    (value : (Simulation.binaryProductFunctor.obj Factor).obj X) :
    ((Simulation.binaryProductFunctor.obj Factor).map f) value =
      ((value : Factor × X).1, f (value : Factor × X).2) :=
  rfl

/-- The functor of the exponents applies a morphism to the result of the function. -/
theorem exponent {Exponent X Y : Type u} (f : X ⟶ Y) (value : Exponent ⟶ X) :
    ((Simulation.exponentFunctor.obj (Opposite.op Exponent)).map f) value =
      TypeCat.ofHom fun exponent ↦ f (value exponent) :=
  rfl

/-- The functor of the binary coproducts maps the value of a sum by a morphism. -/
theorem binaryCoproduct {Summand X Y : Type u} (f : X ⟶ Y)
    (value : (Simulation.binaryCoproductFunctor Summand).obj X) :
    ((Simulation.binaryCoproductFunctor Summand).map f) value =
      @Functor.map (Sum Summand) _ _ _ f value :=
  rfl

/-- The functor of the effects maps the value of a computation by a morphism. -/
theorem effect {E R X Y : Type u} (f : X ⟶ Y)
    (value : (ofTypeFunctor (Simulation.EffectFunctor E R)).obj X) :
    ((ofTypeFunctor (Simulation.EffectFunctor E R)).map f) value =
      @Functor.map (ReaderT R (Except E)) _ _ _ f value :=
  rfl

/-- The composite of the functor of the binary products and then the functor of the exponents, the
functor of a Mealy machine at the identity monad, at which a test checks the laws of the instance of
a composite. -/
abbrev compositeSample (Factor Exponent : Type u) : Type u ⥤ Type u :=
  Simulation.Functor.comp (Simulation.binaryProductFunctor.obj Factor)
    (Simulation.exponentFunctor.obj (Opposite.op Exponent))

end Falkara.Translation.Instances

translation_instance Falkara.Simulation.Functor.id Falkara.Translation.Instances.identity
translation_instance Falkara.Simulation.Functor.comp Falkara.Translation.Instances.composite
translation_instance Falkara.Simulation.Functor.const Falkara.Translation.Instances.constant
translation_instance Falkara.Simulation.binaryProductFunctor
  Falkara.Translation.Instances.binaryProduct
translation_instance Falkara.Simulation.exponentFunctor Falkara.Translation.Instances.exponent
translation_instance Falkara.Simulation.binaryCoproductFunctor
  Falkara.Translation.Instances.binaryCoproduct
translation_instance Falkara.Simulation.EffectFunctor Falkara.Translation.Instances.effect
translation_sample Falkara.Simulation.Functor.comp Falkara.Translation.Instances.compositeSample

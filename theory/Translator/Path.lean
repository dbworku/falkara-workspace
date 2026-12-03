/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Mathlib.Init -- shake: keep

/-!
# Path

The module defines the path that a module of the theory of a package or of its binding takes in
the source of the package: the words of the name of the module after the namespace of the theory or
after the directory of the theory in the binding, joined by slashes, such as
{lit}`Colorimetry/Tristimulus` for {lit}`Falkara.Presentation.Colorimetry.Tristimulus` in the
theory {lit}`Falkara.Presentation`, and {lit}`Functor/EffectFunctor` for
{lit}`Binding.Effect.Simulation.Functor.EffectFunctor` in the theory {lit}`Falkara.Simulation`.

## Implementation Notes

The path leaves out the namespace of the theory rather than the first word of the name, as every
theory of a package lies under the namespace {lit}`Falkara`, which the source of the package has
no directory for, and every module of the binding of Effect under {lit}`Binding.Effect`, followed
by the directory of its theory.
-/

public section

namespace Translator

/-- Gives the path of a module of the theory of a package or of its binding, the words of its name
after the namespace of the theory or after the directory of the theory in the binding, joined by
slashes. -/
def pathOf (theory module : Lean.Name) : String :=
  ((module.replacePrefix theory .anonymous).replacePrefix
    (theory.replacePrefix `Falkara `Binding.Effect) .anonymous).toString.replace "." "/"

end Translator

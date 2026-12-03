module

meta import Translator.Path

/-!
# Path

The module defines the checks of the paths that the modules of a theory take in the source of the
package: a module in a folder of the theory takes the folder, a module at the root of the theory
its name alone, and a module of the binding the path after the folder of the theory in the binding.

## Implementation Notes

The checks compare the paths with their expected values by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of Mathlib
refuses.
-/

/-- info: ["Colorimetry/Tristimulus", "Functor", "Functor/EffectFunctor"] -/
#guard_msgs in
#eval [Translator.pathOf `Falkara.Presentation `Falkara.Presentation.Colorimetry.Tristimulus,
  Translator.pathOf `Falkara.Simulation `Falkara.Simulation.Functor,
  Translator.pathOf `Falkara.Simulation `Binding.Effect.Simulation.Functor.EffectFunctor]

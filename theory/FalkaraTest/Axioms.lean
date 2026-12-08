module

import Certificate
import Checker
import Falkara
import Semantics
import Workspace

meta import Lean.CoreM
meta import Lean.Util.CollectAxioms

/-!
# Axioms

The module defines the audit of the axioms of the theory, the workspace boxes, the semantics,
the certificate, and the checker: every declaration of a module of {module}`Falkara`,
{module}`Workspace`, {module}`Semantics`, {module}`Certificate`, or {module}`Checker`, every
theorem, definition, structure, and declaration that Lean derives from them, rests on no axiom
beyond the three of Lean that Mathlib takes, propositional extensionality {name}`propext`, the axiom
of choice {name}`Classical.choice`, and the soundness of quotients {name}`Quot.sound`. A declaration
that rests on another axiom, one that a module declares, {name}`sorryAx`, which a proof left open
gives, the axiom by which {tactic}`native_decide` trusts the compiler of Lean, or
{lit}`Lean.ofReduceBool`, by which a proof does, fails the audit, which names it with the axioms
that it rests on.

## Implementation Notes

The audit takes the axioms of every declaration from {name}`Lean.collectAxioms`, which reads them
from what Lean records of every module as it compiles it, the axioms of every public declaration
through every proof that it rests on, private declarations included, so the audit sees through what
the module system keeps from another module and walks no proof itself.

The audit selects the declarations by their modules rather than by their namespaces, as the
semantics and the certificate declare theirs under {lit}`Translator`, beside those of the
translator, which the audit leaves out.

The audit compares the result with its expected value by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of Mathlib
refuses.
-/

open Lean

/-- info: [] -/
#guard_msgs in
#eval show CoreM (List String) from do
  let environment ← getEnv
  -- The axioms of Lean that Mathlib takes.
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let declarations := environment.constants.map₁.fold (init := []) fun names name _ ↦
    match (environment.getModuleIdxFor? name).bind (environment.header.moduleNames[·.toNat]?) with
    | some module =>
      if [`Falkara, `Workspace, `Semantics, `Certificate, `Checker].any (·.isPrefixOf module) then
        name :: names
      else names
    | none => names
  let violations ← declarations.filterMapM fun name ↦ do
    let axioms := (← collectAxioms name).toList.filter (!allowed.contains ·)
    return if axioms.isEmpty then none else some s!"`{name}` rests on {axioms}"
  return (violations.toArray.qsort (· < ·)).toList

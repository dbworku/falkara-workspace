/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Batteries.Tactic.Lint.Basic
public meta import Citation.Citation
public meta import Lean.Meta.Instances

import Citation.Citation
import Lean.Message
import Lean.ProjFns

/-!
# Linter

The module defines the linter {lit}`counterpart` for a scope, which refuses every definition in the
scope that neither cites the item of a work that it states nor gives the reason it states none, as
the attribute {lit}`counterpart` of {lit}`Citation.Counterpart` records them. A definition is every
declaration of a definition, an abbreviation, a structure, an inductive type, a class, an opaque
constant, or an axiom, every field of a structure included. A project declares the linter with its
scope, as

```
@[env_linter]
meta def counterpart : Batteries.Tactic.Lint.Linter :=
  Citation.Linter.counterpart (Lean.Name.isPrefixOf `Falkara)
```

## Implementation Notes

The linter takes the form of the linters of Batteries, which the lint driver {lit}`runLinter` of a
project runs on every declaration, as {lit}`docBlame` refuses every definition with no
documentation. The driver runs every linter that the attribute {attr}`env_linter` marks in the
environment of a library, with no options of the project, so the project gives the linter its scope
where it declares it.
It leaves out what a person never writes or no other module reads: a private declaration, a
declaration that Lean generates, such as a constructor, a recursor, or an equation, and an instance
with the functions that it declares, such as the decision of equality that
{lit}`deriving DecidableEq` declares, as the statement of an instance is a class at cited types. It
leaves out every theorem as well, as a theorem cites an item where a work states the theorem and
the theorem of the project itself rests on the cited definitions that it names. It leaves out every
declaration of a work, which a citation names rather than cites.

A field of a structure that states no item states none of its own, so the reason of the structure
holds for every field that cites no item.

The scope holds the names of modules, as the modules of a project declare into namespaces that are
not their own, such as {lit}`Stream'`, and a module of the checks lies outside it.
-/

public meta section

namespace Citation.Linter

/-- Gives the linter that refuses every definition of a module in the scope that neither cites the
item of a work that it states nor gives the reason it states none. -/
def counterpart (inScope : Lean.Name → Bool) : Batteries.Tactic.Lint.Linter where
  noErrorsFound := "Every definition in the scope cites the item of a work that it states or gives \
    the reason it states none."
  errorsFound := "DEFINITIONS IN THE SCOPE ARE MISSING A COUNTERPART:"
  isLocal := true
  test declaration := do
    let environment ← Lean.getEnv
    let module := match environment.getModuleIdxFor? declaration with
      | some index => environment.header.moduleNames[index.toNat]?.getD .anonymous
      | none => environment.mainModule
    unless inScope module do
      return none
    if (← Batteries.Tactic.Lint.isPrivateOrAutoDecl declaration) ||
        (← Lean.Meta.isInstance declaration) || (← Lean.Meta.isInstance declaration.getPrefix) then
      return none
    let information ← Lean.getConstInfo declaration
    let kind ← match information with
      | .defnInfo _ => pure "definition"
      | .inductInfo _ => pure "inductive type"
      | .opaqueInfo _ => pure "opaque constant"
      | .axiomInfo _ => pure "axiom"
      | _ => return none
    if information.type == Lean.mkConst ``Citation.Work then
      return none
    if (Citation.citationOf? environment declaration).isSome ||
        (Citation.noCounterpartReasonOf? environment declaration).isSome then
      return none
    if let some projection ← Lean.getProjectionFnInfo? declaration then
      if (Citation.noCounterpartReasonOf? environment projection.ctorName.getPrefix).isSome then
        return none
    return m!"{kind} missing a counterpart: it takes `@[counterpart <work> <label>]` with the item \
      of a work that it states, or `@[counterpart none \"<reason>\"]` with the reason it states \
      none"

end Citation.Linter

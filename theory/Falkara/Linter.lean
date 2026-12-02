/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Citation.Linter

import Citation.Counterpart

/-!
# Linter

The module declares the linter {lit}`counterpart` of the theory, which refuses every definition of
the theory that neither cites the item of a work that it states nor gives the reason it states none,
as the linter of {module}`Citation.Linter` gives it for the scope of the theory, every module whose
name starts with {lit}`Falkara`.

## Implementation Notes

The lint driver {lit}`runLinter` runs every linter in the environment of the root module of a
library, which imports every module of the library, so the linter lies in a module of its own,
which no other module imports.
-/

public meta section

namespace Falkara.Linter

/-- The linter that refuses every definition of the theory that neither cites the item of a work
that it states nor gives the reason it states none. -/
@[env_linter, counterpart none "a construction of the theory itself"]
def counterpart : Batteries.Tactic.Lint.Linter :=
  Citation.Linter.counterpart (Lean.Name.isPrefixOf `Falkara)

end Falkara.Linter

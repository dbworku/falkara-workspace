/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Core.Vocabulary

/-!
# Trust

The module defines the trust that the rule by which a target implements a primitive earns, an
erasure, a structural correspondence, or an assumption with the statement that it assumes, and the
obligation of every target: a target implements a primitive by an assumption only where a vector
checks the primitive.

## Implementation Notes

A structural rule maps a constructor of Lean to a constructor of the target that holds the same
values, such as {name}`Option.some` to {lit}`Option.some`, so it holds by the form of the two
alone, while an assumption, such as that {lit}`Rational.sum` adds two rational numbers, holds only
where a vector checks it against the value that the kernel of Lean computes.

The trust and the obligation name no target, as a vector holds for every target alike, so every
target answers to the same obligation, and the rules of a target lie in its binding.
-/

public section

namespace Translator.Target

/-- The trust that a rule of a target earns. -/
inductive Trust where
  /-- The rule erases a part of Lean that the target has no counterpart of. -/
  | erasure
  /-- The rule maps a constructor of Lean to a constructor of the target of the same values. -/
  | structural
  /-- The rule assumes a statement of the target, which a vector checks. -/
  | assumption (statement : String)
  deriving Repr, BEq

/-- Gives every primitive that a target implements by an assumption that no vector checks, with the
statement that the rule assumes, given the trust of the rule of the target for every primitive that
it implements and whether a primitive has a vector. -/
def unverifiedOf (trust : Core.Primitive → Option Trust) (verified : Core.Primitive → Bool) :
    List (Core.Primitive × String) :=
  Core.Primitive.all.filterMap fun primitive ↦
    match trust primitive with
    | some (.assumption statement) =>
      if verified primitive then none else some (primitive, statement)
    | _ => none

end Translator.Target

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Core.Vocabulary
public import Translator.Refusal
public import TypeScript.Template

/-!
# Target

The module defines the rule by which a target implements a primitive of the translator: a template
of the expression that an application of the primitive takes, with a hole for every argument, and
the trust that the rule earns, an erasure, a structural correspondence, or an assumption with the
statement that it assumes, or the reason why the target does not implement the primitive. The
module defines as well the audit of the rules of a target, which refuses every rule that assumes a
statement no vector checks and every template that holds an expression naming a variable it does
not bind.

## Implementation Notes

A structural rule maps a constructor of Lean to a constructor of the target that holds the same
values, such as `Option.some` to `Option.some`, so it holds by the form of the two alone, while an
assumption, such as that `Rational.sum` adds two rational numbers, holds only where a vector checks
it against the value that the kernel of Lean computes.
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

/-- The rule by which a target implements a primitive. -/
inductive Rule where
  /-- The template of the expression of an application and the trust that the rule earns. -/
  | implemented (template : TypeScript.Template) (trust : Trust)
  /-- The reason why the target does not implement the primitive. -/
  | unavailable (reason : String)
  deriving Repr, BEq

/-- Gives the reason why the target does not implement a primitive, where it does not. -/
def unavailableOf (rule : Core.Primitive → Rule) (primitive : Core.Primitive) : Option String :=
  match rule primitive with
  | .unavailable reason => some reason
  | .implemented .. => none

/-- Gives a refusal for every rule of a target that assumes a statement of its primitive where no
vector checks the primitive, and for every rule whose template holds an expression that names a
variable it does not bind, given the rule of the target and whether a primitive has a vector. -/
def audit (rule : Core.Primitive → Rule) (verified : Core.Primitive → Bool) : List Refusal :=
  Core.Primitive.all.flatMap fun primitive ↦
    match rule primitive with
    | .implemented template trust =>
      let unverified := match trust with
        | .assumption statement =>
          if verified primitive then [] else [Refusal.unverifiedRule primitive.word statement]
        | _ => []
      -- An expression of a template is closed within the depth of a small expression.
      let open_ := (template.closedOf.filter fun expression ↦
        !TypeScript.isClosed [] 64 expression).map
        fun _ ↦ Refusal.openTemplate primitive.word
      unverified ++ open_
    | .unavailable _ => []

end Translator.Target

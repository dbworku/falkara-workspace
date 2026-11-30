/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Translation.Trust
public import TypeScript.Template

/-!
# Rule

The module defines the rule by which a binding implements a primitive of the translator in a runtime
of TypeScript: a template of the expression that an application of the primitive takes, with a hole
for every argument, and the trust that the rule earns, or the reason why the binding does not
implement the primitive, and the reason that a rule gives where it gives one.

## Implementation Notes

The rule lies at the root of the bindings rather than under the binding of Effect, as its form names
no runtime, only the syntax of TypeScript that its template writes, so a second binding to a runtime
of TypeScript takes the same form. A binding to a runtime of another language takes a template of
its own syntax, and the rule takes the type of the template as a parameter then.
-/

public section

namespace Translator.Target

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

end Translator.Target

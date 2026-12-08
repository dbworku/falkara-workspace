/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Binding.Rule
public import Translator.Refusal -- shake: keep

/-!
# Target

The module defines the audit of the rules of a target, which refuses every rule that assumes a
statement no vector checks, as the obligation of {module}`Translation.Trust` states, every
template that holds an expression naming a variable it does not bind, and every function of the
theory that the binding exports and no vector checks, as a target writes every such function from
its definition by its rules, and a vector checks it at a value that the kernel of Lean computes.
-/

public section

namespace Translator.Target

/-- Gives a refusal for every rule of a target that assumes a statement of its primitive where no
vector checks the primitive, for every rule whose template holds an expression that names a
variable it does not bind, and for every function that the binding exports where no vector checks
it, given the rule of the target, whether a primitive has a vector, the functions that the binding
exports, and whether a function has a vector. -/
def audit (rule : Core.Primitive → Rule) (verified : Core.Primitive → Bool)
    (functions : List Lean.Name) (vectored : Lean.Name → Bool) : List Refusal :=
  let unverified := unverifiedOf (fun primitive ↦
      match rule primitive with
      | .implemented _ trust => some trust
      | .unavailable _ => none)
    verified
  (unverified.map fun (primitive, statement) ↦ Refusal.unverifiedRule primitive.word statement) ++
    (Core.Primitive.all.flatMap fun primitive ↦
      match rule primitive with
      -- An expression of a template is closed within the depth of a small expression.
      | .implemented template _ => (template.closedOf.filter fun expression ↦
          !expression.isClosed [] 64).map fun _ ↦ Refusal.openTemplate primitive.word
      | .unavailable _ => []) ++
    (functions.filter (!vectored ·)).map Refusal.vectorlessFunction

end Translator.Target

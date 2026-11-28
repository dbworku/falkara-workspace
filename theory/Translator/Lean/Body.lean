/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Translator.Core.Declaration
public import Translator.Lean.Elaborate.Term

import Translator.Lean.Reify
import Translator.Lean.Reify.Term

/-!
# Body

The module defines the reading of the body of a function of the theory: the term of its definition,
as the kernel of Lean holds it, after its type parameters, read at the type of the function and
translated into a term of the core, with a parameter for every function that the definition opens
for a parameter of its signature.

## Implementation Notes

The body is the value of the definition as it stands, neither unfolded nor reduced, so the term of
the core keeps the form that the theory writes, and what the reading unfolds is the rules of the
translator alone.

The definition opens a function for every parameter of its signature, each binding a name, so a
definition that leaves a parameter to its body, as an eta-reduced definition does, or that takes a
parameter apart at once refuses, as the body would name no parameter.
-/

public section

namespace Translator.Lean

/-- Gives the parameters and the body of the term of a function that opens a function binding a
name for each of a number of parameters, or none where it opens fewer. -/
def parametersOfTerm : Nat → Core.Term → Option (List String × Core.Term)
  | 0, term => some ([], term)
  | count + 1, .lambda ⟨.name name, _⟩ body => do
    let (names, term) ← parametersOfTerm count body
    return (name :: names, term)
  | _ + 1, _ => none

/-- Gives the body of a function of the theory, the term of its definition by the names of the
parameters of its signature, or refuses with the reason where the definition has no value, opens
no function for every parameter of the signature, or has no term of the core. -/
def bodyOf (context : Elaborate.TermContext) (packageNamespace name : Lean.Name) :
    Lean.MetaM (Except Refusal Core.Body) := do
  parametersOf context.rules (← Lean.getConstInfo name) fun _ rest value? ↦ do
    let some value := value? | return .error (.noBody name)
    let tree ← reifyTerm context.rules packageNamespace (fuelOf value) (some rest) value
    return do
      let term ← tree.toTerm context (tree.source.approxDepth.toNat + unfoldingDepth)
      let some (parameters, term) := parametersOfTerm rest.getForallArity term
        | throw (.bodyParameters name)
      return { parameters, term }

end Translator.Lean

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Translator.Core.Declaration
public import Translator.Target.Effect.Term

import Translator.Target.Effect.Shape
import Translator.Target.TypeScript.Imports

/-!
# Body

The module defines the implementation that a function of the core with a body takes in Effect: a
constant of the type of its signature, an arrow function of its type parameters and of its
parameters, each with its type, that gives the body of the function, as the term of the body takes
it, at the type of the result of the function, and the arrow function as the implementation of
`Function.dual` of Effect where the function is an operation on a type, so that a pipe applies it
as well.

## Implementation Notes

The arrow function annotates every parameter and its result, as its signature gives them, so a
function inside the body, such as the structure of a coalgebra, takes the types of its parameters
from the result.

A bundled structure that the module declares is the object of its fields, as its constructor gives
that object, and every other structure and every function that the body names lies in a generated
module, so the body names no value of a module of the package. A body that would name one refuses,
as the generated module imports the module of the package as a type alone, and the module of the
package imports the generated module.

A function whose last parameter is a stream takes no body, as Effect writes such a function with
the channels of the stream, which the theory does not state.
-/

public section

namespace Translator.Effect

/-- Gives the implementation of a function of the core with a body, given the bundled structures of
its module and the functions that the generated modules implement, by their modules and their
names, or refuses where the body names fewer parameters than the signature, the last parameter is a
stream, the lowering of the body refuses, or the body names a value of a module of the package. -/
def implementationOf (context : Context) (bundles : List Core.Reference)
    (generated : List (Lean.Name × String)) (reference : Core.Reference)
    (documentation : Core.Documentation) (typeParameters : List String)
    (signature : Core.TypeTerm) (body : Core.Body) : Except Refusal TypeScript.Statement := do
  let (parameters, result) := match signature with
    | .function [] parameters result => (parameters, result)
    | signature => ([], signature)
  unless parameters.length == body.parameters.length do
    throw (.bodyParameters reference.declaration)
  let form := formOf parameters result
  if form == .pipeable then throw (.pipeableBody reference.declaration)
  let written := (body.parameters.zip parameters).map fun (name, parameter) ↦ match parameter with
    | .mk _ type => TypeScript.Parameter.mk (.identifier name) (some (lowerType context type))
  let termContext : TermContext :=
    { theory := context.theory, readers := [], module := some context.mainModule, bundles,
      generated }
  let lowered ← match ← lowerBody termContext body.term with
    | .expression (.object properties) => pure (.expression (.parenthesized (.object properties)))
    | lowered => pure lowered
  let arrow := TypeScript.Expression.arrow
    (typeParameters.map fun parameter ↦ .mk .inferred parameter none none) written .lines
    (some (lowerType context result)) lowered
  let value := if form == .dual then
      TypeScript.Expression.call (.symbol (.effect "Function" "dual"))
        [.literal (.number parameters.length), arrow]
    else arrow
  if (value.symbols.any fun | (.package .., _) | (.module _, _) => true | _ => false) then
    throw (.bodyReference reference.declaration)
  return .constant (some (documentationOf documentation)) true (valueNameOf reference)
    (some (.reference (.identifier (typeNameOf reference)) [])) value

end Translator.Effect

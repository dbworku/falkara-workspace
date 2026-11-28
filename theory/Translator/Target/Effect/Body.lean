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
as well. A function whose last parameter is a stream takes an overloaded declaration instead, the
two signatures of its interface and an implementation whose last parameter is optional, which gives
a function that waits for the stream where the stream is missing, so that a stream pipes into it.

## Implementation Notes

The arrow function annotates every parameter and its result, as its signature gives them, so a
function inside the body, such as the structure of a coalgebra, takes the types of its parameters
from the result.

A bundled structure that the module declares is the object of its fields, as its constructor gives
that object, and every other structure and every function that the body names lies in a generated
module, so the body names no value of a module of the package. A body that would name one refuses,
as the generated module imports the module of the package as a type alone, and the module of the
package imports the generated module.

A function whose last parameter is a stream takes the channels `E` and `R` of the stream, which
the theory does not state, and passes them on to the stream it gives, as its signature does. The
channels add no trust: TypeScript checks that the body gives the stream of the channels, as every
function of Effect that a rule names gives the channels of the stream it takes. `Function.dual`
cannot write the function, as it passes the value that a pipe applies it to first, while the
function takes the stream last.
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
  -- A stream carries the channels `E` and `R`, which every stream that the function gives takes
  -- from the streams that it takes.
  let streaming := parameters.any fun
    | .mk _ (.stream _) | .mk _ (.sequence _) => true
    | _ => false
  let lowering := { context with channels := streaming }
  let written := (body.parameters.zip parameters).map fun (name, parameter) ↦ match parameter with
    | .mk _ type => TypeScript.Parameter.mk (.identifier name) (some (lowerType lowering type))
  let termContext : TermContext :=
    { theory := context.theory, readers := [], module := some context.mainModule, bundles,
      generated }
  let lowered ← match ← lowerBody termContext body.term with
    | .expression (.object properties) => pure (.expression (.parenthesized (.object properties)))
    | lowered => pure lowered
  let generics := typeParameters.map fun parameter ↦ TypeScript.TypeParameter.mk .inferred
    parameter none none
  let resultType := lowerType lowering result
  let statement ← match form, body.parameters.getLast?, written.getLast? with
    | .pipeable, some last, some lastParameter => do
      -- The body that waits for the stream takes the names `E`, `R`, and `piped` for its own.
      for reserved in ["E", "R", "piped"] do
        if typeParameters.contains reserved || body.parameters.contains reserved then
          throw (.reservedName reference.declaration reserved)
      -- The overloads are the signatures of the interface of the function, the one with the
      -- stream and the one that waits for it.
      let overloads := match functionStatementOf context (documentationOf documentation)
          (typeNameOf reference) typeParameters signature with
        | .interface _ _ _ _ _ members => members
        | _ => []
      let name := valueNameOf reference
      pure (TypeScript.Statement.function (some (documentationOf documentation)) true name
        overloads (generics ++ [.mk .inferred "E" none none, .mk .inferred "R" none none])
        written true (.union [resultType, .function [] [lastParameter] resultType])
        (.returnWhen (.strictEquals (.identifier last) (.identifier "undefined"))
            (.arrow [] [.mk (.identifier "piped") none] .inline none
              (.expression (.call (.identifier name)
                ((body.parameters.dropLast.map .identifier) ++ [.identifier "piped"])))) ::
          statementsOf lowered))
    | _, _, _ =>
      let arrow := TypeScript.Expression.arrow generics written .lines (some resultType) lowered
      let value := if form == .dual then
          TypeScript.Expression.call (.symbol (.effect "Function" "dual"))
            [.literal (.number parameters.length), arrow]
        else arrow
      pure (.constant (some (documentationOf documentation)) true (valueNameOf reference)
        (some (.reference (.identifier (typeNameOf reference)) [])) value)
  if (statement.symbols.any fun | (.package .., _) | (.module _, _) => true | _ => false) then
    throw (.bodyReference reference.declaration)
  return statement

end Translator.Effect

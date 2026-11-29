/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Translator.Core.Declaration
public import Translator.Refusal
public import Translator.Target.Effect.Type

import Translator.Target.Effect.Shape
import Translator.Target.Effect.Term
import Translator.Target.TypeScript.Imports

/-!
# Body

The module defines the implementation that a function of the core with a body takes in Effect: a
constant of the type of its signature, or in a whole module of the type that its arrow function
gives, or of its two signatures where a pipe applies it, an arrow function of its type parameters
and of its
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
the theory does not state, and passes them on to the stream it gives, as its signature does. A
function at the monad of Effect takes the channels of every parameter that names the monad apart,
and its result their unions, as its signature does. The channels add no trust: TypeScript checks
that the body gives the stream or the effect of the channels, as every function of Effect that a
rule names gives the channels of what it takes. `Function.dual` cannot write a function whose last
parameter is a stream, as it passes the value that a pipe applies it to first, while the function
takes the stream last.
-/

public section

namespace Translator.Effect

/-- Gives the implementation of a function of the core with a body, given the bundled structures of
its module, the functions that the generated modules implement, by their modules and their names,
and whether the package keeps the module whole, where the implementation carries its signature
itself rather than naming the type of its signature, or refuses where the body names fewer
parameters than the signature, the last parameter is a stream, the lowering of the body refuses, or
the body names a value of a module of the package. -/
def implementationOf (context : Context) (bundles : List Core.Reference)
    (generated : List (Lean.Name × String)) (reference : Core.Reference)
    (documentation : Core.Documentation) (typeParameters : List String)
    (monad : Option Core.FunctionMonad) (signature : Core.TypeTerm) (body : Core.Body)
    (whole : Bool := false) : Except Refusal TypeScript.Statement := do
  let (parameters, result) := match signature with
    | .function [] parameters result => (parameters, result)
    | signature => ([], signature)
  unless parameters.length == body.parameters.length do
    throw (.bodyParameters reference.declaration)
  let form := formOf parameters result
  -- The parameters take the names of the body, and every type parameter and channel of the
  -- signature, without its default, as the overloads give the defaults.
  let lowered := signatureOf context typeParameters monad signature
  let written := (body.parameters.zip lowered.parameters).map fun (name, parameter) ↦
    match parameter with
    | .mk _ type => TypeScript.Parameter.mk (.identifier name) type
  let generics := lowered.typeParameters.map fun
    | .mk variance name constraint _ => TypeScript.TypeParameter.mk variance name constraint none
  -- The channels take the names `E`, `R`, `E2`, `R2`, and so on, and the body that waits for a
  -- stream the name `piped`, for their own.
  let ordinary := typeParameters.filter fun parameter ↦ !lowered.channels.flatten.contains parameter
  let reserved := lowered.channels.flatten ++
    (if form == .pipeable then ["E", "R", "piped"] else [])
  for name in reserved do
    if ordinary.contains name || body.parameters.contains name then
      throw (.reservedName reference.declaration name)
  let termContext : TermContext :=
    { theory := context.theory, readers := [], module := some context.mainModule, bundles,
      generated, monad }
  let loweredBody ← match ← lowerBody termContext body.term with
    | .expression (.object properties) => pure (.expression (.parenthesized (.object properties)))
    | loweredBody => pure loweredBody
  let resultType := lowered.result
  -- The signatures of the interface of the function, the one with the stream and the one that waits
  -- for it, or the one with the value and the one that a pipe applies.
  let members := match functionStatementOf context (documentationOf documentation)
      (typeNameOf reference) typeParameters monad signature with
    | .interface _ _ _ _ _ members => members
    | _ => []
  let statement ← match form, body.parameters.getLast?, written.getLast? with
    | .pipeable, some last, some lastParameter => do
      let name := valueNameOf reference
      pure (TypeScript.Statement.function (some (documentationOf documentation)) true name
        members generics written true
        (.union [resultType, .function [] [lastParameter] resultType])
        (.returnWhen (.strictEquals (.identifier last) (.identifier "undefined"))
            (.arrow [] [.mk (.identifier "piped") none] .inline none
              (.expression (.call (.identifier name)
                ((body.parameters.dropLast.map .identifier) ++ [.identifier "piped"])))) ::
          statementsOf loweredBody))
    | _, _, _ =>
      let arrow := TypeScript.Expression.arrow generics written .lines (some resultType)
        loweredBody
      let value := if form == .dual then
          TypeScript.Expression.call (.symbol (.effect "Function" "dual"))
            [.literal (.number parameters.length), arrow]
        else arrow
      -- A whole module declares no type of a signature, so a function that a pipe applies takes
      -- the type of its two signatures and every other function the type that its arrow gives.
      let annotation := if !whole then some (.reference (.identifier (typeNameOf reference)) [])
        else if form == .dual then some (.object members) else none
      pure (.constant (some (documentationOf documentation)) true (valueNameOf reference)
        annotation value)
  if (statement.symbols.any fun | (.package .., _) | (.module _, _) => true | _ => false) then
    throw (.bodyReference reference.declaration)
  return statement

end Translator.Effect

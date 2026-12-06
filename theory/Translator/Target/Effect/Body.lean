/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Core.Declaration
public import Translator.Refusal
public import Translator.Target.Effect.Type

import Translator.Target.Effect.Shape
import Translator.Target.Effect.Term

/-!
# Body

The module defines the implementation that a function of the core with a body takes in Effect: a
plain arrow function of its parameters, an overloaded dual function unpacking {lit}`...args` where
the function is an operation on a type, or an overloaded pipeable function whose last parameter is
an optional stream.

## Implementation Notes

The arrow function annotates every parameter and its result, as its signature gives them, so a
function inside the body, such as the structure of a coalgebra, takes the types of its parameters
from the result.

A bundled structure is the call of the primitive constructor of its module on the object of its
fields, which takes the types of the fields from the result, and every other structure and every
function that the body names lies in the module of its declaration.

A dual operation checks {lit}`args.length === n - 1` to return a data-last callback for piping, and
otherwise unpacks {lit}`args[0]`, ..., {lit}`args[n - 1]` into the lowered body with no runtime
wrapper or type assertion. A function whose last parameter is a stream takes the channels {lit}`E`
and {lit}`R` of the stream and passes them on, checking whether the stream is {lit}`undefined`.
-/

public section

namespace Translator.Effect

/-- Gives the implementation of a function of the core with a body, which carries its signature
itself, given the bundled structures of its module and the functions that the modules of the
package declare, by their modules and their names, or refuses where the body names fewer
parameters than the signature, a parameter takes the name {lit}`undefined` or a name that the
implementation takes for its own, or the lowering of the body refuses. -/
def implementationOf (context : Context) (bundles : List Core.Reference)
    (functions : List (Lean.Name × String)) (reference : Core.Reference)
    (documentation : Core.Documentation) (typeParameters : List String)
    (monad : Option Core.FunctionMonad) (signature : Core.TypeTerm) (body : Core.Body) :
    Except Refusal TypeScript.Statement := do
  let reference := functionReferenceOf monad reference
  let (parameters, result) := signature.parametersAndResult
  unless parameters.length == body.parameters.length do
    throw (.bodyParameters reference.declaration)
  -- Strict-mode JavaScript forbids reserved or duplicate parameter names.
  if body.parameters.any TypeScript.isForbiddenBinder ||
      body.parameters.eraseDups.length != body.parameters.length then throw .undefinedBinder
  let form := formOf parameters result
  -- The parameters take the names of the body, and every type parameter and channel of the
  -- signature, without its default where overloads give the defaults, and with it in a plain
  -- function, which has no overloads.
  let lowered := signatureOf context typeParameters monad signature
  let written := (body.parameters.zip lowered.parameters).map fun (name, .mk _ type) ↦
    TypeScript.Parameter.mk (.identifier name) type
  let generics := lowered.typeParameters.map fun
    | .mk variance name constraint default => TypeScript.TypeParameter.mk variance name constraint
      (if form == .plain then default else none)
  let name := valueNameOf reference
  -- The channels take the names `E`, `R`, `E2`, `R2`, and so on, and overloaded implementations
  -- take `piped`, `args`, and the function name for their own.
  let channels := lowered.channels.flatten
  let ordinary := typeParameters.filter (!channels.contains ·)
  let reserved := channels ++ match form with
    | .pipeable => ["E", "R", "piped", name]
    | .dual => ["args", "piped", name]
    | .plain => []
  if let some clash := reserved.find? fun r ↦ ordinary.contains r || body.parameters.contains r then
    throw (.reservedName reference.declaration clash)
  let termContext : TermContext :=
    { theory := context.theory, readers := [], module := some context.mainModule, bundles,
      functions, monad }
  let loweredBody := arrowBodyOf (← lowerBody termContext body.term)
  if shadows body.parameters (statementsOf loweredBody) then throw .undefinedBinder
  let resultType := lowered.result
  -- The signatures of the interface of the function, the one with the stream and the one that waits
  -- for it, or the one with the value and the one that a pipe applies.
  let members := match functionStatementOf context (documentationOf documentation)
      (typeNameOf reference) typeParameters monad signature with
    | .interface _ _ _ _ _ members => members
    | _ => []
  match form, body.parameters.getLast?, written.getLast? with
    | .pipeable, some last, some lastParameter => do
      pure (.function (some (documentationOf documentation)) true name members generics written true
        (.union [resultType, .function [] [lastParameter] resultType])
        (.returnWhen (.binary .strictEquals (.identifier last) (.identifier "undefined"))
            (.arrow [] [.mk (.identifier "piped") none] .inline none
              (.expression (.call (.identifier name)
                ((body.parameters.dropLast.map .identifier) ++ [.identifier "piped"])))) ::
          statementsOf loweredBody))
    | .dual, _, _ => do
      let paramTypes := written.map fun | .mk _ t => t.getD (.keyword .unknown)
      let restParam : TypeScript.Parameter :=
        .mk (.rest "args") (some (.union [.tuple paramTypes, .tuple paramTypes.tail]))
      let firstParam := written.headD (.mk (.identifier "piped") none)
      let argAt := fun i ↦ TypeScript.Expression.element (.identifier "args") (.literal (.number i))
      let check := TypeScript.Statement.returnWhen
        (.binary .strictEquals (.member (.identifier "args") "length")
          (.literal (.number (body.parameters.length - 1))))
        (.arrow [] [.mk (.identifier "piped") none] .inline none
          (.expression (.call (.identifier name)
            (.identifier "piped" :: (List.range (body.parameters.length - 1)).map argAt))))
      let unpack := body.parameters.zipIdx.map fun (param, i) ↦
        TypeScript.Statement.constant none false param none (argAt i)
      pure (.function (some (documentationOf documentation)) true name members generics [restParam]
        false (.union [resultType, .function [] [firstParam] resultType])
        (check :: unpack ++ statementsOf loweredBody))
    | _, _, _ =>
      pure (.constant (some (documentationOf documentation)) true name none
        (.arrow generics written .lines (some resultType) loweredBody))

end Translator.Effect

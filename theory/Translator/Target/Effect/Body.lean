/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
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

A dual operation checks {lit}`args.length === n - 1` to bind every parameter but the first to
{lit}`args[0]`, ..., {lit}`args[n - 2]` and return a data-last callback for piping that reads them,
and otherwise unpacks {lit}`args[0]`, ..., {lit}`args[n - 1]` into the lowered body with no runtime
wrapper or type assertion, each in a block of its own, where TypeScript narrows {lit}`args` by its
length. A function whose last parameter is a stream takes the channels {lit}`E`
and {lit}`R` of the stream and passes them on, checking whether the stream is {lit}`undefined`.
-/

public section

namespace Translator.Effect

/-- Gives the names of values that the implementation of a function of a form keeps for itself:
the parameter of the function that a pipe applies, the rest parameter of a dual function, and the
name of the function, which both call. -/
private def keptNamesOf (form : FunctionForm) (name : String) : List String :=
  match form with
  | .pipeable => ["piped", name]
  | .dual => ["args", "piped", name]
  | .plain => []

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
  -- Strict-mode JavaScript forbids reserved parameter and function names.
  let name := valueNameOf reference
  if TypeScript.isForbiddenBinder name || body.parameters.any TypeScript.isForbiddenBinder then
    throw .forbiddenBinder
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
  -- The channels take the names `E`, `R`, `E2`, `R2`, and so on, and overloaded implementations
  -- take `piped`, `args`, and the function name for their own.
  let channels := lowered.channels.flatten
  let ordinary := typeParameters.filter (!channels.contains ·)
  let kept := keptNamesOf form name
  let reserved := channels ++ (if form == .pipeable then ["E", "R"] else []) ++ kept
  if let some clash := reserved.find? fun r ↦ ordinary.contains r || body.parameters.contains r then
    throw (.reservedName reference.declaration clash)
  -- No two of the parameters and the names of the implementation share a name, and no binder of
  -- the body binds a parameter, a name of the implementation, or a name of a binder around it
  -- again.
  unless ownNames (kept ++ body.parameters) body.term && decide (kept ++ body.parameters).Nodup do
    throw .forbiddenBinder
  let loweredBody ← lowerBody (context.termContext bundles functions monad) body.term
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
        (.returnWhen (.binary .strictEquals (.identifier last) (.literal .undefined))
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
      -- A call that leaves out the first argument binds every other parameter to its argument in a
      -- block of its own, so the callback for piping reads constants rather than the array of the
      -- arguments, and a call with every argument binds every parameter in the other block.
      let piping := body.parameters.tail.zipIdx.map fun (param, i) ↦
        TypeScript.Statement.constant none false param none (argAt i)
      let unpack := body.parameters.zipIdx.map fun (param, i) ↦
        TypeScript.Statement.constant none false param none (argAt i)
      pure (.function (some (documentationOf documentation)) true name members generics [restParam]
        false (.union [resultType, .function [] [firstParam] resultType])
        [.ifElse
          (.binary .strictEquals (.member (.identifier "args") "length")
            (.literal (.number (body.parameters.length - 1))))
          (piping ++ [.return (.arrow [] [.mk (.identifier "piped") none] .inline none
            (.expression (.call (.identifier name)
              (.identifier "piped" :: body.parameters.tail.map .identifier))))])
          (unpack ++ statementsOf loweredBody)])
    | _, _, _ =>
      let finalBody :=
        if isUnitParameters parameters then
          match body.parameters with
          | [param] =>
            if body.term.mentions param then
              .block (.constant none false param none (.literal .undefined) ::
                statementsOf loweredBody)
            else loweredBody
          | _ => loweredBody
        else loweredBody
      pure (.constant (some (documentationOf documentation)) true name none
        (.arrow generics written .lines (some resultType) finalBody))

end Translator.Effect

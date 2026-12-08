/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Translator.Target.Effect.Term -- shake: keep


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
@[expose] def keptNamesOf (form : FunctionForm) (name : String) : List String :=
  match form with
  | .pipeable => ["piped", name]
  | .dual => ["args", "piped", name]
  | .plain => []

/-- Gives the body of a zero-parameter arrow function for a single unit parameter, binding the
parameter to {lit}`undefined` only where the body mentions it. -/
@[expose] def unitBodyOf (param : String) (mentions : Bool) (inner : TypeScript.Body) :
    TypeScript.Body :=
  if mentions then
    .block (.constant none false param none (.literal .undefined) :: statementsOf inner)
  else inner

/-- Gives the statements of a pipeable function: returning a curried callback when its last
parameter is {lit}`undefined`, and running the lowered body otherwise. -/
@[expose] def pipeableBodyOf (name : String) (parameters : List String) (last : String)
    (inner : TypeScript.Body) : List TypeScript.Statement :=
  .returnWhen (.binary .strictEquals (.identifier last) (.literal .undefined))
      (.arrow [] [.mk (.identifier "piped") none] .inline none
        (.expression (.call (.identifier name)
          ((parameters.dropLast.map .identifier) ++ [.identifier "piped"])))) ::
    statementsOf inner

/-- Gives the statements of a dual function: returning a data-last callback that reads the given
arguments from {lit}`...args` when one argument is omitted, and unpacking {lit}`...args` into all
parameters before the lowered body otherwise. -/
@[expose] def dualBodyOf (name : String) (parameters : List String) (inner : TypeScript.Body) :
    List TypeScript.Statement :=
  .returnWhen
      (.binary .strictEquals (.member (.identifier "args") "length")
        (.literal (.number (parameters.length - 1))))
      (.arrow [] [.mk (.identifier "piped") none] .inline none
        (.expression (.call (.identifier name)
          (.identifier "piped" :: (List.range (parameters.length - 1)).map fun i ↦
            .element (.identifier "args") (.literal (.number i)))))) ::
    (parameters.zipIdx.map fun (param, i) ↦ TypeScript.Statement.constant none false param none
      (.element (.identifier "args") (.literal (.number i)))) ++ statementsOf inner

/-- Gives the names that the implementation of a function reserves for its channels and its own
wrappers, from its form, its lowered name, and its channel parameters. -/
def reservedOf (form : FunctionForm) (name : String) (channels : List String) : List String :=
  channels ++ (if form == .pipeable then ["E", "R"] else []) ++ keptNamesOf form name

/-- Gives the names that the implementation of a function of a module reserves for its channels and
its own wrappers. -/
def reservedNamesOf (context : Context) (reference : Core.Reference)
    (typeParameters : List String) (monad : Option Core.FunctionMonad)
    (signature : Core.TypeTerm) : List String :=
  let reference := functionReferenceOf monad reference
  let (parameters, result) := signature.parametersAndResult
  let form := formOf parameters result
  let channels := (signatureOf context typeParameters monad signature).channels.flatten
  reservedOf form (valueNameOf reference) channels

/-- Place a tail loop following immutable initializers in a lexical block. Its bindings remain
local even when a preceding initializer reads the same name. -/
def tailStatements : List TypeScript.Statement → List TypeScript.Statement
  | [.return (.call (.parenthesized (.arrow [] [] .inline none (.block body))) [])] => [.scope body]
  | .constant d false name ty value :: rest =>
    .constant d false name ty value :: tailStatements rest
  | other => other

/-- Remove the zero-argument arrow surrounding a block in tail position. Its lexical declarations
may move into the exported function only when they do not redeclare a parameter. -/
def tailBody (parameters : List String) (body : TypeScript.Body) : TypeScript.Body :=
  match body with
  | .expression (.call (.parenthesized (.arrow [] [] .inline none (.block statements))) []) =>
    if statements.any (fun s ↦ s.declaredName?.any parameters.contains) then body
    else .block statements
  | .block statements => .block (tailStatements statements)
  | _ => body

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
  let reserved := reservedOf form name channels
  if let some clash := reserved.find? fun r ↦ ordinary.contains r || body.parameters.contains r then
    throw (.reservedName reference.declaration clash)
  -- No two of the parameters and the names of the implementation share a name, and no binder of
  -- the body binds a parameter, a name of the implementation, or a name of a binder around it
  -- again.
  unless ownNames (kept ++ body.parameters) body.term && decide (kept ++ body.parameters).Nodup do
    throw .forbiddenBinder
  let loweredBody ← lowerBody (context.termContext bundles functions monad) body.term
  let resultType := lowered.result
  let members := overloadsOf lowered form
  match form, body.parameters.getLast?, written.getLast? with
    | .pipeable, some last, some lastParameter => do
      pure (.function (some (documentationOf documentation)) true name members generics written true
        (.union [resultType, .function [] [lastParameter] resultType])
        (pipeableBodyOf name body.parameters last loweredBody))
    | .dual, _, _ => do
      let paramTypes := written.map fun | .mk _ t => t.getD (.keyword .unknown)
      let restParam : TypeScript.Parameter :=
        .mk (.rest "args") (some (.union [.tuple paramTypes, .tuple paramTypes.tail]))
      let firstParam := written.headD (.mk (.identifier "piped") none)
      pure (.function (some (documentationOf documentation)) true name members generics [restParam]
        false (.union [resultType, .function [] [firstParam] resultType])
        (dualBodyOf name body.parameters loweredBody))
    | _, _, _ =>
      let finalBody :=
        if isUnitParameters parameters then
          match body.parameters with
          | [param] => unitBodyOf param (body.term.mentions param) loweredBody
          | _ => loweredBody
        else tailBody body.parameters loweredBody
      pure (.constant (some (documentationOf documentation)) true name none
        (.arrow generics written .lines (some resultType) finalBody))

end Translator.Effect

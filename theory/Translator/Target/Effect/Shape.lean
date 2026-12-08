/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Translator.Target.Effect.Shape.Variance -- shake: keep

/-!
# Shape

The module defines the idioms of Effect that a declaration of the core takes beyond its types and
the variances of {module}`Translator.Target.Effect.Shape.Variance`: the signature of a function,
with the channels {lit}`E` and {lit}`R` of the streams it takes, which it passes on to the streams
it gives, as {lit}`Stream.map` of Effect does; the signature without its last parameter, which gives
a function of a stream, where its last parameter is a stream, so that a stream pipes into the
function; and the signature without its first parameter, as {lit}`Function.dual` of Effect gives it,
where the function is an operation on a type of the domain, a function of two or more parameters
whose first parameter has the type of its result or another type of the same declaration, and is no
boolean, natural number, string, character, or value of the type of one value, which a pipe of
Effect never carries as its subject.

## Implementation Notes

The signature without its first parameter takes the type parameters that the other parameters
name, and the function it gives takes the rest, which the first parameter alone names, as Effect
takes them, so that the type of a value that pipes into it gives them.
-/

public section

namespace Translator.Effect

/-- Tells whether two types of the core are headed by the same declaration or constant of Lean. -/
@[expose] def sameHead : Core.TypeTerm → Core.TypeTerm → Bool
  | .rational, .rational | .string, .string | .boolean, .boolean | .unit, .unit
  | .character, .character | .natural, .natural | .option _, .option _ | .array _, .array _
  | .stream _, .stream _ | .sequence _, .sequence _ | .product none _, .product none _
  | .sum .., .sum .. | .computation .., .computation ..
  | .computationStream .., .computationStream .. | .resumption .., .resumption ..
  | .computationResumption .., .computationResumption .. => true
  | .numeric a, .numeric b => a.ctorIdx == b.ctorIdx
  | .named a _ _, .named b _ _ => Core.nameEqual a.declaration b.declaration
  | _, _ => false

/-- The form that a function takes in TypeScript: one signature, a second signature without its
last parameter where its last parameter is a stream, or a second signature without its first
parameter where it is an operation on a type, as Effect writes a function that a pipe applies. -/
inductive FunctionForm where
  /-- One signature. -/
  | plain
  /-- A second signature without the last parameter, a stream. -/
  | pipeable
  /-- A second signature without the first parameter, the operand of an operation on a type. -/
  | dual
  deriving Repr, DecidableEq

/-- Gives the form that a function of its parameters and its result takes in TypeScript: a second
signature without its last parameter where the parameter is a stream, a second signature without its
first parameter where the function has more than one parameter and the first is of a type of the
domain, no boolean, number, string, character, or value of the type of one value, of the
type of the result or of the same declaration, and one signature otherwise. -/
@[expose] def formOf (parameters : List Core.NamedType) (result : Core.TypeTerm) : FunctionForm :=
  match parameters with
  | [] => .plain
  | first :: rest =>
    let firstType := match first with | .mk _ type => type
    let isStream := fun (type : Core.NamedType) ↦ match type with
      | .mk _ (.stream _) | .mk _ (.sequence _) => true
      | _ => false
    if parameters.getLast?.any isStream then .pipeable
    else if !rest.isEmpty &&
        !firstType matches .boolean | .natural | .numeric _ | .string | .character | .unit &&
        (firstType.equal result || sameHead firstType result)
    then .dual
    else .plain

/-- The signature of a function in TypeScript: its type parameters, each constrained where it is a
monad and with its default where it is a channel of a stream, its parameters, its result, and the
names of the type parameters that every parameter names, in the order of the parameters. -/
structure Signature where
  /-- The type parameters. -/
  typeParameters : List TypeScript.TypeParameter
  /-- The parameters. -/
  parameters : List TypeScript.Parameter
  /-- The result. -/
  result : TypeScript.TypeExpression
  /-- The names of the type parameters that every parameter names. -/
  named : List (List String)
  /-- The names of the channels that every parameter takes. -/
  channels : List (List String)

/-- Gives the names of the channels that a parameter of a function takes at its position among the
parameters that take channels: {lit}`E` and {lit}`R` for the first, {lit}`E2` and {lit}`R2` for the
second, and so on, as Effect names them. -/
def channelNamesOf (index : Nat) : String × String :=
  if index == 0 then ("E", "R") else (s!"E{index + 1}", s!"R{index + 1}")

/-- Gives the signature in TypeScript of a function of the core by its type parameters, the monad
that it is written at, and its signature. A stream carries the channels {lit}`E` and {lit}`R`, and
the monad of Effect its failures and its requirements, which every parameter that names them takes
apart, {lit}`E` and {lit}`R` for the first, {lit}`E2` and {lit}`R2` for the second, and so on, with
the default {lit}`never` for a stream, and which the result takes the unions of, as every function
of Effect passes the channels of what it takes on to what it gives, while a result whose channels
no parameter names takes them as type parameters of its own, {lit}`never` by default. A monad that
is a type parameter is a type lambda, after every other type parameter. -/
def signatureOf (context : Context) (typeParameters : List String)
    (monad : Option Core.FunctionMonad) (signature : Core.TypeTerm) : Signature :=
  let (parameters, result) := signature.parametersAndResult
  let isStream := fun (type : Core.TypeTerm) ↦ match type with
    | .stream _ | .sequence _ => true
    | _ => false
  let lowering := { context with channels := parameters.any fun | .mk _ type => isStream type }
  let hasChannels := lowering.channels || monad matches some (.computation ..)
  let (failure, requirements) := match monad with
    | some (.computation failure requirements) => (failure, requirements)
    | _ => ("E", "R")
  let fuel := 256
  let lowered := parameters.map fun | .mk name type => (name, type, lowerType lowering type)
  -- The indices of parameters that name a channel, each with its position among them.
  let channelled := if !hasChannels then [] else
    (lowered.zipIdx.filter fun ((_, _, written), _) ↦
      written.mentions failure fuel || written.mentions requirements fuel).map (·.2)
  let channelsOf := fun (index : Nat) ↦ (channelled.idxOf? index).map channelNamesOf
  let rename := fun (index : Nat) (type : TypeScript.TypeExpression) ↦
    match channelsOf index with
    | some (failureName, requirementsName) =>
      (type.substitute failure (.reference (.identifier failureName) []) fuel).substitute
        requirements (.reference (.identifier requirementsName) []) fuel
    | none => type
  let unionOf := fun (names : List String) ↦ match names with
    | [single] => TypeScript.TypeExpression.reference (.identifier single) []
    | names => .union (names.map fun name ↦ .reference (.identifier name) [])
  let pairs := (List.range channelled.length).map channelNamesOf
  let resultType := if pairs.isEmpty then lowerType lowering result else
    ((lowerType lowering result).substitute failure (unionOf (pairs.map (·.1))) fuel).substitute
      requirements (unionOf (pairs.map (·.2))) fuel
  let ordinary := typeParameters.filter fun name ↦
    !(monad matches some (.computation ..) && (name == failure || name == requirements)) &&
      !(monad == some (.parameter name))
  let monadParameters := match monad with
    | some (.parameter name) =>
      [TypeScript.TypeParameter.mk .inferred name
        (some (.reference (.symbol (.effect "HKT" "TypeLambda")) [])) none]
    | _ => []
  let channels := (lowered.zipIdx.filter fun (_, index) ↦ channelled.contains index).flatMap
    fun ((_, type, _), index) ↦
      let (failureName, requirementsName) := (channelsOf index).getD ("E", "R")
      let default := if isStream type then some (.keyword .never) else none
      [TypeScript.TypeParameter.mk .inferred failureName none default,
        .mk .inferred requirementsName none default]
  -- A result in the monad of Effect whose channels no parameter names, such as the machine of a
  -- function, takes them as type parameters of its own, `never` by default, as nothing that it
  -- takes may fail or need services.
  let unnamed := if monad matches some (.computation ..) && channelled.isEmpty &&
      (resultType.mentions failure fuel || resultType.mentions requirements fuel) then
      [TypeScript.TypeParameter.mk .inferred failure none (some (.keyword .never)),
        .mk .inferred requirements none (some (.keyword .never))]
    else []
  { typeParameters := ordinary.map (fun name ↦ .mk .inferred name none none) ++ monadParameters ++
      channels ++ unnamed
    parameters := if isUnitParameters parameters then [] else
      lowered.zipIdx.map fun ((name, _, written), index) ↦
        .mk (.identifier name) (some (rename index written))
    result := resultType
    named := lowered.zipIdx.map fun ((_, type, _), index) ↦
      (typeParameters.filter fun parameter ↦
        !(monad matches some (.computation ..) &&
          (parameter == failure || parameter == requirements)) &&
          TypeTerm.mentions parameter type) ++
        ((channelsOf index).map fun (failureName, requirementsName) ↦
          [failureName, requirementsName]).getD []
    channels := lowered.zipIdx.map fun (_, index) ↦
      ((channelsOf index).map fun (failureName, requirementsName) ↦
        [failureName, requirementsName]).getD [] }

/-- Gives the type parameters of a signature that some of its parameters name, in their order. -/
def namedBy (signature : Signature) (parameters : List (List String)) :
    List TypeScript.TypeParameter :=
  signature.typeParameters.filter fun | .mk _ name _ _ => parameters.any (·.contains name)

/-- Gives the overload call signatures of a function of a form from its lowered signature, empty for
a plain function. -/
def overloadsOf (written : Signature) (form : FunctionForm) : List TypeScript.Member :=
  match form with
  | .plain => []
  | .pipeable =>
    -- The function that waits for the stream takes the channels of the stream.
    let inner := namedBy written written.channels.getLast?.toList
    [.call written.typeParameters written.parameters written.result,
      .call (written.typeParameters.filter (!inner.contains ·)) written.parameters.dropLast
        (.function inner written.parameters.getLast?.toList written.result)]
  | .dual =>
    let outer := namedBy written written.named.tail
    [.call written.typeParameters written.parameters written.result,
      .call outer written.parameters.tail
        (.function (written.typeParameters.filter (!outer.contains ·))
          written.parameters.head?.toList written.result)]

/-- Gives the declaration of TypeScript of the signature of a function: a type alias of its function
type, or an interface with the signature and the signature without its last parameter where its
last parameter is a stream, or without its first parameter where it is an operation on a type, as
{name}`signatureOf` gives its parameters and its channels. -/
def functionStatementOf (context : Context) (documentation : TypeScript.Documentation)
    (name : String) (typeParameters : List String) (monad : Option Core.FunctionMonad)
    (signature : Core.TypeTerm) : TypeScript.Statement :=
  let (parameters, result) := signature.parametersAndResult
  let written := signatureOf context typeParameters monad signature
  match overloadsOf written (formOf parameters result) with
  | [] => .typeAlias (some documentation) true name []
      (.function written.typeParameters written.parameters written.result)
  | members => .interface (some documentation) true name [] none members

end Translator.Effect

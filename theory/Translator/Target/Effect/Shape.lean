/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Declaration
public import Translator.Target.Effect.Type

/-!
# Shape

The module defines the idioms of Effect that a declaration of the core takes beyond its types: the
variance that a type parameter declares, {lit}`in` where it occurs negatively in the types of its
declaration, {lit}`out` where it occurs positively, both where it occurs at both polarities, and
none where it does not occur; a type parameter constrained to a type lambda of Effect,
{lit}`HKT.TypeLambda`, where it is a functor or a type constructor, so that {lit}`HKT.Kind` applies
it, with its default value; and the signature of a function: the channels {lit}`E` and {lit}`R` of
the streams it takes, which it passes on to the streams it gives, as {lit}`Stream.map` of Effect
does; the signature without its last parameter, which gives a function of a stream, where its last
parameter is a stream, so that a stream pipes into the function; and the signature without its
first parameter, as {lit}`Function.dual` of Effect gives it, where the function is an operation on
a type of the domain, a function of two or more parameters whose first parameter has the type of its
result or another type of the same declaration, and is no boolean, natural number, string,
character, or value of the type of one value, which a pipe of Effect never carries as its subject.

## Implementation Notes

A type parameter occurs at a positive polarity in what a type gives and at a negative polarity in
what a function takes, and an occurrence in an argument of a declaration takes every polarity at
which the declaration takes the argument, reversed where the occurrence is negative.

An object of a type constructor that is a parameter varies with the type constructor in the
direction of a natural transformation, so the type constructor occurs at the polarity of the
object, while TypeScript sees no variance of a type lambda that is a parameter and refuses every
annotation but both, so every type parameter in the object occurs at both polarities.

A computation varies with its success, its failure, and its requirements alike, as Effect declares
{lit}`Effect.Effect`, whereas the requirements of the theory are read.

The signature without its first parameter takes the type parameters that the other parameters
name, and the function it gives takes the rest, which the first parameter alone names, as Effect
takes them, so that the type of a value that pipes into it gives them.
-/

public section

namespace Translator.Effect

mutual

/-- Gives the polarities at which a type parameter occurs in a type, {name}`true` for a positive
occurrence and {name}`false` for a negative one, given the polarity of the type. -/
def polaritiesOf (parameter : String) (positive : Bool) : Core.TypeTerm → List Bool
  | .rational | .string | .boolean | .unit | .character | .natural | .numeric _ | .target => []
  | .parameter name => if name == parameter then [positive] else []
  | .option element | .array element | .stream element | .sequence element =>
    polaritiesOf parameter positive element
  | .product _ fields => namedPolaritiesOf parameter positive fields
  | .sum left right => polaritiesOf parameter positive left ++ polaritiesOf parameter positive right
  | .computation success failure requirements
  | .computationStream success failure requirements =>
    polaritiesOf parameter positive success ++ polaritiesOf parameter positive failure ++
      polaritiesOf parameter positive requirements
  | .resumption element result =>
    polaritiesOf parameter positive element ++ polaritiesOf parameter positive result
  | .computationResumption element result failure requirements =>
    polaritiesOf parameter positive element ++ polaritiesOf parameter positive result ++
      polaritiesOf parameter positive failure ++ polaritiesOf parameter positive requirements
  | .apply constructor argument =>
    constructorPolaritiesOf parameter positive constructor ++
      polaritiesOf parameter positive argument ++ polaritiesOf parameter (!positive) argument
  | .named _ arguments variances => argumentPolaritiesOf parameter positive arguments variances
  | .function _ parameters result =>
    namedPolaritiesOf parameter (!positive) parameters ++ polaritiesOf parameter positive result
  | .morphism (.mk _ domain) codomain =>
    polaritiesOf parameter (!positive) domain ++ polaritiesOf parameter positive codomain

/-- Gives the polarities at which a type parameter occurs in a type constructor. -/
def constructorPolaritiesOf (parameter : String) (positive : Bool) :
    Core.Constructor → List Bool
  | .parameter name => if name == parameter then [positive] else []
  | .identity _ | .option => []
  | .named _ arguments variances => argumentPolaritiesOf parameter positive arguments variances

/-- Gives the polarities at which a type parameter occurs in the arguments of a declaration, every
argument at every polarity at which the declaration takes it, reversed where the polarity is
negative. -/
def argumentPolaritiesOf (parameter : String) (positive : Bool) :
    List Core.Argument → List (List Bool) → List Bool
  | [], _ => []
  | .type type :: rest, variances =>
    (variances.headD []).flatMap (fun polarity ↦
      polaritiesOf parameter (positive == polarity) type) ++
      argumentPolaritiesOf parameter positive rest variances.tail
  | .constructor constructor :: rest, variances =>
    (variances.headD []).flatMap (fun polarity ↦
      constructorPolaritiesOf parameter (positive == polarity) constructor) ++
      argumentPolaritiesOf parameter positive rest variances.tail

/-- Gives the polarities at which a type parameter occurs in fields or parameters. -/
def namedPolaritiesOf (parameter : String) (positive : Bool) : List Core.NamedType → List Bool
  | [] => []
  | .mk _ type :: rest =>
    polaritiesOf parameter positive type ++ namedPolaritiesOf parameter positive rest

end

/-- Gives the variance that a type parameter declares from the polarities at which it occurs in the
types of its declaration. -/
def varianceOf (parameter : String) (types : List Core.TypeTerm) : TypeScript.Variance :=
  let polarities := types.flatMap (polaritiesOf parameter true)
  match polarities.contains false, polarities.contains true with
  | true, true => .invariant
  | true, false => .contravariant
  | false, true => .covariant
  | false, false => .inferred

/-- Gives the type parameter of TypeScript that a type parameter of the core takes with a variance,
constrained to a type lambda of Effect where it is a functor or a type constructor, and with its
default value. -/
def typeParameterOf (context : Context) (variance : TypeScript.Variance)
    (parameter : Core.TypeParameter Core.Argument) : TypeScript.TypeParameter :=
  .mk variance parameter.name
    (if parameter.kind == .type then none
      else some (.reference (.symbol (.effect "HKT" "TypeLambda")) []))
    (parameter.default.map (lowerArgument context))

mutual

/-- Tells whether a type names a type parameter. -/
def TypeTerm.mentions (name : String) : Core.TypeTerm → Bool
  | .rational | .string | .boolean | .unit | .character | .natural | .numeric _ | .target =>
    false
  | .parameter parameter => parameter == name
  | .option element | .array element | .stream element | .sequence element =>
    TypeTerm.mentions name element
  | .product _ fields => fields.any (NamedType.mentions name)
  | .sum left right => TypeTerm.mentions name left || TypeTerm.mentions name right
  | .computation success failure requirements
  | .computationStream success failure requirements =>
    TypeTerm.mentions name success || TypeTerm.mentions name failure ||
      TypeTerm.mentions name requirements
  | .resumption element result => TypeTerm.mentions name element || TypeTerm.mentions name result
  | .computationResumption element result failure requirements =>
    TypeTerm.mentions name element || TypeTerm.mentions name result ||
      TypeTerm.mentions name failure || TypeTerm.mentions name requirements
  | .apply constructor argument =>
    Constructor.mentions name constructor || TypeTerm.mentions name argument
  | .named _ arguments _ => arguments.any (Argument.mentions name)
  | .function _ parameters result =>
    parameters.any (NamedType.mentions name) || TypeTerm.mentions name result
  | .morphism domain codomain => NamedType.mentions name domain || TypeTerm.mentions name codomain

/-- Tells whether a type constructor names a type parameter. -/
def Constructor.mentions (name : String) : Core.Constructor → Bool
  | .parameter parameter => parameter == name
  | .identity _ | .option => false
  | .named _ arguments _ => arguments.any (Argument.mentions name)

/-- Tells whether an argument names a type parameter. -/
def Argument.mentions (name : String) : Core.Argument → Bool
  | .type type => TypeTerm.mentions name type
  | .constructor constructor => Constructor.mentions name constructor

/-- Tells whether the type of a field or a parameter names a type parameter. -/
def NamedType.mentions (name : String) : Core.NamedType → Bool
  | .mk _ type => TypeTerm.mentions name type

end

/-- Gives the declaration or the constant of Lean that heads a type, where one heads it, so that
two types of the same declaration tell themselves apart from every other. -/
def headOf : Core.TypeTerm → Option String
  | .rational => some "Rat"
  | .string => some "String"
  | .boolean => some "Bool"
  | .unit => some "PUnit"
  | .character => some "Char"
  | .natural => some "Nat"
  | .numeric former => some former.word
  | .option _ => some "Option"
  | .array _ => some "Array"
  | .stream _ => some "Stream'"
  | .sequence _ => some "Stream'.Seq"
  | .product none _ => some "Prod"
  | .sum .. => some "Sum"
  | .computation .. => some "ReaderT"
  | .computationStream .. => some "MonadicStream"
  | .resumption .. => some "Resumption"
  | .computationResumption .. => some "MonadicResumption"
  | .named reference _ _ => some reference.declaration.toString
  | .parameter _ | .target | .product (some _) _ | .apply .. | .function .. | .morphism .. => none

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
def formOf (parameters : List Core.NamedType) (result : Core.TypeTerm) : FunctionForm :=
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
        (firstType == result || (headOf firstType).isSome && headOf firstType == headOf result)
    then .dual
    else .plain

/-- Gives a type of TypeScript with every reference to a type parameter of a name replaced, within
the depth that the fuel allows. -/
def substitute (name : String) (replacement : TypeScript.TypeExpression) :
    Nat → TypeScript.TypeExpression → TypeScript.TypeExpression
  | 0, type => type
  | fuel + 1, type =>
    let replace := substitute name replacement fuel
    match type with
    | .reference (.identifier identifier) [] => if identifier == name then replacement else type
    | .reference typeName arguments => .reference typeName (arguments.map replace)
    | .indexed object index => .indexed (replace object) (replace index)
    | .tuple elements => .tuple (elements.map replace)
    | .object members =>
      .object (members.map fun member ↦ match member with
        | .property documentation memberName memberType =>
          .property documentation memberName (replace memberType)
        | .computed key memberType => .computed key (replace memberType)
        | .call typeParameters parameters result =>
          .call typeParameters (parameters.map fun parameter ↦ match parameter with
            | .mk binding parameterType => .mk binding (parameterType.map replace))
            (replace result))
    | .function typeParameters parameters result =>
      .function typeParameters (parameters.map fun parameter ↦ match parameter with
        | .mk binding parameterType => .mk binding (parameterType.map replace)) (replace result)
    | .union members => .union (members.map replace)
    | .intersection members => .intersection (members.map replace)
    | .predicate parameter predicated => .predicate parameter (replace predicated)
    | .keyword _ | .literal _ | .this | .query _ => type

/-- Tells whether a type of TypeScript names a type parameter of a name, within the depth that the
fuel allows. -/
def namesParameter (name : String) (fuel : Nat) (type : TypeScript.TypeExpression) : Bool :=
  substitute name (.keyword .never) fuel type != type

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
  let (failure, requirements) := match monad with
    | some (.computation failure requirements) => (failure, requirements)
    | _ => ("E", "R")
  let fuel := 256
  let lowered := parameters.map fun | .mk name type => (name, type, lowerType lowering type)
  -- The parameters that name a channel, each with its position among them.
  let channelled := (lowered.filter fun (_, _, written) ↦
    namesParameter failure fuel written || namesParameter requirements fuel written).map (·.1)
  let channelsOf := fun (name : String) ↦ (channelled.idxOf? name).map channelNamesOf
  let rename := fun (name : String) (type : TypeScript.TypeExpression) ↦
    match channelsOf name with
    | some (failureName, requirementsName) =>
      substitute requirements (.reference (.identifier requirementsName) []) fuel
        (substitute failure (.reference (.identifier failureName) []) fuel type)
    | none => type
  let unionOf := fun (names : List String) ↦ match names with
    | [single] => TypeScript.TypeExpression.reference (.identifier single) []
    | names => .union (names.map fun name ↦ .reference (.identifier name) [])
  let pairs := (List.range channelled.length).map channelNamesOf
  let resultType := if pairs.isEmpty then lowerType lowering result else
    substitute requirements (unionOf (pairs.map (·.2))) fuel
      (substitute failure (unionOf (pairs.map (·.1))) fuel (lowerType lowering result))
  let ordinary := typeParameters.filter fun name ↦
    !(monad matches some (.computation ..) && (name == failure || name == requirements)) &&
      !(monad == some (.parameter name))
  let monadParameters := match monad with
    | some (.parameter name) =>
      [TypeScript.TypeParameter.mk .inferred name
        (some (.reference (.symbol (.effect "HKT" "TypeLambda")) [])) none]
    | _ => []
  let channels := (lowered.filter fun (name, _, _) ↦ channelled.contains name).flatMap
    fun (name, type, _) ↦
      let (failureName, requirementsName) := (channelsOf name).getD ("E", "R")
      let default := if isStream type then some (.keyword .never) else none
      [TypeScript.TypeParameter.mk .inferred failureName none default,
        .mk .inferred requirementsName none default]
  -- A result in the monad of Effect whose channels no parameter names, such as the machine of a
  -- function, takes them as type parameters of its own, `never` by default, as nothing that it
  -- takes may fail or need services.
  let unnamed := if monad matches some (.computation ..) && channelled.isEmpty &&
      (namesParameter failure fuel resultType || namesParameter requirements fuel resultType) then
      [TypeScript.TypeParameter.mk .inferred failure none (some (.keyword .never)),
        .mk .inferred requirements none (some (.keyword .never))]
    else []
  { typeParameters := ordinary.map (fun name ↦ .mk .inferred name none none) ++ monadParameters ++
      channels ++ unnamed
    parameters := if isUnitParameters parameters then [] else
      lowered.map fun (name, _, written) ↦ .mk (.identifier name) (some (rename name written))
    result := resultType
    named := lowered.map fun (name, type, _) ↦
      (typeParameters.filter fun parameter ↦
        !(monad matches some (.computation ..) &&
          (parameter == failure || parameter == requirements)) &&
          TypeTerm.mentions parameter type) ++
        ((channelsOf name).map fun (failureName, requirementsName) ↦
          [failureName, requirementsName]).getD []
    channels := lowered.map fun (name, _, _) ↦
      ((channelsOf name).map fun (failureName, requirementsName) ↦
        [failureName, requirementsName]).getD [] }

/-- Gives the type parameters of a signature that some of its parameters name, in their order. -/
def namedBy (signature : Signature) (parameters : List (List String)) :
    List TypeScript.TypeParameter :=
  signature.typeParameters.filter fun | .mk _ name _ _ => parameters.any (·.contains name)

/-- Gives the declaration of TypeScript of the signature of a function: a type alias of its function
type, or an interface with the signature and the signature without its last parameter where its
last parameter is a stream, or without its first parameter where it is an operation on a type, as
{name}`signatureOf` gives its parameters and its channels. -/
def functionStatementOf (context : Context) (documentation : TypeScript.Documentation)
    (name : String) (typeParameters : List String) (monad : Option Core.FunctionMonad)
    (signature : Core.TypeTerm) : TypeScript.Statement :=
  let (parameters, result) := signature.parametersAndResult
  let written := signatureOf context typeParameters monad signature
  let functionType := TypeScript.Statement.typeAlias (some documentation) true name []
    (.function written.typeParameters written.parameters written.result)
  match formOf parameters result with
  | .plain => functionType
  | .pipeable =>
    -- The function that waits for the stream takes the channels of the stream.
    let inner := namedBy written written.channels.getLast?.toList
    .interface (some documentation) true name [] none
      [.call written.typeParameters written.parameters written.result,
        .call (written.typeParameters.filter (!inner.contains ·)) written.parameters.dropLast
          (.function inner written.parameters.getLast?.toList written.result)]
  | .dual =>
    let outer := namedBy written written.named.tail
    .interface (some documentation) true name [] none
      [.call written.typeParameters written.parameters written.result,
        .call outer written.parameters.tail
          (.function (written.typeParameters.filter (!outer.contains ·))
            written.parameters.head?.toList written.result)]

end Translator.Effect

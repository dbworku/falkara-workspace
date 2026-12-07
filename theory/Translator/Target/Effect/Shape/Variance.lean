/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Declaration
public import Translator.Target.Effect.Type

/-!
# Variance

The module defines the variance that a type parameter of a declaration of the core declares in
Effect, {lit}`in` where it occurs negatively in the types of its declaration, {lit}`out` where it
occurs positively, both where it occurs at both polarities, and none where it does not occur, and
the type parameter constrained to a type lambda of Effect, {lit}`HKT.TypeLambda`, where it is a
functor or a type constructor, so that {lit}`HKT.Kind` applies it, with its default value.

## Implementation Notes

A type parameter occurs at a positive polarity in what a type gives and at a negative polarity in
what a function takes, and an occurrence in an argument of a declaration takes every polarity at
which the declaration takes the argument, reversed where the occurrence is negative.

An object of a type constructor that is a parameter varies with the type constructor in the
direction of a natural transformation, so the type constructor occurs at the polarity of the object,
while TypeScript sees no variance of a type lambda that is a parameter and refuses every annotation
but both, so every type parameter in the object occurs at both polarities.

A computation varies with its success, its failure, and its requirements alike, as Effect declares
{lit}`Effect.Effect`, whereas the requirements of the theory are read.
-/

@[expose] public section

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

end Translator.Effect

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Translator.Target.Effect.Declaration.Name
public import Translator.Target.Effect.Shape -- shake: keep

/-!
# Bundle

The module defines the parts of the declarations of TypeScript that a structure and a bundled
structure take in Effect: the members of its fields, its type parameters with their variances, the
arrow functions of its constructors, the object that its primitive constructor builds, the members
of its root, and the declaration of its primitive constructor.
-/

@[expose] public section

namespace Translator.Effect

/-- Gives type references to type parameters by their names. -/
def parameterRefs (parameters : List (Core.TypeParameter Core.Argument)) :
    List TypeScript.TypeExpression :=
  parameters.map fun parameter ↦ .reference (.identifier parameter.name) []

/-- Gives an inline arrow function taking {lit}`fields` and giving the value of an expression. -/
def fieldsArrow (generics : List TypeScript.TypeParameter)
    (fieldsType resultType : TypeScript.TypeExpression) (body : TypeScript.Expression) :
    TypeScript.Expression :=
  .arrow generics [.mk (.identifier "fields") (some fieldsType)] .inline (some resultType)
    (.expression body)

/-- Gives an inline arrow function taking {lit}`fields` and forwarding it to a constructor. -/
def fieldsWrapper (generics : List TypeScript.TypeParameter)
    (fieldsType resultType : TypeScript.TypeExpression) (callee : TypeScript.Expression) :
    TypeScript.Expression :=
  fieldsArrow generics fieldsType resultType (.call callee [.identifier "fields"])

/-- Gives the object that the primitive constructor of a bundled structure builds from the object
{lit}`fields`: a property for every field of a name, the value of the property of the name of
{lit}`fields`, then {lit}`pipe` and the brand, the values of the given expressions, so that every
value of the structure takes one shape. -/
def bundleObjectOf (names : List String) (pipe brand : TypeScript.Expression) :
    TypeScript.Expression :=
  .object (names.map (fun name ↦ .mk none name (.member (.identifier "fields") name)) ++
    [.mk none "pipe" pipe, .computed brand brand])

/-- Gives the members of TypeScript that the fields of a structure take, each a read-only property
with its documentation comment. -/
def membersOf (context : Context) (fields : List (Core.Field Core.TypeTerm)) :
    List TypeScript.Member :=
  fields.map fun field ↦
    .property (some (documentationOf field.documentation)) field.name (lowerType context field.type)

/-- Gives the type parameters of TypeScript of a declaration, each with the variance at which it
occurs in the given types of the declaration. -/
def typeParametersOf (context : Context) (types : List Core.TypeTerm)
    (typeParameters : List (Core.TypeParameter Core.Argument)) : List TypeScript.TypeParameter :=
  typeParameters.map fun parameter ↦
    typeParameterOf context (varianceOf parameter.name types) parameter

/-- Gives the expressions of {lit}`pipe` and of the brand of the root of a bundled structure, in a
module: the names of the module where the structure is its own root, and the members of the module
of the root otherwise. -/
def rootMembersOf (context : Context) (reference : Core.Reference) :
    Core.Root → TypeScript.Expression × TypeScript.Expression
  | .own .. =>
    (.identifier (pipeNameOf reference), .identifier (typeIdNameOf reference))
  | .label label _ =>
    (theoryMemberOf context.theory context.mainModule label (pipeNameOf label),
      theoryMemberOf context.theory context.mainModule label (typeIdNameOf label))

/-- Gives the declaration of the primitive constructor of a bundled structure, which gives the
object of every field of the structure, of {lit}`pipe`, and of the brand of its root, with the
documentation of its root. -/
def primitiveOf (context : Context) (reference : Core.Reference) (root : Core.Root)
    (typeParameters : List (Core.TypeParameter Core.Argument))
    (fields : List (Core.Field Core.TypeTerm)) : TypeScript.Statement :=
  let documentation := match root with
    | .own primitive _ | .label _ primitive => primitive
  let (pipe, brand) := rootMembersOf context reference root
  .constant (some (documentationOf documentation)) true (primitiveNameOf reference) none
    (fieldsArrow (typeParameters.map (typeParameterOf context .inferred))
      (.object (membersOf context fields))
      (.reference (.identifier (typeNameOf reference)) (parameterRefs typeParameters))
      (bundleObjectOf (fields.map (·.name)) pipe brand))

end Translator.Effect

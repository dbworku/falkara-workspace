/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Translator.Target.Effect.Declaration.Bundle -- shake: keep
public import Translator.Target.Effect.Declaration.Value -- shake: keep

import Translator.Target.Effect.Schema

/-!
# Declaration

The module defines the declarations of TypeScript that a declaration of the core takes in Effect. A
structure of data takes a schema of Effect branded by its name, with a field for every field of the
structure, as
{lit}`Schema.Struct({ X: Schema.Rational, … }).pipe(Schema.brand('Tristimulus'))`, a type of the
same name for what the schema decodes, and a constructor, which brands a value by
{lit}`Brand.nominal`. A refinement takes the schema of its type with a filter that calls its
condition, the function of the theory, and the brand of its name, and a type of the same name. A
structure with type parameters takes an interface with a field for every field and a constructor
that gives a value as a caller writes it. A bundled structure takes the same interface, extending
the label of its structure where it has one, and a constructor that takes an instance of the class
of functors for every functor among its type parameters before its fields, which it passes to its
primitive constructor, a constructor at every monad that passes them on to the same, and a
primitive constructor, which gives the object of every field, of {lit}`pipe`, and of the brand of
its root. A root takes as well a brand, a constant that names the root after the package, as
{lit}`'~@falkara/simulation/Coalgebra'`, and {lit}`pipe`, a function that every value shares as its
method, its interface extends {lit}`Pipeable` of Effect and holds the brand, and its guard tells a
value by the brand, as Effect writes a value that holds functions, such as a schedule. A functor
and a type constructor take an interface that extends the type lambda of Effect, with their object
at the object of the lambda as its type, and a curried functor the same with a type parameter for
the type it maps, after an interface of the structure that its object gives where its declaration
names the fields of the structure. A class of functors takes an interface that extends the type
class of Effect, a constructor, and the predicates of its axioms, a function of an instance and of
an equivalence of the values of the functor. A type alias takes a type alias, a function the
declaration of its signature, and a value a constant of its type. Every declaration and every field
takes its documentation comment.

## Implementation Notes

A structure takes a schema in place of a type alone, so a value from outside the package takes the
brand of the structure only by decoding, which checks every field, and a brand of Effect, as two
structures with the same fields, such as a color and a change of a color, stay apart in TypeScript
only by their brands. Its constructor brands a value by {lit}`Brand.nominal` of Effect, which
checks nothing, as the schemas hold no checks.

A refinement takes no constructor, as its value takes the brand only through the filter, which the
schema runs on decoding.

A bundled structure takes its brand and {lit}`pipe` from the module of its root, which its
primitive constructor reads, and every constructor and every function that builds one calls the
primitive constructor, at every monad, so a value that a caller writes as an object of its fields
alone is none in TypeScript. The primitive constructor names every field of its structure, the
fields of the structure that it applies included, before {lit}`pipe` and the brand, so every value
of a bundled structure takes one shape of object, which the engine of JavaScript reads as one hidden
class. The parameter of a constructor is the object of the fields that a caller writes, with every
parameter with a default value at its default, as the interface holds the brand and {lit}`pipe`
beside the fields.

Every bundled structure takes a primitive constructor of its own at every monad, which a function of
the theory calls, as TypeScript infers its type parameters from the type of the place of the call,
which types a function among the fields whose parameters the theory leaves unannotated.

The function {lit}`pipe` of a root declares {lit}`this` of the type {lit}`unknown` and gives
{lit}`unknown`, which TypeScript takes for every overload of {lit}`pipe` of {lit}`Pipeable`, and
applies {lit}`Pipeable.pipeArguments` of Effect to {lit}`this` and {lit}`arguments`, as
{lit}`Pipeable.Prototype` does. It is a function of the module rather than a method that a property
reads apart from its object, which Oxlint refuses as an unbound method.
-/

public section

namespace Translator.Effect

/-- Gives the parameters and the type of the instance of the class of functors that a functor
takes, given the class: an instance of every functor among the type parameters, named as the
functor in camel case, and the instance of the class at the functor. -/
def instanceSignatureOf (context : Context) (functorClass : Option Core.Reference)
    (reference : Core.Reference) (typeParameters : List (Core.TypeParameter Core.Argument)) :
    List TypeScript.Parameter × TypeScript.TypeExpression :=
  let className := (functorClass.map (nameOf context)).getD (.identifier "")
  (typeParameters.filterMap fun parameter ↦
      if parameter.kind == .functor then
        some (.mk (.identifier parameter.name.decapitalize)
          (some (.reference className [.reference (.identifier parameter.name) []])))
      else none,
    .reference className [.reference (.identifier (typeNameOf reference))
      (parameterRefs typeParameters)])

private def typeLambda : TypeScript.TypeExpression :=
  .reference (.symbol (.effect "HKT" "TypeLambda")) []

/-- Gives the declarations of TypeScript that a declaration of the core takes in a file of a
module of the theory, with the class of functors, where the theory gives one. -/
def lowerDeclaration (context : Context) (functorClass : Option Core.Reference) :
    Core.Declaration Core.TypeTerm Core.Argument Core.Schema → List TypeScript.Statement
  | .data reference documentation schema constructor fields =>
    let typeName := typeNameOf reference
    [.constant (some (documentationOf schema)) true typeName none
        (.call
          (.member
            (.call (.symbol (.effect "Schema" "Struct"))
              [.object (fields.map fun field ↦
                .mk (some (documentationOf field.documentation)) field.name
                  (lowerSchema context field.type))])
            "pipe")
          [.call (.symbol (.effect "Schema" "brand")) [.literal (.string typeName)]]),
      .typeAlias (some (documentationOf documentation)) true typeName []
        (.query (.qualified typeName "Type")),
      .constant (some (documentationOf constructor)) true (constructorNameOf reference) none
        (.call
          (.instantiation (.symbol (.effect "Brand" "nominal"))
            [.reference (.identifier typeName) []])
          [])]
  | .refinement reference documentation schema base condition =>
    let typeName := typeNameOf reference
    [.constant (some (documentationOf schema)) true typeName none
        (.call (.member (lowerSchema context base) "pipe")
          [.call (.symbol (.effect "Schema" "check"))
              [.call (.symbol (.effect "Schema" "makeFilter"))
                [theoryMemberOf context.theory context.mainModule condition
                  (valueNameOf condition)]],
            .call (.symbol (.effect "Schema" "brand")) [.literal (.string typeName)]]),
      .typeAlias (some (documentationOf documentation)) true typeName []
        (.query (.qualified typeName "Type"))]
  | .structure reference documentation constructor typeParameters fields =>
    let typeName := typeNameOf reference
    [.interface (some (documentationOf documentation)) true typeName
        (typeParametersOf context (fields.map (·.type)) typeParameters) none
        (membersOf context fields),
      .constant (some (documentationOf constructor)) true (constructorNameOf reference) none
        (.arrow (typeParameters.map fun parameter ↦ .mk .inferred parameter.name none none)
          [.mk (.identifier "fields")
            (some (.reference (.identifier typeName) (parameterRefs typeParameters)))] .inline
          none (.expression (.identifier "fields")))]
  | .bundle reference documentation constructor root typeParameters extended fields =>
    let typeName := typeNameOf reference
    -- The constructor leaves every parameter with a default value at its default, such as the
    -- identity monad of a kind of system, as TypeScript infers no type through a type lambda that
    -- a parameter applies.
    let constructed := typeParameters.filter (·.default.isNone)
    let (functors, others) := constructed.partition (·.kind == .functor)
    let generics := fun (all : List (Core.TypeParameter Core.Argument)) ↦
      all.map (typeParameterOf context .inferred)
    -- The constructor takes the fields that a caller writes, at the defaults, and gives the
    -- structure that the primitive constructor builds from them.
    let written := typeParameters.foldl (fun written parameter ↦ match parameter.default with
        | some default => written.substitute parameter.name (lowerArgument context default) 256
        | none => written)
      (TypeScript.TypeExpression.object (membersOf context fields))
    let fieldsFunction := fun (all : List (Core.TypeParameter Core.Argument)) ↦
      fieldsWrapper (generics all) written
        (.reference (.identifier typeName) (parameterRefs constructed))
        (.identifier (primitiveNameOf reference))
    -- A functor among the parameters takes an instance of the class of functors in a call of its
    -- own before the fields, so TypeScript infers the other parameters from the fields, and the
    -- constructor leaves every instance unused, named as its functor after an underscore.
    let constructorValue := if functors.isEmpty then fieldsFunction constructed
      else
        .arrow (generics functors)
          (functors.map fun parameter ↦ .mk (.identifier s!"_{parameter.name.decapitalize}")
            (some (.reference ((functorClass.map (nameOf context)).getD (.identifier ""))
              [.reference (.identifier parameter.name) []])))
          .inline none (.expression (fieldsFunction others))
    let interfaceOf := fun (extension : Option TypeScript.TypeExpression)
        (brand : List TypeScript.Member) ↦
      TypeScript.Statement.interface (some (documentationOf documentation)) true typeName
        (typeParametersOf context (fields.map (·.type)) typeParameters) extension
        (brand ++ membersOf context fields)
    let made := TypeScript.Statement.constant (some (documentationOf constructor)) true
      (constructorNameOf reference) none constructorValue
    match root with
    -- A bundled structure that applies the structure of a root takes a primitive constructor at
    -- every monad, which a function of the theory calls at the monad of its result, and which
    -- gives the object of the fields with the method `pipe` and the brand of the root.
    | .label .. =>
      [interfaceOf (extended.map (lowerType context)) [], made,
        primitiveOf context reference root typeParameters fields]
    | .own _ guard =>
      let typeId := typeIdNameOf reference
      let pipeName := pipeNameOf reference
      let brand := TypeScript.Member.computed typeId (.query (.identifier typeId))
      [.constant none true typeId none (.literal (.string
          s!"~@{context.theory.toString.toLower.replace "." "/"}/{typeName}")),
        -- The method `pipe` of every value of the root and of every bundled structure that applies
        -- it, one function that reads its object as `this` and the functions that it applies as
        -- its arguments, as `Pipeable.Prototype` of Effect does.
        .function none true pipeName [] []
          [.mk (.identifier "this") (some (.keyword .unknown))] false (.keyword .unknown)
          [.return (.call (.symbol (.effect "Pipeable" "pipeArguments"))
            [.identifier "this", .identifier "arguments"])],
        interfaceOf (some (.reference (.symbol (.effect "Pipeable" "Pipeable")) [])) [brand], made,
        primitiveOf context reference root typeParameters fields,
        .constant (some (documentationOf guard)) true s!"is{typeName}" none
          (.arrow [] [.mk (.identifier "u") (some (.keyword .unknown))] .inline
            (some (.predicate "u" (.reference (.identifier typeName)
              (typeParameters.map fun parameter ↦ if parameter.kind == .type then .keyword .unknown
                else typeLambda))))
            (.expression (.call (.symbol (.effect "Predicate" "hasProperty"))
              [.identifier "u", .identifier typeId])))]
  | .lambda reference documentation typeParameters object =>
    [.interface (some (documentationOf documentation)) true (typeNameOf reference)
      (typeParametersOf context [object] typeParameters) (some typeLambda)
      [.property none "type" (lowerType context object)]]
  | .curried reference documentation typeParameters parameter object record =>
    let lambda := fun (type : TypeScript.TypeExpression) ↦ TypeScript.Statement.interface
      (some (documentationOf documentation)) true (typeNameOf reference)
      (typeParametersOf context [object] typeParameters ++
        [.mk (varianceOf parameter [object]) parameter none none])
      (some typeLambda) [.property none "type" type]
    match record with
    | none => [lambda (lowerType context object)]
    -- An object that is a structure whose fields the theory names takes an interface of its own,
    -- named as the theory names the structure, with a type parameter for every field, as
    -- TypeScript refuses `this['Target']` within a type literal.
    | some record =>
      [.interface (some (documentationOf record.documentation)) true record.name
          (record.parameters.map fun name ↦ .mk .covariant name none none) none
          (record.fields.map fun (name, documentation, parameterName) ↦
            .property (some (documentationOf documentation)) name
              (.reference (.identifier parameterName) [])),
        lambda (.reference (.identifier record.name) (record.arguments.map (lowerType context)))]
  | .functorClass reference documentation constructor axioms functor fields laws =>
    let typeName := typeNameOf reference
    let generic : TypeScript.TypeParameter := .mk .inferred functor (some typeLambda) none
    let instanceType := TypeScript.TypeExpression.reference (.identifier typeName)
      [.reference (.identifier functor) []]
    [.interface (some (documentationOf documentation)) true typeName
        [.mk (varianceOf functor (fields.map (·.type))) functor (some typeLambda) none]
        (some (.reference (.symbol (.effect "HKT" "TypeClass"))
          [.reference (.identifier functor) []]))
        (membersOf context fields),
      .constant (some (documentationOf constructor)) true (constructorNameOf reference) none
        (.arrow [generic] [.mk (.identifier "fields") (some instanceType)] .inline none
          (.expression (.identifier "fields"))),
      .constant (some (documentationOf axioms)) true
        (if reference.takesModuleName then "axioms" else s!"{valueNameOf reference}Axioms") none
        (.arrow [generic]
          [.mk (.identifier "instance") (some instanceType),
            .mk (.identifier "equivalence")
              (some (.function [.mk .inferred "X" none none]
                [.mk (.identifier "self")
                    (some (kindOf functor (.reference (.identifier "X") []))),
                  .mk (.identifier "that")
                    (some (kindOf functor (.reference (.identifier "X") [])))]
                (.keyword .boolean)))]
          .lines none (.expression (.object (laws.map (lawOf context)))))]
  | .alias reference documentation typeParameters type =>
    [.typeAlias (some (documentationOf documentation)) true (typeNameOf reference)
      (typeParametersOf context [type] typeParameters) (lowerType context type)]
  | .function reference documentation typeParameters bundledParameters monad signature _ =>
    [functionStatementOf context (documentationOf documentation)
      (typeNameOf (functionReferenceOf monad reference)) (typeParameters ++ bundledParameters) monad
      signature]
  | .value reference documentation type value =>
    [.constant (some (documentationOf documentation)) true (valueNameOf reference)
      (some (lowerType context type)) (initializerOf value)]
  | .instance .. => []
  | .computationConstructor reference documentation typeParameters monad computation fields =>
    -- The constructor takes the failures and the requirements of Effect after the type parameters
    -- of the structure, and the structure takes the monad of Effect at them in place of its monad.
    let channels := ["E", "R"].map fun name ↦ TypeScript.TypeParameter.mk .inferred name none none
    let effect := TypeScript.TypeExpression.reference (nameOf context computation)
      [.reference (.identifier "E") [], .reference (.identifier "R") []]
    [.constant (some (documentationOf documentation)) true
      (s!"{constructorNameOf reference}Effect") none
      (fieldsWrapper ((typeParameters.map (typeParameterOf context .inferred)) ++ channels)
        ((TypeScript.TypeExpression.object (membersOf context fields)).substitute monad effect 256)
        (.reference (.identifier (typeNameOf reference)) (parameterRefs typeParameters ++ [effect]))
        (.identifier (primitiveNameOf reference)))]

end Translator.Effect

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Declaration
public import Translator.Target.Effect.Type
public import TypeScript.Name

import Translator.Path
import Translator.Target.Effect.Schema
import Translator.Target.Effect.Shape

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

A declaration takes its name in Pascal case, such as {lit}`Tristimulus`, and its value, its
constructor, and the predicates of its axioms in camel case, {lit}`make` and {lit}`axioms` where it
takes the name of its module, as Effect names a constructor, such as {lit}`Tristimulus.make`.

A function in a monad at the monad of the computations, which Effect writes as its effects, takes
the words of the function without a final {lit}`M`, which names a function in a monad in Lean, as
{lit}`behaviorM`, followed by {lit}`Effect`, as Effect names the functions of its effects,
{lit}`behaviorEffect`, while the core holds the words of the function at every monad, as every
target names a function at a monad by conventions of its own.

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

The brand, {lit}`pipe`, and the primitive constructor take names without the name of the structure
where the structure takes the name of its module, {lit}`TypeId`, {lit}`pipeMethod`, and {lit}`of`,
as Effect names the brand and the primitive constructor, and the guard is {lit}`is` followed by the
name of the root, as {lit}`isCoalgebra`. The guard reads no type
but the brand, so it names every type lambda among the type parameters of the root as a type lambda
and every other type as {lit}`unknown`.

A rational number takes {lit}`Rational.makeUnsafe` of Effect, which throws only on a denominator of
0, as a rational number of Lean has a positive denominator.
-/

public section

namespace Translator.Effect

/-- Gives the documentation comment of TypeScript that a documentation of the core takes. -/
def documentationOf (documentation : Core.Documentation) : TypeScript.Documentation :=
  { text := documentation.text, addresses := documentation.addresses }

/-- Gives the name that a declaration takes as a type, its words in Pascal case. -/
@[expose] def typeNameOf (reference : Core.Reference) : String :=
  TypeScript.pascalCaseOf reference.words

/-- Gives the name that a declaration takes as a value, its words in camel case. -/
@[expose] def valueNameOf (reference : Core.Reference) : String :=
  TypeScript.camelCaseOf reference.words

/-- Gives the reference that a function takes at the monad that it is written at: at the monad of
the computations, the words of the function without a final {lit}`M`, followed by {lit}`Effect`,
and the reference itself at every other monad. -/
@[expose] def functionReferenceOf (monad : Option Core.FunctionMonad) (reference : Core.Reference) :
    Core.Reference :=
  if monad matches some (.computation ..) then
    { reference with
      words := match reference.words.getLast? with
        | some last =>
          if last.toList.getLast? == some 'M' then
            reference.words.dropLast ++ [String.ofList last.toList.dropLast, "Effect"]
          else reference.words ++ ["Effect"]
        | none => ["Effect"] }
  else reference

/-- Gives the name that the instance of the class of functors that a functor takes takes, given the
class: the name of the class in camel case where the functor takes the name of its module, such as
{lit}`functor`, and the name of the functor otherwise. -/
def instanceNameOf (functorClass : Option Core.Reference) (reference : Core.Reference) : String :=
  if reference.takesModuleName then ((functorClass.map typeNameOf).getD "").decapitalize
  else valueNameOf reference

/-- Gives type references to type parameters by their names. -/
private def parameterRefs (parameters : List (Core.TypeParameter Core.Argument)) :
    List TypeScript.TypeExpression :=
  parameters.map fun parameter ↦ .reference (.identifier parameter.name) []

/-- Gives an inline arrow function taking {lit}`fields` and giving the value of an expression. -/
private def fieldsArrow (generics : List TypeScript.TypeParameter)
    (fieldsType resultType : TypeScript.TypeExpression) (body : TypeScript.Expression) :
    TypeScript.Expression :=
  .arrow generics [.mk (.identifier "fields") (some fieldsType)] .inline (some resultType)
    (.expression body)

/-- Gives an inline arrow function taking {lit}`fields` and forwarding it to a constructor. -/
private def fieldsWrapper (generics : List TypeScript.TypeParameter)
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

/-- Gives the name of the constructor of a structure: {lit}`make` where it takes the name of its
module, and its words in camel case otherwise. -/
@[expose] def constructorNameOf (reference : Core.Reference) : String :=
  if reference.takesModuleName then "make" else valueNameOf reference

/-- Gives the name of the primitive constructor of a bundled structure: {lit}`of` where it takes the
name of its module, and its words in camel case followed by {lit}`Of` otherwise. -/
@[expose] def primitiveNameOf (reference : Core.Reference) : String :=
  if reference.takesModuleName then "of" else valueNameOf reference ++ "Of"

/-- Gives the name of the brand of a root: {lit}`TypeId` where the root takes the name of its
module, and after the name of the root in camel case otherwise. -/
def typeIdNameOf (reference : Core.Reference) : String :=
  if reference.takesModuleName then "TypeId" else valueNameOf reference ++ "TypeId"

/-- Gives the name of {lit}`pipe` of a root: {lit}`pipeMethod` where the root takes the name of its
module, and after the name of the root in camel case otherwise. -/
def pipeNameOf (reference : Core.Reference) : String :=
  if reference.takesModuleName then "pipeMethod" else valueNameOf reference ++ "PipeMethod"

private def typeLambda : TypeScript.TypeExpression :=
  .reference (.symbol (.effect "HKT" "TypeLambda")) []

/-- Gives the expression of a member of the module that holds a declaration, in a module: the name
alone where the module is the same, and the symbol of the module of the declaration otherwise,
which the file imports as a namespace after the last word of the module of the theory. -/
def theoryMemberOf (theory module : Lean.Name) (reference : Core.Reference) (member : String) :
    TypeScript.Expression :=
  if reference.module == module then .identifier member
  else .symbol (.theory (match reference.module with
      | .str _ last => last
      | _ => "")
    (pathOf theory reference.module) member)

/-- Gives the type of TypeScript that the object of a type lambda that is a parameter takes at a
type, {lit}`HKT.Kind<F, never, never, never, X>`. -/
def kindOf (functor : String) (object : TypeScript.TypeExpression) : TypeScript.TypeExpression :=
  .reference (.symbol (.effect "HKT" "Kind"))
    [.reference (.identifier functor) [], .keyword .never, .keyword .never, .keyword .never, object]

/-- Gives the expression of TypeScript that writes a float exactly: the decimal digits of its
magnitude, which every binary fraction has, or the conversion of the big integer of its magnitude
by {lit}`Number` where the magnitude is an integer beyond $`2^{53}`, as Oxlint refuses a literal
whose digits the number loses, after {lit}`-` where its sign is set, and the property of
{lit}`Number` that holds an infinity or NaN. -/
def floatOf (value : Float) : TypeScript.Expression :=
  let bits := value.toBits.toNat
  let exponent := bits / 2 ^ 52 % 2 ^ 11
  let fraction := bits % 2 ^ 52
  let number := TypeScript.Expression.member (.symbol (.global "Number"))
  if exponent == 2047 && fraction != 0 then number "NaN" else
  let magnitude := if exponent == 2047 then number "POSITIVE_INFINITY" else
    let mantissa := if exponent == 0 then fraction else fraction + 2 ^ 52
    -- The magnitude is the mantissa, rid of its factors of 2, times the rest of a power of 2.
    let twos := ((List.range 53).find? fun twos ↦ mantissa % 2 ^ (twos + 1) != 0).getD 0
    let power := ((max exponent 1 : Nat) : Int) - 1075 + twos
    let odd := mantissa / 2 ^ twos
    if power < 0 then .numeral (odd * 5 ^ power.natAbs) power
    else if odd * 2 ^ power.toNat ≤ 2 ^ 53 then .numeral (odd * 2 ^ power.toNat) 0
    else .call (.symbol (.global "Number")) [.literal (.bigInt (odd * 2 ^ power.toNat))]
  if bits < 2 ^ 63 then magnitude else .unary .negate magnitude

/-- Gives the expression of TypeScript that writes a value of the core, a rational number by
{lit}`Rational.fromBigInt` or {lit}`Rational.makeUnsafe`, a structure by its constructor with a
value for every field, the constructor of the module being written unless a constructor is given,
as a test names it in the module of the package, a pair as a tuple, a list as an array, a boolean
and a natural number as their literals, an integer as its literal after {lit}`-` where it is
negative, a float by {name}`floatOf`, and a character and a string as a string. -/
def initializerOf (value : Core.Value)
    (constructorOf : Core.Reference → TypeScript.Expression :=
      fun declaration ↦ .identifier (constructorNameOf declaration)) :
    TypeScript.Expression :=
  match value with
  | .rational numerator 1 =>
    .call (.symbol (.effect "Rational" "fromBigInt")) [.literal (.bigInt numerator)]
  | .rational numerator denominator =>
    .call (.symbol (.effect "Rational" "makeUnsafe"))
      [.literal (.bigInt numerator), .literal (.bigInt denominator)]
  | .structure declaration fields =>
    .call (constructorOf declaration) [.object (initializersOf fields)]
  | .pair first second =>
    .array [initializerOf first constructorOf, initializerOf second constructorOf]
  | .array elements => .array (elementsOf elements)
  | .boolean value => .literal (.boolean value)
  | .natural value => .literal (.number value)
  | .integer _ value =>
    if value < 0 then .unary .negate (.literal (.number value.natAbs))
    else .literal (.number value.toNat)
  | .float value => floatOf value
  | .character value => .literal (.string (String.singleton value))
  | .string value => .literal (.string value)
where
  /-- Gives a property of the object of a structure for every field. -/
  initializersOf : List (String × Core.Value) → List TypeScript.Property
    | [] => []
    | (name, value) :: rest =>
      .mk none name (initializerOf value constructorOf) :: initializersOf rest
  /-- Gives the expression of every element of a list, in order. -/
  elementsOf : List Core.Value → List TypeScript.Expression
    | [] => []
    | value :: rest => initializerOf value constructorOf :: elementsOf rest

/-- Gives the expression of TypeScript that a morphism of a law takes: a variable by its name, an
identity as {lit}`Function.identity`, a composite as {lit}`Function.flow`, and the action of the
functor on a morphism as {lit}`instance.map`, each with its types. -/
def morphismOf (context : Context) : Core.Morphism Core.TypeTerm → TypeScript.Expression
  | .parameter name => .identifier name
  | .identity type =>
    .instantiation (.symbol (.effect "Function" "identity")) [lowerType context type]
  | .compose first second =>
    .call (.symbol (.effect "Function" "flow"))
      [morphismOf context first, morphismOf context second]
  | .map domain codomain morphism =>
    .call (.instantiation (.member (.identifier "instance") "map")
        [lowerType context domain, lowerType context codomain])
      [morphismOf context morphism]

/-- Gives the predicate of TypeScript that a law takes, a function of the variables of the law and
of a value of the domain of its morphisms that tells by {lit}`equivalence` whether the two morphisms
give one value. -/
def lawOf (context : Context) (law : Core.Law Core.TypeTerm) : TypeScript.Property :=
  let equivalence : TypeScript.Expression := match law.equivalence with
    | some object => .instantiation (.identifier "equivalence") [lowerType context object]
    | none => .identifier "equivalence"
  .mk (some (documentationOf law.documentation)) law.name
    (.arrow (law.typeParameters.map fun parameter ↦ .mk .inferred parameter none none)
      ((law.parameters.map fun (name, type) ↦
          .mk (.identifier name) (some (lowerType context type))) ++
        [.mk (.identifier "value") (some (lowerType context law.domain))])
      .inline (some (.keyword .boolean))
      (.expression (.call equivalence
        [.call (morphismOf context law.left) [.identifier "value"],
          .call (morphismOf context law.right) [.identifier "value"]])))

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

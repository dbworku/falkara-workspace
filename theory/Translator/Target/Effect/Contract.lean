/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Translator.Core.Declaration
public import Translator.Refusal
public import Translator.Target.Effect.Type

import Translator.Target.Effect.Body
import Translator.Target.Effect.Shape
import Translator.Target.Effect.Term
import Translator.Target.TypeScript.Name

/-!
# Contract

The module defines the contract of a module of the core, an interface that names every function
without a body as the module of the package beside the file exports it, such as `behavior`, and the
instance of the class of functors that every functor takes, such as `functor`, and a type that
fails to compile where that module leaves a function out or gives it another type, as a signature
of a module in ML requires of the module, and the declarations of TypeScript of a whole module,
every function with a body with its implementation after its signature.

## Implementation Notes

The contract and its check stay unexported, as they concern the module of the package alone, and
the check takes a name that opens with `_`, as Oxlint takes such a name for a declaration that is
meant to stay unused.

A function with a body leaves the contract, as the file implements it and the module of the package
re-exports it, so the module and the file never both implement a function.

An instance takes the type parameters of its functor and an instance of every functor among them,
such as the functors of a composite, whose action on morphisms it applies, named as the functor in
camel case, as TypeScript names a value. An instance with the action of its functor at a value
leaves the contract as a function with a body does, and the file implements it by the constructor
of the class of functors, which takes the type of the instance explicitly, as TypeScript infers no
type lambda from the action.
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
    .reference className
      [.reference (.identifier (typeNameOf reference))
        (typeParameters.map fun parameter ↦ .reference (.identifier parameter.name) [])])

/-- Gives the member of the contract that a declaration of the core takes: the type of a function
under its name, and the type of the instance of the class of functors that a functor takes under
the name of the class in camel case where the functor takes the name of its module and under its
own name otherwise, where the declaration is one. -/
def memberOf (context : Context) (functorClass : Option Core.Reference) :
    Core.Declaration Core.TypeTerm Core.Argument Core.Schema → Option TypeScript.Member
  | .function reference documentation .. =>
    some (.property (some (documentationOf documentation)) (valueNameOf reference)
      (.reference (.identifier (typeNameOf reference)) []))
  | .instance reference documentation typeParameters _ =>
    let (parameters, instanceType) := instanceSignatureOf context functorClass reference
      typeParameters
    some (.property (some (documentationOf documentation)) (instanceNameOf functorClass reference)
      (.function (typeParameters.map (typeParameterOf context .inferred)) parameters
        instanceType))
  | _ => none

/-- Gives the implementation of the instance of the class of functors that a functor takes, from the
action of the functor on a morphism at a value: a function of the instances of the functors among
the type parameters that gives the instance that the constructor of the class makes from the
action, a function of the morphism that gives a function of the value, under the name of the
instance, with `_` after it and exported under the name itself where JavaScript reserves the name,
or refuses where the lowering of the action refuses. -/
def instanceImplementationOf (context : Context) (functorClass : Option Core.Reference)
    (reference : Core.Reference) (documentation : Core.Documentation)
    (typeParameters : List (Core.TypeParameter Core.Argument)) (body : Core.Body) :
    Except Refusal (List TypeScript.Statement) := do
  let (parameters, instanceType) := instanceSignatureOf context functorClass reference
    typeParameters
  let [morphism, value] := body.parameters | throw (.bodyParameters reference.declaration)
  -- An action that gives an object takes it between parentheses, which TypeScript would read as a
  -- block otherwise.
  let action ← match ← lowerBody
      { theory := context.theory, readers := [], module := some context.mainModule } body.term with
    | .expression (.object properties) => pure (.expression (.parenthesized (.object properties)))
    | action => pure action
  let make := match functorClass with
    | some functorClass =>
      theoryMemberOf context.theory context.mainModule functorClass (constructorNameOf functorClass)
    | none => .identifier "make"
  let instanceArgument := match instanceType with
    | .reference _ [argument] => [argument]
    | _ => []
  let value := TypeScript.Expression.arrow (typeParameters.map (typeParameterOf context .inferred))
    parameters .inline (some instanceType)
    (.expression (.call (.instantiation make instanceArgument)
      [.object [.mk none "map" (.arrow [] [.mk (.identifier morphism) none] .inline none
        (.expression (.arrow [] [.mk (.identifier value) none] .inline none action)))]]))
  let name := instanceNameOf functorClass reference
  let reserved := TypeScript.reservedWords.contains name
  let binding := if reserved then s!"{name}_" else name
  return [.constant (some (documentationOf documentation)) (!reserved) binding none value] ++
    if reserved then [.exportAs binding name] else []

/-- Gives the contract of a module of the core and its check, where the module takes a function or
an instance, given the path of the module, whose module of the package the check names. -/
def contractOf (context : Context) (path : String)
    (module : Core.Module Core.TypeTerm Core.Argument Core.Schema) :
    List TypeScript.Statement :=
  -- The functions come first and the instances after them, each in the order of the module, and a
  -- function with a body is implemented by the file itself.
  let functions := module.declarations.filter fun
    | .function _ _ _ _ _ _ none => true
    | _ => false
  let instances := module.declarations.filter fun
    | .instance _ _ _ none => true
    | _ => false
  let members := (functions ++ instances).filterMap (memberOf context module.functorClass)
  if members.isEmpty then [] else
    [.interface
        (some { text := s!"A contract of the functions of the theory that the module `{path}` of \
          the package implements.", addresses := [] })
        false "Contract" [] none members,
      .typeAlias
        (some { text := s!"A check of the module `{path}` of the package, which fails to compile \
          where the module leaves a function of the contract out or gives the function another \
          type.", addresses := [] })
        false "_Implemented"
        [.mk .inferred "Implementation" (some (.reference (.identifier "Contract") []))
          (some (.query (.symbol (.module path))))]
        (.reference (.identifier "Implementation") [])]

/-- Gives the declarations of TypeScript of a module of the core, every declaration in the order of
the module, a function with a body with its implementation after its signature, and the contract of
the module after them, given the functions that the generated modules of the package implement, by
their modules and their names, and the bundled structures of the other modules of the theory, or
refuses with the reason of the first body without an implementation. -/
def lowerModule (context : Context) (path : String)
    (module : Core.Module Core.TypeTerm Core.Argument Core.Schema)
    (generated : List (Lean.Name × String) := []) (bundles : List Core.Reference := []) :
    Except Refusal (List TypeScript.Statement) := do
  let bundles := bundles ++ module.declarations.filterMap fun
    | .bundle reference .. => some reference
    | _ => none
  let declarations ← module.declarations.flatMapM fun declaration ↦ do
    let statements := lowerDeclaration context module.functorClass declaration
    match declaration with
    | .function reference documentation typeParameters bundledParameters monad signature
        (some body) =>
      return statements ++ [← implementationOf context bundles generated reference documentation
        (typeParameters ++ bundledParameters) monad signature body]
    | .instance reference documentation typeParameters (some body) =>
      return statements ++ (← instanceImplementationOf context module.functorClass reference
        documentation typeParameters body)
    | _ => return statements
  return declarations ++ contractOf context path module

end Translator.Effect

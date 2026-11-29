/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Translator.Core.Declaration
public import Translator.Refusal
public import Translator.Target.Effect.Type

import Translator.Target
import Translator.Target.Effect.Body
import Translator.Target.Effect.Contract
import Translator.Target.Effect.Shape
import Translator.Target.Effect.Term
import Translator.Target.TypeScript.Name

/-!
# Module

The module defines the declarations of TypeScript of a module of the core: every declaration in the
order of the module, every function with a body with its implementation, and every instance with
the action of its functor with its implementation. A module that the package keeps whole, the module
of the package itself, gives every function its implementation alone, which carries its
documentation and its type, while a module beside a module of the package by hand gives every
function the declaration of its signature, its implementation after it where it has a body, and the
contract of the module after the declarations.

## Implementation Notes

An instance takes the type parameters of its functor and an instance of every functor among them,
such as the functors of a composite, whose action on morphisms it applies, named as the functor in
camel case, as TypeScript names a value. The file implements an instance by the constructor of the
class of functors, which takes the type of the instance explicitly, as TypeScript infers no type
lambda from the action.
-/

public section

namespace Translator.Effect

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
  -- A morphism that the action never applies takes its name after `_`, as Oxlint takes such a name
  -- for a parameter that is meant to stay unused.
  let instances := parameters.filterMap fun
    | .mk (.identifier name) _ => some name
    | _ => none
  let unused := match action with
    | .expression expression => Target.isClosed (value :: instances) 64 expression
    | .block _ => false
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
      [.object [.mk none "map" (.arrow []
        [.mk (.identifier (if unused then s!"_{morphism}" else morphism)) none] .inline none
        (.expression (.arrow [] [.mk (.identifier value) none] .inline none action)))]]))
  let name := instanceNameOf functorClass reference
  let reserved := TypeScript.reservedWords.contains name
  let binding := if reserved then s!"{name}_" else name
  return [.constant (some (documentationOf documentation)) (!reserved) binding none value] ++
    if reserved then [.exportAs binding name] else []

/-- Gives the declarations of TypeScript of a module of the core, every declaration in the order of
the module, given whether the package keeps the module whole, the functions that the generated
modules of the package implement, by their modules and their names, and the bundled structures of
the other modules of the theory: a function with a body with its implementation alone in a whole
module, and with its implementation after its signature and the contract of the module after the
declarations otherwise, or refuses with the reason of the first body without an implementation. -/
def lowerModule (context : Context) (path : String)
    (module : Core.Module Core.TypeTerm Core.Argument Core.Schema) (whole : Bool)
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
      return (if whole then [] else statements) ++ [← implementationOf context bundles generated
        reference documentation (typeParameters ++ bundledParameters) monad signature body whole]
    | .instance reference documentation typeParameters (some body) =>
      return statements ++ (← instanceImplementationOf context module.functorClass reference
        documentation typeParameters body)
    | _ => return statements
  return declarations ++ if whole then [] else contractOf context path module

end Translator.Effect

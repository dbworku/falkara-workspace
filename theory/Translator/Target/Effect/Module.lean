/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Declaration
public import Translator.Refusal -- shake: keep
public import Translator.Target.Effect.Type

import Core.Term.Simplification
import Translator.Fresh
import Translator.Target.Effect.Body

/-!
# Module

The module defines the declarations of TypeScript of a module of the core, the module of the
package itself: every declaration in the order of the module, every function with its
implementation alone, which carries its documentation and its type, of its body as the
simplification of the core gives it, and every instance with the action of its functor with its
implementation.

## Implementation Notes

The simplification of the body of a function inlines the functions of its own module alone, whose
terms the module holds, and none where the function is written at the monad of the computations, as
an inlined term would call a function in a monad at the monad of the caller. The round trip of the
translator reads the body before the simplification, and the certificate of the declaration takes
the simplified body, so each checks the body that its target takes.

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
instance, with {lit}`_` after it and exported under the name itself where JavaScript reserves the
name, or refuses where the lowering of the action refuses. -/
def instanceImplementationOf (context : Context) (functorClass : Option Core.Reference)
    (reference : Core.Reference) (documentation : Core.Documentation)
    (typeParameters : List (Core.TypeParameter Core.Argument)) (body : Core.Body) :
    Except Refusal (List TypeScript.Statement) := do
  let (parameters, instanceType) := instanceSignatureOf context functorClass reference
    typeParameters
  let [morphism, value] := body.parameters | throw (.bodyParameters reference.declaration)
  -- No binder of the action binds a parameter or a name of another binder again.
  unless morphism != value && ownNames [morphism, value] body.term do throw .forbiddenBinder
  let action ← lowerBody context.termContext body.term
  -- A morphism that the action never applies takes its name after `_`, as Oxlint takes such a name
  -- for a parameter that is meant to stay unused.
  let instances := parameters.filterMap fun
    | .mk (.identifier name) _ => some name
    | _ => none
  let unused := action.isClosed (value :: instances) 64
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
  let reserved := TypeScript.isForbiddenBinder name
  let binding := if reserved then s!"{name}_" else name
  return [.constant (some (documentationOf documentation)) (!reserved) binding none value] ++
    if reserved then [.exportAs binding name] else []

/-- Gives the body of a function of a module of the core as the module writes it: its term
simplified, with the functions of the module that no monad writes to inline outside the monad of
the computations, and with a name of its own for every binder again. -/
def simplifiedOf (context : Context) (module : Core.Module Core.TypeTerm Core.Argument Core.Schema)
    (reference : Core.Reference) (typeParameters : List String) (monad : Option Core.FunctionMonad)
    (signature : Core.TypeTerm) (body : Core.Body) : Core.Body :=
  let records := module.declarations.filterMap fun
    | .structure ref .. => some ref
    | _ => none
  let functions := fun called ↦ if monad matches some (.computation ..) then none else
    module.declarations.findSome? fun
      | .function found _ _ _ none _ (some callee) =>
        if found = called then some (callee.parameters, callee.term) else none
      | _ => none
  Core.Body.freshen (reservedNamesOf context reference typeParameters monad signature)
    { body with term := (body.term.scalarizeRecords records).simplified functions 8 }

/-- Gives a module of the core with every function body simplified within its module and freshened
against the names that its Effect implementation reserves, ready for lowering and certification
alike. -/
def preparedModuleOf (context : Context)
    (module : Core.Module Core.TypeTerm Core.Argument Core.Schema) :
    Core.Module Core.TypeTerm Core.Argument Core.Schema :=
  { module with
    declarations := module.declarations.map fun
      | .function reference documentation typeParameters bundledParameters monad signature
          (some body) =>
        let allParameters := typeParameters ++ bundledParameters
        .function reference documentation typeParameters bundledParameters monad signature
          (some (simplifiedOf context module reference allParameters monad signature body))
      | declaration => declaration }

/-- Gives the declarations of TypeScript of a module of the core, every declaration in the order of
the module, given the functions that the modules of the package declare, by their modules and their
names, and the bundled structures of the other modules of the theory: a function with the
implementation alone of its simplified body, which carries its documentation and its type, and an
instance with its implementation, or refuses with the reason of the first body without an
implementation. -/
def lowerModule (context : Context) (module : Core.Module Core.TypeTerm Core.Argument Core.Schema)
    (functions : List (Lean.Name × String) := []) (bundles : List Core.Reference := []) :
    Except Refusal (List TypeScript.Statement) := do
  let prepared := preparedModuleOf context module
  let bundles := bundles ++ prepared.declarations.filterMap fun
    | .bundle reference .. => some reference
    | _ => none
  prepared.declarations.flatMapM fun declaration ↦ do
    match declaration with
    | .function reference documentation typeParameters bundledParameters monad signature
        (some body) =>
      return [← implementationOf context bundles functions reference documentation
        (typeParameters ++ bundledParameters) monad signature body]
    -- A function without a body is no declaration of a module, as a function of the theory takes
    -- its body from the theory or a refusal.
    | .function .. => return []
    | .instance reference documentation typeParameters (some body) =>
      return lowerDeclaration context prepared.functorClass declaration ++
        (← instanceImplementationOf context prepared.functorClass reference documentation
          typeParameters body)
    | _ => return lowerDeclaration context prepared.functorClass declaration

end Translator.Effect

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module


public import Core.Specification
public import Translator.Lean.Elaborate.Type
public import Translator.Lean.Reify.Declaration

import Binding.Effect.Rules
import Core.Term.Simplification
import Translator.Lean.Body
import Translator.Lean.Elaborate.Declaration
import Translator.Lean.Reify.Vector
import Translator.Target.Effect.Declaration
import Translator.Target.Effect.Schema
import TypeScript.Print

/-!
# Declaration

The module defines the translation of a declaration and of a module of the theory of a package into
the core and into TypeScript: the context of the translation, the declarations of the core and of
TypeScript, the type and the schema that a type of the theory takes, the roles of the functions that
the translator derives from a declaration, the refusals of the comments of a declaration, the module
of the core of a module of the theory, and the term and the value of a vector.

## Implementation Notes

Every function here computes a value of an environment and reads and writes no file, so a check
reaches it.
-/

public section

namespace Translator

open Translator.Lean

/-- Runs a computation of the translator in an environment, as a program runs it, after recording
the addresses of the sources that the theory names, without a limit of heartbeats, as every reading
of the translator ends by its fuel and the kernel of Lean reduces a value as long as the value
takes. -/
def runIn {α : Type} (environment : Lean.Environment) (computation : Lean.MetaM α) : IO α := do
  let recorded : Lean.MetaM α := do
    Source.recordAddresses
    computation
  let (value, _) ← (recorded.run' {} {}).toIO
    { fileName := "", fileMap := default, maxHeartbeats := 0 } { env := environment }
  return value

/-- Gives the context of a translation into the core: the rules of the translator, the declaration
that labels the identity functor, and the declaration that states the monad of Effect, where the
theory gives each a counterpart. -/
def contextOf (packageNamespace : Lean.Name) : Lean.MetaM Elaborate.Context := do
  let rules ← rulesOf
  return {
    rules
    identity := ← (identityLabelOf? (← Lean.getEnv) rules).mapM
      (declarationReferenceOf packageNamespace)
    effect := ← (← effectLabelOf? rules).mapM (declarationReferenceOf packageNamespace) }

/-- Gives the declarations of the core that a declaration of the theory takes, where the theory
gives it a counterpart in TypeScript, or fails with the reason where the declaration has none. -/
def declarationsOf (packageNamespace name : Lean.Name) :
    Lean.MetaM (List (Core.Declaration Core.TypeTerm Core.Argument Core.Schema)) := do
  let trees ← reifyDeclaration packageNamespace name
  match trees.mapM (Declaration.toCore (← contextOf packageNamespace)) with
  | .ok declarations => return declarations
  | .error refusal => Lean.throwError refusal.render

/-- Gives the declaration of TypeScript that a declaration of the theory takes, where the theory
gives it a counterpart in TypeScript, named without the namespace of its module, or fails with the
reason where the declaration has none. -/
def declarationOf (packageNamespace name : Lean.Name) : Lean.MetaM String := do
  let declarations ← declarationsOf packageNamespace name
  let functorClass ← (← functorClassOf).mapM (declarationReferenceOf packageNamespace)
  return TypeScript.Statement.printBlock (declarations.flatMap (Effect.lowerDeclaration
    { theory := packageNamespace, mainModule := (← Lean.getEnv).mainModule, channels := false }
    functorClass))

/-- Gives the type of TypeScript that a type of the theory takes, as the translator reads it into a
tree, translates it into the core, and lowers it into Effect, or fails with the reason where the
type has none. -/
def typeOf (packageNamespace : Lean.Name) (type : Lean.Expr) : Lean.MetaM String := do
  let context ← contextOf packageNamespace
  let tree ← reify { rules := context.rules, packageNamespace, target := none } (fuelOf type) type
  match tree.toType context with
  | .ok elaborated =>
    return (Effect.lowerType
      { theory := packageNamespace, mainModule := (← Lean.getEnv).mainModule, channels := false }
      elaborated).print
  | .error refusal => Lean.throwError refusal.render

/-- Gives the schema of Effect that a type of data of the theory takes, as the translator reads the
type into a tree, translates it into a schema of the core, and lowers it into Effect, or fails with
the reason where the type has none. -/
def schemaOf (packageNamespace : Lean.Name) (type : Lean.Expr) : Lean.MetaM String := do
  let context ← contextOf packageNamespace
  let tree ← reify { rules := context.rules, packageNamespace, target := none } (fuelOf type) type
  match tree.toSchema context with
  | .ok schema =>
    return (Effect.lowerSchema
      { theory := packageNamespace, mainModule := (← Lean.getEnv).mainModule, channels := false }
      schema).print
  | .error refusal => Lean.throwError refusal.render

/-- Gives the roles of the functions that the translator derives from a declaration of a kind, in
the order of {name}`Falkara.ExportTypeScript.Derived.all`: the schema and the constructor of a
structure of data, the constructor of any other structure and of a bundled structure, the schema of
a refinement, the constructor and the axioms of a class of functors, and the instance of a functor,
a curried functor, and a type constructor, beside the primitive constructor and the guard of a
bundled structure that is its own root and the function at the monad of Effect that a function in a
monad takes, which its definition tells. -/
def derivedOf : DeclarationKind → List Falkara.ExportTypeScript.Derived
  | .dataStructure => [.schema, .constructor]
  | .structure | .bundled => [.constructor]
  | .refinement .. => [.schema]
  | .functorClass => [.constructor, .axioms]
  | .functor | .curriedFunctor | .typeConstructor => [.instance]
  | .type | .function | .value => []

/-- Gives a refusal for every comment that the command {lit}`export_typescript` gives a declaration
of the theory under a role whose function the translator never derives from the declaration, such
as a constructor of a function. -/
def surplusOf (name : Lean.Name) : Lean.MetaM (List Refusal) := do
  let environment ← Lean.getEnv
  -- A theorem takes a test and no declaration, so the translator derives no function from it.
  let derived ← if environment.find? name matches some (.thmInfo _) then pure [] else
    let kind ← kindOf name
    -- A function in a monad that applies an operation of the monad takes a function at the
    -- monad of Effect.
    let effect ← if kind matches .function then
        pure ((← functionMonadsOf (← rulesOf) (← Lean.getConstInfo name)).any
          (·.any (·.2 matches .computation ..)))
      else pure false
    -- A kind of system whose monad is a type parameter with a default value takes a constructor
    -- at the monad of Effect.
    let effectConstructor ← if kind matches .bundled then
        parametersOf (← rulesOf) (← Lean.getConstInfo name) fun parameters _ _ ↦ do
          let inMonad ← parameters.toList.anyM fun parameter ↦ do
            return isTypeConstructorType (← Lean.Meta.inferType parameter) &&
              (← defaultOf? parameter).isSome
          return inMonad && (← effectLabelOf? (← rulesOf)).isSome
      else pure false
    -- A bundled structure that is its own root takes the primitive constructor and the guard.
    let ownRoot ← if kind matches .bundled then pure ((← rootOf name) == name) else pure false
    pure (derivedOf kind ++ (if ownRoot then [.primitiveConstructor, .guard] else []) ++
      (if effectConstructor then [.effectConstructor] else []) ++ if effect then [.effect] else [])
  return (Falkara.ExportTypeScript.Derived.all.filter fun role ↦ !derived.contains role &&
    (Falkara.ExportTypeScript.derivedCommentOf? environment name role).isSome).map
      (.surplusComment name)

/-- Gives the module of the core that a module of the theory of a package takes, with the selected
declarations that the theory gives a counterpart in TypeScript and no body, every function in a
monad at the identity monad alone where the palette of the editor reads the module, or fails with
the reason of the first declaration without one. -/
def coreModuleOf (packageNamespace module : Lean.Name) (identityAlone : Bool := false)
    (includeKind : DeclarationKind → Bool := fun _ ↦ true) :
    Lean.MetaM (Core.Module Core.TypeTerm Core.Argument Core.Schema) := do
  -- The module names the declarations of its own module alone and every other after the namespace
  -- of its module.
  Lean.withEnv ((← Lean.getEnv).setMainModule module) do
  match Module.toCore (← contextOf packageNamespace)
      (← reifyModule packageNamespace module identityAlone includeKind) with
  | .ok core => return core
  | .error refusal => Lean.throwError refusal.render

/-- Gives the module of the core that a module of the theory of a package takes, as a file writes
it, with the selected declarations and the body of every selected function and instance, or fails
with the reason of the first declaration or body without one. -/
def implementedModuleOf (packageNamespace module : Lean.Name)
    (includeKind : DeclarationKind → Bool := fun _ ↦ true) :
    Lean.MetaM (Core.Module Core.TypeTerm Core.Argument Core.Schema) := do
  let core ← coreModuleOf packageNamespace module (includeKind := includeKind)
  Lean.withEnv ((← Lean.getEnv).setMainModule module) do
  let context ← contextOf packageNamespace
  let unavailable := Target.unavailableOf Effect.rule
  let declarations ← core.declarations.mapM fun declaration ↦ do
    match declaration with
    | .function reference documentation typeParameters bundledParameters monad signature none =>
      do
      let body ← match ←
          bodyOf context.rules unavailable packageNamespace reference.declaration with
        | .ok body => pure body
        | .error message => Lean.throwError message
      -- A function at the identity monad takes the body whose operations of the monad the
      -- identity erases.
      let body ← match monad with
        | some .identity =>
          match Core.Term.atIdentity (unfoldingDepth * 16) body.term with
          | some term => pure { body with term }
          | none => Lean.throwError (Refusal.render (.identityFuel reference.declaration))
        | _ => pure body
      return .function reference documentation typeParameters bundledParameters monad signature
        (some body)
    -- An instance takes the action of its functor from the equation that the rules give the
    -- functor.
    | .instance reference documentation typeParameters none => do
      match ← instanceBodyOf context.rules unavailable packageNamespace reference.declaration with
      | .ok body => return .instance reference documentation typeParameters (some body)
      | .error message => Lean.throwError message
    | declaration => return declaration
  return { core with declarations }

/-- Gives the term in the core of the declaration of a vector and the value that the kernel of Lean
computes for it, given the namespace of the theory of the package whose functions the term applies,
or the anonymous name for a vector of a primitive, or fails with the reason where the vector has no
term or no value. -/
def vectorTermOf (packageNamespace declaration : Lean.Name) :
    Lean.MetaM (Core.Term × Core.Expected) := do
  let context ← contextOf packageNamespace
  reifyVector packageNamespace declaration (Target.unavailableOf Effect.rule)
    (coreTypeOf context packageNamespace)

end Translator

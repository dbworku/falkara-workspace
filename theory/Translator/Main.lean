/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Translator.Core.Specification
public import Translator.Design.Read
public import Translator.Lean.Elaborate.Type
public import Translator.Lean.Reify.Declaration
public import Translator.Target.Palette.Primitive
public import Translator.Target.TypeScript.Syntax

import Translator.Design.Diagnostics
import Translator.Export
import Translator.Lean.Body
import Translator.Lean.Design
import Translator.Lean.Elaborate.Declaration
import Translator.Lean.Elaborate.Theorem
import Translator.Lean.Reify.Theorem
import Translator.Lean.Reify.Vector
import Translator.Path
import Translator.Target.Effect.Design
import Translator.Target.Effect.Module
import Translator.Target.Effect.Schema
import Translator.Target.Effect.Test
import Translator.Target.Effect.Vector
import Translator.Target.Palette.Module
import Translator.Target.TypeScript.Imports
import Translator.Target.TypeScript.Print

/-!
# Main

The module defines the program `translator`, which writes the declarations that the theory of a
package gives a counterpart in TypeScript into files of TypeScript, a file for every module of the
theory, as a composition of the phases of the translator: it reads a module of the theory into
trees, translates the trees into the core, lowers the core into the declarations of Effect and the
contract of the module, and prints them with the imports that they name.
The program takes the directory of the theory of the package, such as `Presentation` for
`Falkara/Presentation`, and the directory of the source of the package, and writes the
declarations of every module of the theory, such as
`Falkara/Simulation/Coalgebra/MealyMachine.lean`, into the file of the path that the module `Path`
gives in the directory of the source, such as
`Coalgebra/MealyMachine.ts`, the module of the package itself, named without the namespace of the
package, such as `Falkara.Simulation`, as the folders of the theory order its files and its
namespace orders its names, as Mathlib keeps them apart. Where the package keeps a module of its own
at that path, such as `Colorimetry/Tristimulus.ts` of Falkara Presentation, the program writes the
declarations beside it into the file of the path with the suffix `.theory`, such as
`Colorimetry/Tristimulus.theory.ts`, which that module re-exports. A file imports from Effect the
modules its declarations name, `Brand`, `Schema`, and every module whose function a value calls,
such as `Rational.fromBigInt`, as values and every other module as a type, and every other module
of the theory whose declarations it names as a namespace after the last word of the module, such as
`import type * as Functor from '#src/Functor';`, by the path of the file that the program writes for
the module, as a value where a schema names one of its declarations and as a type otherwise. A file
whose module defines a refinement imports the condition of the refinement as a value from the
module of checks that the package keeps beside the module of the package, such as
`Filename.check.ts`. A file beside a module of the package gives every function the declaration of
its signature and ends with a contract, which names the module of the package as a type. A function
that the module of the package re-exports from the file takes its body from the theory instead, and
so does every function and instance of a file that is the module of the package itself: the program
reads its definition, writes its implementation into the file, and leaves it out of the contract,
and fails with the reason where the definition has no implementation. The program writes the
entry point of the package, `Entrypoint.ts`, which exports every module of the theory as a
namespace, where the package keeps no module of its own. The program writes the theorems of a module
that the theory gives a counterpart in TypeScript into the file of tests of the same path, such as
`Coalgebra/MealyMachine.test.ts`, or with the suffix `.theory` beside a file of tests of the
package, such as `Colorimetry/Tristimulus.theory.test.ts`, as the translator reads a theorem into a
tree under its variables, translates it into a specification of the core, and lowers the
specification into a test of Effect. The program writes no path that holds a file by hand, which a
file whose first line is no header of the translator is, and fails where a file of the theory lies
beside a module that it writes itself, as the file is stale. Before it writes a file, the program
fails with
a reason for every comment that the attribute `counterpart` gives a declaration under a role whose
function the translator never derives from it, such as `constructor` on a function, and it fails at
a declaration that lacks the comment of a function the translator derives from it. The program then
checks the module of the package beside every file, such as `Colorimetry/Tristimulus.ts`, by the
module `Export`, and fails with a reason for every declaration that the module leaves out of its
re-exports, every implementation whose comment differs from the theory, and every function that it
implements although the file implements it.

Given the word `palette`, the directory of the theory of a package, a module of the theory, such as
`Falkara.Simulation.Coalgebra.MealyMachine`, and a file, the program writes instead the palette of
the editor that the module takes into the file, such as `applications/editor/src/Palette.theory.ts`:
it lowers the core of the module into the primitives of the module `Palette` of the target and
prints them with the definition of every declaration as the file of the module writes it, at the
ranges that Lean holds of the declaration.

Given the word `design`, the directory of the theory of a package, a design file of the editor,
such as `applications/editor/designs/Twice.design.json`, and a directory, the program checks the
design instead: it reads the design, elaborates the term of every box with the primitives of the
palettes of the modules of the theory, has the kernel of Lean check every term, and writes the
diagnostics of the design into the directory, such as `Twice.design.diagnostics.json`, and, where
Lean accepts the design, its program, such as `Twice.design.ts`, which imports the package by its
name, such as `@falkara/simulation`, and the test of the program, such as `Twice.design.test.ts`,
where a box of the design is a stream. A refusal of the design is a value of its diagnostics, so the
program exits with `0` once it has written them, and fails only for other arguments or a file that
it cannot read or write.

## Implementation Notes

The mode `design` alone elaborates the texts of Lean that a design holds, by
`Translator.Lean.Design`, the one module of the translator that imports the elaborator of Lean, and
the program takes the interpreter of Lean for it. Every mode imports the modules of the theory with
their environment extensions and runs their initializers, the mode `design` for the notations of
the texts, the writing of the files for the information of the matchers that the body of a
function takes its patterns apart by, and every mode for the instances of the monads that a
function in a monad is written at.

The program writes a file for every module of the theory rather than for every module of the
package, as Effect keeps a module for every data type.

The file at a path decides what the program writes there, so a module moves from the files beside a
module of the package to the module of the package one file at a time, by the deletion of the module
of the package, and the program deletes nothing itself. A file beside a module of the package takes
the suffix `.theory.ts`, which names what the file holds, the declarations of the theory, which the
module of the package re-exports, rather than how the file comes about. The header and the file
`.gitattributes` mark every file that the program writes as generated, and the header names the
translator and the module of the theory that the file comes from.

The imports of a file follow from the names that its declarations name alone, so a file imports
exactly what it names.

The rules of the translator lie in a module of their own, `Falkara.Translation.Rules`, which no
module of the theory imports, so the program imports it beside the theory.
-/

public section

namespace Translator

open Translator.Lean

/-- Runs a computation of the translator in an environment, as a program runs it, without a limit of
heartbeats, as every reading of the translator ends by its fuel and the kernel of Lean reduces a
value as long as the value takes. -/
def runIn {α : Type} (environment : Lean.Environment) (computation : Lean.MetaM α) : IO α := do
  let (value, _) ← (computation.run' {} {}).toIO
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
the order of `ExportTypeScript.Derived.order`: the schema and the constructor of a structure of
data, the constructor of any other structure and of a bundled structure, the schema of a
refinement, the constructor and the axioms of a class of functors, and the instance of a functor, a
curried functor, and a type constructor, beside the function at the monad of Effect that a function
in a monad takes, which its definition tells. -/
def derivedOf : DeclarationKind → List Falkara.ExportTypeScript.Derived
  | .dataStructure => [.schema, .constructor]
  | .structure | .bundled => [.constructor]
  | .refinement .. => [.schema]
  | .functorClass => [.constructor, .axioms]
  | .functor | .curriedFunctor | .typeConstructor => [.instance]
  | .type | .function | .value => []

/-- Gives a refusal for every comment that the attribute `counterpart` gives a declaration of the
theory under a role whose function the translator never derives from the declaration, such as a
constructor of a function. -/
def surplusOf (name : Lean.Name) : Lean.MetaM (List Refusal) := do
  let environment ← Lean.getEnv
  -- A theorem takes a test and no declaration, so the translator derives no function from it.
  let derived ← if environment.find? name matches some (.thmInfo _) then pure [] else
    let kind ← kindOf name
    -- A function in a monad that applies an operation of the monad takes a function at the
    -- monad of Effect.
    let effect ← if kind matches .function then
        pure ((← functionMonadsOf (← rulesOf) (← Lean.getConstInfo name)).any
          (·.any (·.2 matches .effect ..)))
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
    pure (derivedOf kind ++ (if effectConstructor then [.effectConstructor] else []) ++
      if effect then [.effect] else [])
  return (Falkara.ExportTypeScript.Derived.order.filter fun role ↦ !derived.contains role &&
    (Falkara.ExportTypeScript.derivedCommentOf? environment name role).isSome).map
      (.surplusComment name)

/-- Gives the module of the core that a module of the theory of a package takes, with every
declaration that the theory gives a counterpart in TypeScript, and the body of every function and
instance where the package keeps the module whole, and otherwise of every one whose name the module
of the package re-exports from the generated module, every function in a monad at the identity monad
alone where the palette of the editor reads the module, or fails with the reason of the first
declaration or body without one. -/
def coreModuleOf (packageNamespace module : Lean.Name) (reexported : List String := [])
    (identityAlone : Bool := false) (whole : Bool := false) :
    Lean.MetaM (Core.Module Core.TypeTerm Core.Argument Core.Schema) := do
  -- The module names the declarations of its own module alone and every other after the namespace
  -- of its module.
  Lean.withEnv ((← Lean.getEnv).setMainModule module) do
  let context ← contextOf packageNamespace
  let trees ← reifyModule packageNamespace module identityAlone
  let core ← match Module.toCore context trees with
    | .ok core => pure core
    | .error refusal => Lean.throwError refusal.render
  let termContext : Elaborate.TermContext :=
    { rules := context.rules, streams := [], unavailable := Target.unavailableOf Effect.rule }
  let declarations ← core.declarations.mapM fun declaration ↦ do
    match declaration with
    | .function reference documentation typeParameters bundledParameters monad signature none =>
      do
      unless whole || reexported.contains (Effect.valueNameOf reference) do return declaration
      let body ← match ← bodyOf termContext packageNamespace reference.declaration with
        | .ok body => pure body
        | .error refusal => Lean.throwError refusal.render
      -- A function at the identity monad takes the body whose operations of the monad the
      -- identity erases.
      let body ← match monad with
        | some .identity =>
          match Core.Term.atIdentity reference.declaration (unfoldingDepth * 16) body.term with
          | .ok term => pure { body with term }
          | .error refusal => Lean.throwError refusal.render
        | _ => pure body
      return .function reference documentation typeParameters bundledParameters monad signature
        (some body)
    -- An instance that the module of the package re-exports takes the action of its functor from
    -- the equation that the rules give the functor.
    | .instance reference documentation typeParameters none => do
      unless whole || reexported.contains (Effect.instanceNameOf core.functorClass reference) do
        return declaration
      match ← instanceBodyOf termContext packageNamespace reference.declaration with
      | .ok body => return .instance reference documentation typeParameters (some body)
      | .error refusal => Lean.throwError refusal.render
    | declaration => return declaration
  return { core with declarations }

/-- Gives the file of TypeScript that holds the declarations of a module of the core of the theory
of a package, given the functions that the generated modules of the package implement, by their
modules and their names, the bundled structures of the theory, and the paths of the modules that
the package keeps whole, the module among them or not, or refuses with the reason of the first body
without an implementation. -/
def printedFileOf (theory : Lean.Name)
    (core : Core.Module Core.TypeTerm Core.Argument Core.Schema)
    (generated : List (Lean.Name × String) := []) (bundles : List Core.Reference := [])
    (whole : List String := []) : Except Refusal String := do
  let statements ← Effect.lowerModule
    { theory, mainModule := core.module, channels := false } (pathOf theory core.module) core
    (whole.contains (pathOf theory core.module)) generated bundles
  return TypeScript.Module.print {
    header := s!"Written by the translator from `{core.module}`, so every change by hand is lost \
      when the translator runs."
    imports := TypeScript.importsOf (statements.flatMap TypeScript.Statement.symbols) whole
    statements }

/-- Gives the file of TypeScript that holds the declarations of a module of the theory of a package
that the theory gives a counterpart in TypeScript, named without the namespace of the package, with
the body of every function whose name a module of the package would re-export from it, or fails
with the reason of the first declaration or body without one. -/
def fileOf (theory packageNamespace module : Lean.Name) (reexported : List String := []) :
    Lean.MetaM String := do
  match printedFileOf theory (← coreModuleOf packageNamespace module reexported)
      (reexported.map (module, ·)) with
  | .ok file => return file
  | .error refusal => Lean.throwError refusal.render

/-- Gives the file of TypeScript that holds the palette of the editor that a module of the theory of
a package takes, given the namespaces of the theory and of the package and the text of the file of
the module, whose lines give the definition of every declaration at the ranges that Lean holds of
it, or fails with the reason of the first declaration without a primitive. -/
def paletteOf (theory packageNamespace module : Lean.Name) (text : String) :
    Lean.MetaM String := do
  return (Palette.moduleOf module (← primitivesOf theory packageNamespace module text)).print
where
  /-- Gives the primitives of the palette that a module of the theory takes, or fails with the
  reason of the first declaration without a primitive. -/
  primitivesOf (theory packageNamespace module : Lean.Name) (text : String) :
      Lean.MetaM (List Palette.Primitive) := do
    -- A design builds its systems in the identity monad.
    let core ← coreModuleOf packageNamespace module (identityAlone := true)
    let definitions ← (Lean.Source.moduleOf (← Lean.getEnv) module).declarations.filterMapM
      fun name ↦ return (← Lean.findDeclarationRanges? name).map fun ranges ↦
        (name, Lean.Source.definitionOf ranges text)
    match Palette.primitivesOf theory packageNamespace definitions core with
    | .ok primitives => return primitives
    | .error refusal => Lean.throwError refusal.render

/-- Gives the primitive of the palette of every name that a box of a design names, given the
namespace of the theory and the text of every module of the theory, or the reason why the module
of its declaration has no palette: the primitives of the module that declares the declaration of
the name after the namespace of the theory, or the bundled structure that its prefix names for the
constructor of the structure, such as `MealyMachine` for `MealyMachine.make`, and no primitive for
a name of no declaration. -/
def designPrimitivesOf (theory : Lean.Name) (sources : List (Lean.Name × String))
    (design : Design) : Lean.MetaM (List (String × Except String Palette.Primitive)) := do
  let environment ← Lean.getEnv
  let moduleOf? := fun (name : String) ↦ do
    let declaration ← [theory ++ name.toName, (theory ++ name.toName).getPrefix].find?
      environment.contains
    let index ← environment.getModuleIdxFor? declaration
    environment.header.moduleNames[index.toNat]?
  let names := (design.boxes.map (·.primitive)).eraseDups
  let palettes : List (Lean.Name × Except String (List Palette.Primitive)) ←
    (names.filterMap moduleOf?).eraseDups.mapM fun module ↦ do
      let some text := sources.lookup module
        | return (module, .error s!"`{module}` has no source.")
      tryCatch (return (module, .ok (← paletteOf.primitivesOf theory theory module text)))
        fun error ↦ return (module, .error (← error.toMessageData.toString))
  return names.filterMap fun name ↦ do
    match ← palettes.lookup (← moduleOf? name) with
    | .ok primitives => return (name, Except.ok (← primitives.find? (·.name == name)))
    | .error reason => return (name, Except.error reason)

/-- Gives the JSON text of the diagnostics of a design of a name whose file holds a text, and its
program and the test of the program where Lean accepts the design, given the namespace of the
theory, the name of its package, and the text of every module of the theory. -/
def designOf (theory : Lean.Name) (package : String) (sources : List (Lean.Name × String))
    (name text : String) : Lean.MetaM (String × Option (String × Option String)) := do
  match Design.read name text with
  | .error refusal =>
    return ({ design := name, refusals := [refusal], types := [], terms := [] :
      Design.Diagnostics }.render, none)
  | .ok design =>
    let outcome ← Lean.Design.elaborate (← contextOf theory) theory
      (Target.unavailableOf Effect.rule) (← designPrimitivesOf theory sources design) design
    -- The expression of Effect of every binding, or the refusal of its box.
    let lowered ← outcome.design.bindings.mapM fun binding ↦ do
      match Effect.bindingExpressionOf theory binding with
      | .ok expression => return Except.ok (binding.box, binding.name, expression.print)
      | .error refusal =>
        return .error (DesignRefusal.untranslatable binding.box (← refusal.render.toString))
    let effects := lowered.filterMap (·.toOption)
    let refusals := outcome.refusals ++ lowered.filterMap fun
      | .error refusal => some refusal
      | .ok _ => none
    let diagnostics : Design.Diagnostics := {
      design := name
      refusals
      types := outcome.types
      terms := outcome.terms.filterMap fun (box, lean) ↦
        (effects.lookup box).map fun (binding, effect) ↦ (box, { lean, effect, binding }) }
    let header := s!"Written by the translator from the design `{name}`, so every change by hand \
      is lost when the translator runs."
    if !refusals.isEmpty then return (diagnostics.render, none)
    match Effect.designModuleOf theory package header outcome.design with
    | .ok program =>
      return (diagnostics.render, some (program.print,
        if outcome.design.checks.isEmpty then none
        else some (Effect.designTestModuleOf header outcome.design).print))
    | .error refusal =>
      return ({ diagnostics with refusals := [.untranslatable name (← refusal.render.toString)] }
        |>.render, none)

/-- Gives the test of TypeScript that a theorem of the theory takes, where the theory gives it a
counterpart in TypeScript, given the namespaces of the theory and of the package and the functions
that the generated modules implement, by their modules and their names, or fails with the reason
where the theorem has none. -/
def testOf (theory packageNamespace name : Lean.Name)
    (generated : List (Lean.Name × String) := []) : Lean.MetaM TypeScript.Statement := do
  let rules ← rulesOf
  reifyTheorem packageNamespace name fun tree ↦ do
    let specification ← tree.toSpecification
      { rules, streams := [], unavailable := Target.unavailableOf Effect.rule }
    Effect.lowerSpecification theory specification generated

/-- Gives the file of tests of TypeScript that holds the tests of the theorems of a module of the
theory of a package, given the functions that the generated modules implement, by their modules and
their names, which imports the modules of the package that the tests name in the order of the
modules of the theory. -/
def testFileOf (theory module : Lean.Name) (packageNamespace : Lean.Name)
    (theorems : List Lean.Name) (generated : List (Lean.Name × String) := []) :
    Lean.MetaM String := do
  let moduleNames := (← Lean.getEnv).header.moduleNames.toList
  let tests ← theorems.mapM fun name ↦ testOf theory packageNamespace name generated
  return TypeScript.Module.print (Effect.testModuleOf
    s!"Written by the translator from `{module}`, so every change by hand is lost when the \
      translator runs."
    (pathOf theory module)
    (fun path ↦ (moduleNames.findIdx? (pathOf theory · == path)).getD moduleNames.length)
    tests)

/-- Gives every vector of the rules of the translator in the core, in the order of the primitives,
or fails with the reason where a vector has no term or no value. -/
def vectorsOf : Lean.MetaM (List Core.Vector) := do
  let rules ← rulesOf
  let environment ← Lean.getEnv
  Falkara.Translation.Primitive.all.flatMapM fun primitive ↦
    (Falkara.Translation.vectorsOf environment primitive).mapM fun vector ↦ do
      let (tree, expected) ← reifyVector vector
      -- Every parameter of a function of a vector takes its closed type, as a target infers no
      -- type of the parameters of a function that it composes before it passes it on.
      let context ← contextOf .anonymous
      let types ← (Lean.Design.candidateTypesOf tree.source).eraseDups.filterMapM fun type ↦ do
        return (← Lean.Design.coreTypeOf context .anonymous type).map (type, ·)
      match tree.toTerm
          { rules, streams := [], unavailable := Target.unavailableOf Effect.rule, types }
          (tree.source.approxDepth.toNat + 256) with
      | .ok term => return { primitive, term, expected }
      | .error refusal => Lean.throwError refusal.render

/-- Gives the file of the tests of every vector of the rules of the translator, or fails with the
reason where a vector has no test. -/
def vectorFileOf : Lean.MetaM String := do
  match (← vectorsOf).mapM Effect.lowerVector with
  | .ok tests =>
    return TypeScript.Module.print (Effect.vectorModuleOf
      "Written by the translator from the vectors of its rules, so every change by hand is lost \
        when the translator runs." tests)
  | .error refusal => Lean.throwError refusal.render

/-- Gives every module of the theory of a package, the files of Lean under the directory of the
theory, such as `Falkara/Presentation`. -/
def modulesOf (directoryOfTheory : String) : IO (List Lean.Name) := do
  return (← (System.FilePath.mk "Falkara" / directoryOfTheory).walkDir).toList.filterMap fun path ↦
    if path.extension == some "lean" then
      some ((path.withExtension "").components.foldl Lean.Name.mkStr .anonymous)
    else none

end Translator

/-- Writes a file of TypeScript for every module of the theory of a package into the directory of
the source of the package, and checks the module of the package beside every file, writes the
palette of the editor that a module of the theory takes into a file, or checks a design of the
editor and writes its diagnostics and its program into a directory. -/
def main (arguments : List String) : IO Unit := do
  if let ["design", directoryOfTheory, file, directory] := arguments then
    let fileName := (System.FilePath.mk file).fileName.getD ""
    unless fileName.endsWith ".design.json" && fileName.length > ".design.json".length do
      throw (IO.userError (← (Translator.Refusal.render .arguments).toString))
    let name := String.ofList (fileName.toList.take (fileName.length - ".design.json".length))
    Lean.initSearchPath (← Lean.findSysroot)
    -- The parser of the texts of the parameters takes the notations of the imported modules from
    -- their initializers, which the program runs as it imports them.
    Translator.Lean.Design.enableInitializers
    let theory := Lean.Name.mkStr `Falkara directoryOfTheory
    let modules ← Translator.modulesOf directoryOfTheory
    -- The primitives take the labels of their structures from every module of the theory, and the
    -- rules of the translator lie in a module of their own, which the theory never imports.
    let environment ← Lean.importModules
      ((modules ++ [`Falkara.Translation.Rules]).map ({ module := · })).toArray {}
      (loadExts := true)
    let sources ← modules.mapM fun module ↦ do
      return (module, ← IO.FS.readFile (Lean.modToFilePath "." module "lean"))
    let text ← IO.FS.readFile file
    -- The package of the theory, which the program imports by its name, such as
    -- `@falkara/simulation`.
    let package := s!"@falkara/{"-".intercalate
      (Translator.Palette.wordsOf directoryOfTheory |>.map String.toLower)}"
    let (diagnostics, program) ← Translator.runIn environment
      (Translator.designOf theory package sources name text)
    IO.FS.createDirAll directory
    IO.FS.writeFile (System.FilePath.mk directory / s!"{name}.design.diagnostics.json") diagnostics
    if let some (program, test) := program then
      IO.FS.writeFile (System.FilePath.mk directory / s!"{name}.design.ts") program
      if let some test := test then
        IO.FS.writeFile (System.FilePath.mk directory / s!"{name}.design.test.ts") test
    return
  if let ["palette", directoryOfTheory, moduleName, file] := arguments then
    Lean.initSearchPath (← Lean.findSysroot)
    let theory := Lean.Name.mkStr `Falkara directoryOfTheory
    let module := moduleName.toName
    -- The module takes the labels of its structures from every module of the theory, and the rules
    -- of the translator lie in a module of their own, which the theory never imports. A function
    -- in a monad takes the instances of the monad, which an extension of the environment holds.
    Translator.Lean.Design.enableInitializers
    let environment ← Lean.importModules
      (((← Translator.modulesOf directoryOfTheory) ++ [`Falkara.Translation.Rules]).map
        ({ module := · })).toArray {}
      (loadExts := true)
    let text ← IO.FS.readFile (Lean.modToFilePath "." module "lean")
    IO.FS.writeFile file
      (← Translator.runIn environment (Translator.paletteOf theory theory module text))
    return
  let [directoryOfTheory, directory] := arguments
    | throw (IO.userError (← (Translator.Refusal.render .arguments).toString))
  Lean.initSearchPath (← Lean.findSysroot)
  let theory := Lean.Name.mkStr `Falkara directoryOfTheory
  let modules ← Translator.modulesOf directoryOfTheory
  -- The rules of the translator, their vectors, and the equations of the instances lie in modules
  -- of their own, which the theory never imports. The body of a function reads the matchers of its
  -- patterns, whose information an extension of the environment holds, so the program loads the
  -- extensions as it imports, which takes the initializers of the imported modules.
  Translator.Lean.Design.enableInitializers
  let environment ← Lean.importModules
    ((modules ++ [`Falkara.Translation.Rules, `Falkara.Translation.Vectors,
        `Falkara.Translation.Instances]).map
      ({ module := · })).toArray {}
    (loadExts := true)
  let sources := modules.map (Translator.Lean.Source.moduleOf environment)
  -- A comment under a role whose function the translator never derives fails the program before
  -- it writes a file, as no file takes the comment.
  let surplus ← Translator.runIn environment (sources.flatMapM fun source ↦
    (source.declarations ++ source.theorems).flatMapM Translator.surplusOf)
  unless surplus.isEmpty do
    throw (IO.userError ("\n\n".intercalate (← surplus.mapM (·.render.toString))))
  -- A path is the translator's own where it is free or its file opens with the header of the
  -- translator, and the program writes no other path.
  let handwrittenOf := fun (path : System.FilePath) ↦ do
    if ← path.pathExists then
      let text ← IO.FS.readFile path
      return if text.startsWith "// Written by the translator from" then none else some text
    return none
  let write := fun (path : System.FilePath) (text : String) ↦ do
    if (← handwrittenOf path).isSome then
      throw (IO.userError (← (Translator.Refusal.handwrittenFile path.toString).render.toString))
    if let some parent := path.parent then IO.FS.createDirAll parent
    IO.FS.writeFile path text
  -- A module of the package by hand beside a module of the theory takes its declarations from the
  -- file of the theory, whose path takes the suffix `.theory`, and the program writes the module of
  -- the package itself otherwise, where the old file of the theory is stale.
  let pathOf := fun (module : Lean.Name) ↦
    System.FilePath.mk directory / Translator.pathOf theory module
  let placeOf := fun (module : Lean.Name) (extension : String) ↦ do
    let handwritten ← handwrittenOf ((pathOf module).addExtension extension)
    if handwritten.isNone then
      let stale := (pathOf module).addExtension s!"theory.{extension}"
      if ← stale.pathExists then
        throw (IO.userError (← (Translator.Refusal.staleFile stale.toString
          ((pathOf module).addExtension extension).toString).render.toString))
    return handwritten
  -- The module of the package asks for the body of a function by re-exporting it, and the body of
  -- a function calls a function of another module where that module gives its body as well.
  let cores ← sources.filterMapM fun source ↦ do
    if source.declarations.isEmpty then return none
    let handwritten ← placeOf source.module "ts"
    let specifier := s!"#src/{Translator.pathOf theory source.module}.theory"
    let core ← Translator.runIn environment (Translator.coreModuleOf theory source.module
      ((handwritten.map (Translator.reexportedOf specifier)).getD [])
      (whole := handwritten.isNone))
    return some (source.module, handwritten, core)
  let generated := cores.flatMap fun (module, _, core) ↦ core.declarations.filterMap fun
    | .function reference _ _ _ _ _ (some _) =>
      some (module, Translator.Effect.valueNameOf reference)
    | .instance reference _ _ (some _) =>
      some (module, Translator.Effect.instanceNameOf core.functorClass reference)
    | _ => none
  let whole := cores.filterMap fun (module, handwritten, _) ↦
    if handwritten.isNone then some (Translator.pathOf theory module) else none
  -- The body of a function builds a bundled structure of any module as the object of its fields.
  let bundles ← Translator.runIn environment (sources.flatMapM fun source ↦
    source.declarations.filterMapM fun name ↦ do
      if (← Translator.Lean.kindOf name) matches .bundled then
        return some (← Translator.Lean.declarationReferenceOf theory name)
      return none)
  cores.forM fun (module, handwritten, core) ↦ do
    let path := pathOf module
    let specifier := s!"#src/{Translator.pathOf theory module}.theory"
    match Translator.printedFileOf theory core generated bundles whole with
    | .ok file =>
      write (path.addExtension (if handwritten.isNone then "ts" else "theory.ts")) file
    | .error refusal => throw (IO.userError (← refusal.render.toString))
    if let some text := handwritten then
      let mismatches := Translator.mismatchesOf (path.addExtension "ts").toString specifier text
        (core.declarations.flatMap (Translator.reexportsOf core.functorClass))
        (core.declarations.flatMap (Translator.implementationsOf core.functorClass))
        (core.declarations.flatMap (Translator.generatedOf core.functorClass))
      unless mismatches.isEmpty do
        throw (IO.userError ("\n\n".intercalate (← mismatches.mapM (·.render.toString))))
  -- The package takes its entry point from the translator where it keeps every module of the theory
  -- whole and no module of its own, every module as a namespace after the last word of its path.
  let entrypoint := System.FilePath.mk directory / "Entrypoint.ts"
  let files ← (System.FilePath.mk directory).walkDir
  let ownModules := files.all fun file ↦
    file == entrypoint || file.toString.endsWith ".test.ts" || file.extension != some "ts" ||
      whole.any fun path ↦ (System.FilePath.mk directory / path).addExtension "ts" == file
  if !cores.isEmpty && whole.length == cores.length && ownModules &&
      (← handwrittenOf entrypoint).isNone then
    write entrypoint (Translator.TypeScript.Module.print {
      header := s!"Written by the translator from the modules of `{theory}`, so every change by \
        hand is lost when the translator runs."
      imports := []
      statements := (whole.mergeSort fun first second ↦ decide (first ≤ second)).map fun path ↦
        .exportNamespace ((System.FilePath.mk path).fileName.getD path) s!"#src/{path}" })
  sources.forM fun source ↦ do
    if !source.theorems.isEmpty then
      let handwritten ← placeOf source.module "test.ts"
      let text ← Translator.runIn environment
        (Translator.testFileOf theory source.module theory source.theorems generated)
      write ((pathOf source.module).addExtension
        (if handwritten.isNone then "test.ts" else "theory.test.ts")) text
  -- Every package computes by the rules of Effect, so every package checks them by their vectors.
  write (System.FilePath.mk directory / "Translation.test.ts")
    (← Translator.runIn environment Translator.vectorFileOf)

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Core.Specification
public import Translator.Lean.Elaborate.Type
public import Translator.Lean.Reify.Declaration
public import TypeScript.Syntax

import Lean.DocString
import Translator.Lean.Body
import Translator.Lean.Elaborate.Declaration
import Translator.Lean.Elaborate.Theorem
import Translator.Lean.Reify.Theorem
import Translator.Lean.Reify.Vector
import Translator.Path
import Translator.Target
import Translator.Target.Effect.Module
import Translator.Target.Effect.Register
import Translator.Target.Effect.Schema
import Translator.Target.Effect.Test
import Translator.Target.Effect.Vector
import TypeScript.Imports
import TypeScript.Print

/-!
# Translate

The module defines the translation of the theory of a package into the files of TypeScript of the
package, as a composition of the phases of the translator: it reads a module of the theory into
trees, translates the trees into the core, lowers the core into the declarations of Effect, and
prints them with the imports that they name. Every file of a module of the theory, such as
{lit}`Falkara/Simulation/Coalgebra/MealyMachine.lean`, takes the path that the module {lit}`Path`
gives in the directory of the source, such as {lit}`Coalgebra/MealyMachine.ts`, the module of the
package itself, named without the namespace of the package, such as {lit}`Falkara.Simulation`, as
the folders of the theory order its files and its namespace orders its names, as Mathlib keeps them
apart. A file imports from Effect the modules its declarations name, {lit}`Brand`, {lit}`Schema`,
and every module whose function a value calls, such as {lit}`Rational.fromBigInt`, as values and
every other module as a type, and every other module of the theory whose declarations it names as a
namespace after the last word of the module, such as
{lit}`import type * as Functor from '#src/Functor';`, as a value where a schema or a body names one
of its declarations and as a type otherwise. Every function and every instance takes its body from
the theory: the translation reads its definition, or the equation of its value or of its instance
that the rules give, and writes its implementation into the file, and fails with the reason where
the definition has no implementation. The package takes the entry point {lit}`Entrypoint.ts`,
which exports every module of the theory as a namespace, where it keeps no module of its own. The
theorems of a module that the binding exports take the file of tests of the same path, such as
{lit}`Coalgebra/MealyMachine.test.ts`, as the translator reads a theorem into a tree under its
variables, translates it into a specification of the core, and lowers the specification into a
test of Effect, and the laws of the class of functors at every instance of the module take tests of
the same file, such as {lit}`Functor.test.ts`, and so does every vector of a function of the
module, which checks the function that the translator writes at the value that the kernel of Lean
computes for the vector. A path that holds a file by hand, a file whose first line is no header of a
program of the theory, takes no file, and a file that the translator wrote and that the run gives
no longer, a stale file, fails the run, as nothing else deletes it. Before it gives a file, the
translation fails with a reason for every comment that the command {lit}`export_typescript` gives a
declaration under a role whose function the translator never derives from it, such as
{lit}`constructor` on a function, and it fails at a declaration that lacks the comment of a
function the translator derives from it.

The module defines as well the conformance suite: the tests of every vector of the rules, which
check every rule of the translator that assumes a statement of Effect against the value that the
kernel of Lean computes, and the register of the assumptions, by
{module}`Translator.Target.Effect.Register`, with the versions of Lean and of Mathlib, which
{lit}`lake-manifest.json` pins, and the audit of the rules of Effect and of the functions that the
binding exports, which refuses an assumption and a function that no vector checks.

## Implementation Notes

Every function here computes a value of an environment and reads and writes no file, so a check
reaches it, and the program {lit}`translator` reads the files, calls the functions, and writes what
they give, but {lit}`writeOwnFiles`, by which the translator, the palette program, and the design
program write their files, and whose refusals {lit}`writingRefusalsOf` computes, so a check
reaches them.

The translation writes a file for every module of the theory rather than for every module of the
package, as Effect keeps a module for every data type.

A module of the theory is the module of the package, and a module of the package by hand at its
path fails the program rather than takes the declarations of the theory beside it, and the program
deletes nothing itself, so a file that it wrote and writes no longer, such as that of a module
deleted from the theory, fails it until a person deletes the file. The header and the file
{lit}`.gitattributes` mark every file that the program writes as generated, and the header names the
translator and the module of the theory that the file comes from, or the module of the binding
where the binding declares the declarations of the file, such as the effect functor.

The imports of a file follow from the names that its declarations name alone, so a file imports
exactly what it names.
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
the order of {name}`Falkara.ExportTypeScript.Derived.order`: the schema and the constructor of a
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
  return (Falkara.ExportTypeScript.Derived.order.filter fun role ↦ !derived.contains role &&
    (Falkara.ExportTypeScript.derivedCommentOf? environment name role).isSome).map
      (.surplusComment name)

/-- Gives the module of the core that a module of the theory of a package takes, with every
declaration that the theory gives a counterpart in TypeScript and no body, every function in a
monad at the identity monad alone where the palette of the editor reads the module, or fails with
the reason of the first declaration without one. -/
def coreModuleOf (packageNamespace module : Lean.Name) (identityAlone : Bool := false) :
    Lean.MetaM (Core.Module Core.TypeTerm Core.Argument Core.Schema) := do
  -- The module names the declarations of its own module alone and every other after the namespace
  -- of its module.
  Lean.withEnv ((← Lean.getEnv).setMainModule module) do
  match Module.toCore (← contextOf packageNamespace)
      (← reifyModule packageNamespace module identityAlone) with
  | .ok core => return core
  | .error refusal => Lean.throwError refusal.render

/-- Gives the module of the core that a module of the theory of a package takes, as a file writes
it, with every declaration that the theory gives a counterpart in TypeScript and the body of every
function and instance, or fails with the reason of the first declaration or body without one. -/
def implementedModuleOf (packageNamespace module : Lean.Name) :
    Lean.MetaM (Core.Module Core.TypeTerm Core.Argument Core.Schema) := do
  let core ← coreModuleOf packageNamespace module
  Lean.withEnv ((← Lean.getEnv).setMainModule module) do
  let context ← contextOf packageNamespace
  let termContext : Elaborate.TermContext :=
    { rules := context.rules, streams := [], unavailable := Target.unavailableOf Effect.rule }
  let declarations ← core.declarations.mapM fun declaration ↦ do
    match declaration with
    | .function reference documentation typeParameters bundledParameters monad signature none =>
      do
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
    -- An instance takes the action of its functor from the equation that the rules give the
    -- functor.
    | .instance reference documentation typeParameters none => do
      match ← instanceBodyOf termContext packageNamespace reference.declaration with
      | .ok body => return .instance reference documentation typeParameters (some body)
      | .error refusal => Lean.throwError refusal.render
    | declaration => return declaration
  return { core with declarations }

/-- Gives the file of TypeScript that holds the declarations of a module of the core of the theory
of a package, given the functions that the modules of the package declare, by their modules and
their names, and the bundled structures of the theory, or refuses with the reason of the first
body without an implementation. -/
def printedFileOf (theory : Lean.Name)
    (core : Core.Module Core.TypeTerm Core.Argument Core.Schema)
    (functions : List (Lean.Name × String) := []) (bundles : List Core.Reference := []) :
    Except Refusal String := do
  let statements ← Effect.lowerModule { theory, mainModule := core.module, channels := false } core
    functions bundles
  return TypeScript.Module.print {
    header := s!"Written by the translator from `{core.module}`, so every change by hand is lost \
      when the translator runs."
    imports := TypeScript.importsOf (statements.flatMap TypeScript.Statement.symbols)
    statements }

/-- Gives the file of TypeScript that holds the declarations of a module of the theory of a package
that the theory gives a counterpart in TypeScript, named without the namespace of the package, with
the body of every function and instance, or fails with the reason of the first declaration or body
without one. -/
def fileOf (theory packageNamespace module : Lean.Name) : Lean.MetaM String := do
  let core ← implementedModuleOf packageNamespace module
  match printedFileOf theory core (core.declarations.filterMap fun
      | .function reference _ _ _ monad _ (some _) =>
        some (module, Effect.valueNameOf (Effect.functionReferenceOf monad reference))
      | _ => none) with
  | .ok file => return file
  | .error refusal => Lean.throwError refusal.render

/-- Gives the test of TypeScript that a theorem of the theory takes, where the theory gives it a
counterpart in TypeScript, given the namespaces of the theory and of the package and the functions
that the modules of the package declare, by their modules and their names, or fails with the reason
where the theorem has none. -/
def testOf (theory packageNamespace name : Lean.Name)
    (functions : List (Lean.Name × String) := []) : Lean.MetaM TypeScript.Statement := do
  let rules ← rulesOf
  reifyTheorem packageNamespace name fun tree ↦ do
    let specification ← tree.toSpecification
      { rules, streams := [], unavailable := Target.unavailableOf Effect.rule }
    Effect.lowerSpecification theory specification functions

/-- Gives the tests of TypeScript of the laws of the class of functors at every instance of a module
of the core of the theory of a package, or fails with the reason where an instance has none. -/
def lawTestsOf (theory : Lean.Name) (core : Core.Module Core.TypeTerm Core.Argument Core.Schema) :
    Lean.MetaM (List TypeScript.Statement) := do
  let some functorClass := core.functorClass | return []
  core.declarations.flatMapM fun
    | .instance reference _ typeParameters (some _) => do
      return (← instanceLawsOf theory reference.declaration
        (typeParameters.map fun parameter ↦ (parameter.name, parameter.kind))).map
          (Effect.lowerInstanceLaw theory functorClass)
    | _ => return []

/-- Gives the term in the core of the declaration of a vector and the value that the kernel of Lean
computes for it, given the namespace of the theory of the package whose functions the term applies,
or the anonymous name for a vector of a primitive, or fails with the reason where the vector has no
term or no value. -/
def vectorTermOf (packageNamespace declaration : Lean.Name) :
    Lean.MetaM (Core.Term × Core.Expected) := do
  let rules ← rulesOf
  let (tree, expected) ← reifyVector packageNamespace declaration
  -- Every parameter of a function of a vector takes its closed type, as a target infers no type of
  -- the parameters of a function that it composes before it passes it on.
  let context ← contextOf packageNamespace
  let types ← (candidateTypesOf tree.source).eraseDups.filterMapM fun type ↦ do
    return (← coreTypeOf context packageNamespace type).map (type, ·)
  match tree.toTerm { rules, streams := [], unavailable := Target.unavailableOf Effect.rule, types }
      (tree.source.approxDepth.toNat + 256) with
  | .ok term => return (term, expected)
  | .error refusal => Lean.throwError refusal.render

/-- Gives every vector of a function of the theory of a package in the core, each named after the
last word of its declaration, with a comment that names the value it checks by the comment of its
declaration, and computing in the monad of the
computations where its declaration is a computation, a stream, or a resumption in the model of
Effect, or fails with the reason where a vector has no term or no value. -/
def functionVectorsOf (packageNamespace function : Lean.Name) :
    Lean.MetaM (List Core.FunctionVector) := do
  let environment ← Lean.getEnv
  let rules ← rulesOf
  (Falkara.Translation.functionVectorsOf environment function).mapM fun vector ↦ do
    let (term, expected) ← vectorTermOf packageNamespace vector.declaration
    let documentation := Lean.Source.documentationOf environment
      s!"Checks the value that the kernel of Lean computes for {
        ((← Lean.findDocString? environment vector.declaration).getD "").decapitalize}" none
    let computation := match (← Lean.getConstInfo vector.declaration).type.getAppFn with
      | .const former _ =>
        [some Core.Former.reader, some .monadicStream, some .monadicResumption].contains
          (Falkara.Translation.formerOf? rules former)
      | _ => false
    return {
      name := match vector.declaration with
        | .str _ last => last
        | declaration => declaration.toString
      documentation
      term
      expected
      computation }

/-- Gives the file of tests of TypeScript that holds the tests of the theorems of a module of the
theory of a package, the tests of the laws of its instances, and the tests of the vectors of its
functions, given the functions that the modules of the package declare, by their modules and their
names, which imports the modules of the package that the tests name in the order of the modules of
the theory. -/
def testFileOf (theory module : Lean.Name) (packageNamespace : Lean.Name)
    (theorems : List Lean.Name) (functions : List (Lean.Name × String) := [])
    (laws vectors : List TypeScript.Statement := []) : Lean.MetaM String := do
  let moduleNames := (← Lean.getEnv).header.moduleNames.toList
  let tests ← theorems.mapM fun name ↦ testOf theory packageNamespace name functions
  return TypeScript.Module.print (Effect.testModuleOf
    s!"Written by the translator from `{module}`, so every change by hand is lost when the \
      translator runs."
    (pathOf theory module)
    (fun path ↦ (moduleNames.findIdx? (pathOf theory · == path)).getD moduleNames.length)
    (tests ++ laws ++ vectors))

/-- Gives the program of the theory that wrote the text of a file, {lit}`the translator`,
{lit}`the palette program`, or {lit}`the design program`, whose header is the first line of the
text, a comment of TypeScript or of Markdown that opens with {lit}`Written by`, the program, and
{lit}`from`, or none where the text is written by hand. -/
def writerOf? (text : String) : Option String :=
  ["the translator", "the palette program", "the design program"].find? fun program ↦
    ["// ", "<!-- "].any fun opening ↦ text.startsWith s!"{opening}Written by {program} from"

/-- Gives the refusals of a run of a program of the theory, such as {lit}`the translator`, that
writes files at paths, given the files that the run looks after, each by its path and its text:
every path that the run writes and that holds a file by hand, and every file that the program wrote
and that the run writes no longer, a stale file, which would stay behind, as a program writes over
no file by hand and leaves no file of its own that the theory no longer gives. -/
def writingRefusalsOf (program : String) (held : List (System.FilePath × String))
    (written : List System.FilePath) : List Refusal :=
  held.filterMap fun (path, text) ↦
    if written.contains path then
      if (writerOf? text).isNone then some (.handwrittenFile path.toString) else none
    else if writerOf? text == some program then some (.staleFile path.toString program)
    else none

/-- Writes the files that a run of a program of the theory, such as {lit}`the translator`, gives,
each by its path and its text, with the directories of their paths, given the paths of the files
that the run looks after, or writes nothing and fails with every refusal that
{name}`writingRefusalsOf` gives of them and of the paths that the run writes. A file that is no
text of UTF-8 is written by hand. -/
def writeOwnFiles (program : String) (held : List System.FilePath)
    (files : List (System.FilePath × String)) : IO Unit := do
  let texts ← (held ++ files.map (·.1)).eraseDups.filterMapM fun path ↦ do
    if !(← path.pathExists) || (← path.isDir) then return none
    return some (path, (String.fromUTF8? (← IO.FS.readBinFile path)).getD "")
  let refusals := writingRefusalsOf program texts (files.map (·.1))
  unless refusals.isEmpty do
    throw (IO.userError ("\n\n".intercalate (← refusals.mapM (·.render.toString))))
  files.forM fun (path, text) ↦ do
    if let some parent := path.parent then IO.FS.createDirAll parent
    IO.FS.writeFile path text

/-- Gives every file that the theory of a package takes in the directory of the source of the
package, each by its path and its text, in the order that the program writes them: the file of
every module of the theory with a declaration, the entry point, where the package keeps no module
of its own among the paths that the directory holds and the directory holds no entry point by hand,
and the file of tests of every module with a theorem with a test, an instance, whose laws its tests
check, or a function with a vector, given the namespace of the theory, its modules, the paths that
the directory holds, and the text of the entry point that it holds, where it holds one. It fails
with the reason of every comment under a role whose function the translator never derives, before
any file, as no file takes the comment, and with the reason of the first declaration, body,
theorem, or vector without a counterpart. -/
def packageFilesOf (theory : Lean.Name) (sources : List Lean.Source.Module)
    (directory : System.FilePath) (held : List System.FilePath) (entrypoint : Option String) :
    Lean.MetaM (List (System.FilePath × String)) := do
  let surplus ← sources.flatMapM fun source ↦
    (source.declarations ++ source.theorems).flatMapM surplusOf
  unless surplus.isEmpty do
    Lean.throwError (Lean.MessageData.joinSep (surplus.map (·.render)) "\n\n")
  let pathOf := fun (module : Lean.Name) ↦ directory / Translator.pathOf theory module
  let cores ← sources.filterMapM fun source ↦ do
    if source.declarations.isEmpty then return none
    return some (source.module, ← implementedModuleOf theory source.module)
  -- A term at the monad of Effect calls a function of any module at the monad of Effect, where the
  -- module writes it there.
  let functions := cores.flatMap fun (module, core) ↦ core.declarations.filterMap fun
    | .function reference _ _ _ monad _ (some _) =>
      some (module, Effect.valueNameOf (Effect.functionReferenceOf monad reference))
    | _ => none
  -- The body of a function builds a bundled structure of any module by its primitive constructor.
  let bundles ← sources.flatMapM fun source ↦ source.declarations.filterMapM fun name ↦ do
    if (← kindOf name) matches .bundled then
      return some (← declarationReferenceOf theory name)
    return none
  let moduleFiles ← cores.mapM fun (module, core) ↦ do
    match printedFileOf theory core functions bundles with
    | .ok file => return ((pathOf module).addExtension "ts", file)
    | .error refusal => Lean.throwError refusal.render
  -- The package takes its entry point from the translator where it keeps no module of its own,
  -- every module of the theory as a namespace after the last word of its path.
  let entrypointPath := directory / "Entrypoint.ts"
  let written : List String := cores.map fun (module, _) ↦ Translator.pathOf theory module
  let ownModules := held.all fun file ↦
    file == entrypointPath || file.toString.endsWith ".test.ts" || file.extension != some "ts" ||
      written.any fun path ↦ (directory / path).addExtension "ts" == file
  let entrypointFile := if !cores.isEmpty && ownModules &&
      entrypoint.all (writerOf? · == some "the translator") then
      [(entrypointPath, TypeScript.Module.print {
        header := s!"Written by the translator from the modules of `{theory}`, so every change by \
          hand is lost when the translator runs."
        imports := []
        statements := (written.mergeSort fun first second ↦ decide (first ≤ second)).map
          fun path ↦
            .exportNamespace ((System.FilePath.mk path).fileName.getD path) s!"#src/{path}" })]
    else []
  -- A module takes a file of tests where it has a theorem with a test, an instance, whose laws its
  -- tests check, or a function with a vector.
  let testFiles ← sources.filterMapM fun source ↦ do
    let laws ← match cores.find? (·.1 == source.module) with
      | some (_, core) => lawTestsOf theory core
      | none => pure []
    let vectors ← source.declarations.flatMapM fun name ↦ do
      match (← functionVectorsOf theory name).mapM
          (Effect.lowerFunctionVector theory functions bundles) with
      | .ok tests => return tests
      | .error refusal => Lean.throwError refusal.render
    if source.theorems.isEmpty && laws.isEmpty && vectors.isEmpty then return none
    return some ((pathOf source.module).addExtension "test.ts",
      ← testFileOf theory source.module theory source.theorems functions laws vectors)
  return moduleFiles ++ entrypointFile ++ testFiles

/-- Gives every vector of the rules of the translator in the core, in the order of the primitives,
or fails with the reason where a vector has no term or no value. -/
def vectorsOf : Lean.MetaM (List Core.Vector) := do
  let environment ← Lean.getEnv
  Core.Primitive.all.flatMapM fun primitive ↦
    (Falkara.Translation.vectorsOf environment primitive).mapM fun vector ↦ do
      let (term, expected) ← vectorTermOf .anonymous vector.declaration
      return { primitive, term, expected }

/-- Gives every function of the theory that the binding exports, a declaration that is no theorem
and takes parameters, in the order of the exports. -/
def exportedFunctionsOf : Lean.MetaM (List Lean.Name) := do
  let environment ← Lean.getEnv
  (Falkara.ExportTypeScript.exportsOf environment).filterMapM fun exported ↦ do
    if environment.find? exported.declaration matches some (.thmInfo _) then return none
    return if (← kindOf exported.declaration) matches .function then some exported.declaration
      else none

/-- Gives the refusals of the audit of the rules of Effect and of the functions that the binding
exports, by the vectors that the records of the translation hold. -/
def auditOf : Lean.MetaM (List Refusal) := do
  let environment ← Lean.getEnv
  return Target.audit Effect.rule
    (fun primitive ↦ !(Falkara.Translation.vectorsOf environment primitive).isEmpty)
    (← exportedFunctionsOf)
    fun function ↦ !(Falkara.Translation.functionVectorsOf environment function).isEmpty

/-- Gives the file of the tests of every vector of the rules of the translator, or fails with the
reason where a vector has no test. -/
def vectorFileOf : Lean.MetaM String := do
  match (← vectorsOf).mapM Effect.lowerVector with
  | .ok tests =>
    return TypeScript.Module.print (Effect.vectorModuleOf
      "Written by the translator from the vectors of its rules, so every change by hand is lost \
        when the translator runs." tests)
  | .error refusal => Lean.throwError refusal.render

/-- Gives the tag and the commit of Mathlib that a manifest of Lake pins, from the text of the
manifest, where the manifest names Mathlib. -/
def mathlibOf? (manifest : String) : Option (String × String) := do
  let packages ← (Lean.Json.parse manifest).toOption.bind fun json ↦
    (json.getObjValAs? (Array Lean.Json) "packages").toOption
  let mathlib ← packages.find? fun package ↦
    (package.getObjValAs? String "name").toOption == some "mathlib"
  return (← (mathlib.getObjValAs? String "inputRev").toOption,
    ← (mathlib.getObjValAs? String "rev").toOption)

/-- Gives the register of the assumptions of the binding of Effect, given the tag and the commit of
Mathlib, with the model of an effect that the theory gives a counterpart, as its declaration applied
to its parameters, its value, and its comment joined into one paragraph, and every function that
the binding exports and whose constant the statement of no theorem that the binding exports names.
-/
def registerFileOf (mathlib : String × String) : Lean.MetaM String := do
  let environment ← Lean.getEnv
  let rules ← rulesOf
  let model ← match ← effectLabelOf? rules with
    | none => pure none
    | some name => do
      let some value := (environment.find? name).bind (·.value?) | pure none
      Lean.Meta.lambdaTelescope value fun binders body ↦ do
        -- The last paragraph of a documentation that names sources names them alone, so the
        -- comment leaves it out.
        let comment := (← Lean.findDocString? environment name).getD ""
        let comment := if (Lean.Source.addressesOf environment name).isEmpty then comment
          else "\n\n".intercalate (comment.trimAscii.copy.splitOn "\n\n").dropLast
        return some (" ".intercalate (name.toString :: (← binders.toList.mapM binderNameOf)),
          toString (← Lean.Meta.ppExpr body),
          " ".intercalate ((comment.trimAscii.copy.splitOn "\n").map (·.trimAscii.copy)))
  -- Every constant that the statement of a theorem that the binding exports names.
  let stated := (Falkara.ExportTypeScript.exportsOf environment).flatMap fun exported ↦
    match environment.find? exported.declaration with
    | some (.thmInfo theorem_) => theorem_.type.getUsedConstants.toList
    | _ => []
  return Effect.registerOf rules
    (fun primitive ↦ (Falkara.Translation.vectorsOf environment primitive).map (·.declaration))
    model ((← exportedFunctionsOf).filter (!stated.contains ·)) Lean.versionString mathlib

end Translator

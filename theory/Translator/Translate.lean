/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Translator.Translate.Conformance -- shake: keep
public import TypeScript.Syntax

import Lean.DocString
import Translator.Lean.Reify.Theorem
import Translator.Target.Effect.Module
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
  let specification ← reifyTheorem packageNamespace name (Target.unavailableOf Effect.rule)
  match Effect.lowerSpecification theory specification functions with
  | .ok statement => return statement
  | .error refusal => Lean.throwError refusal.render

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

/-- Gives every vector of a function of the theory of a package in the core, each named after the
last word of its declaration, with a comment that names the value it checks by the comment of its
declaration, and computing in the monad of the computations where its declaration is a computation,
a stream, or a resumption in the model of Effect, or fails with the reason where a vector has no
term or no value. -/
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


end Translator

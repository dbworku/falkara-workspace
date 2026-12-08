/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Translator.Lean.Coverage
import Translator.Translate
import TypeScript.Print
import TypeScript.Stage

/-!
# Main

The module defines the program {lit}`translator`, which writes the declarations of the theory of a
package that the binding exports by the command {lit}`export_typescript` into files of TypeScript,
a file for every module of the theory, as {module}`Translator.Translate` gives them. The program
takes the directory of the theory of the package, such as {lit}`Presentation` for
{lit}`Falkara/Presentation`, {lit}`Binding/Effect/Presentation`, and
{lit}`Translation/Vectors/Presentation`, and the directory of the source of the package, and writes
every file that the theory takes into the directory, such as {lit}`Coalgebra/MealyMachine.ts` for
{lit}`Falkara/Simulation/Coalgebra/MealyMachine.lean`, with the entry point {lit}`Entrypoint.ts`
and the files of tests. The program writes no path that holds a file by hand, which a file whose
first line is no header of a program of the theory is, and fails there, and it fails as well for
every file of the directory that the translator wrote and that the run writes no longer, such as
the file of a module deleted from the theory, and writes nothing, until a person deletes the file.

Given the word {lit}`rules` and the directories of the theories of packages, such as
{lit}`Presentation`, {lit}`Simulation`, and {lit}`Cli`, the program writes nothing and fails with a
reason for every rule of the translator that no expression that it reads of the theories, of their
binding, and of the records of the translation meets, and for every word of a vocabulary of the
core that no rule gives a constant, by {module}`Translator.Lean.Coverage`, so a rule and a word that
nothing uses fail the program, and for every refusal of the audit of {lit}`Translator.Target`: a
rule of Effect that assumes a statement no vector checks, and a function of the theories that the
binding exports and no vector checks.

Given the word {lit}`conformance` and a directory, such as {lit}`libraries/conformance`, the program
writes the conformance suite into the directory instead: the tests of every vector of the rules,
{lit}`Translation.test.ts`, and the register of the assumptions, {lit}`ASSUMPTIONS.md`, with the
versions of Lean, which the program runs on, and of Mathlib, which {lit}`lake-manifest.json` pins.
A vector names no module of a package, so the suite is written once, rather than into every
package, and runs against every version of Effect that a package allows.

The palette of the editor, the image of the checker, and the check of a design are the programs
{lit}`palette` and {lit}`design`, which the translator never links, so translating a package links
no elaborator of Lean.

## Implementation Notes

The program reads the files, calls the functions of {module}`Translator.Translate` and
{module}`Translator.Lean.Coverage`, which compute every file and every refusal, and writes what
they give. Every mode imports the modules of the theory and of its binding with their environment
extensions and runs their initializers, the writing of the files for the information of the
matchers that the body of a function takes its patterns apart by, and every mode for the instances
of the monads that a function in a monad is written at.

The rules of the translator lie in a module of their own, {lit}`Translation.Rules`, which no module
of the theory imports, so the program imports it beside the theory.
-/

/-- Evaluate a closed compiled declaration after verifying its type in the imported environment. -/
private unsafe def stageUnsafe (env : Lean.Environment) (decl : Lean.Name) :
    Except String Translator.TypeScript.Stage.Program :=
  env.evalConstCheck _ {} ``Translator.TypeScript.Stage.Program decl

@[implemented_by stageUnsafe]
private opaque stage (env : Lean.Environment) (decl : Lean.Name) :
    Except String Translator.TypeScript.Stage.Program

/-- Writes a file of TypeScript for every module of the theory of a package into the directory of
the source of the package, writes the conformance suite into a directory, or fails for every rule of
the translator that the theories of packages leave unread and for every refusal of the audit. -/
public def main (arguments : List String) : IO Unit := do
  if let ["staged", moduleName, declaration, path] := arguments then
    Lean.initSearchPath (← Lean.findSysroot)
    Translator.Lean.Source.enableInitializers
    let env ← Lean.importModules #[{ module := moduleName.toName }] {} (loadExts := true)
    let source ← IO.ofExcept (stage env declaration.toName >>= (·.build))
    IO.FS.writeFile path source.print
    return
  if let "rules" :: directories@(_ :: _) := arguments then
    Lean.initSearchPath (← Lean.findSysroot)
    let modules ← directories.flatMapM Translator.Lean.Source.modulesOf
    -- The rules, their vectors, and the equations of the instances and of the values lie in
    -- modules of their own, which the theory never imports.
    Translator.Lean.Source.enableInitializers
    let environment ← Lean.importModules
      ((modules ++ [`Translation.Rules, `Translation.Vectors, `Translation.Instances,
          `Translation.Values]).map ({ module := · })).toArray {}
      (loadExts := true)
    let refusals := Translator.Lean.coverageOf (Falkara.Translation.rulesOf environment)
      (Translator.Lean.readExpressionsOf environment) ++
        (← Translator.runIn environment Translator.auditOf)
    unless refusals.isEmpty do
      throw (IO.userError ("\n\n".intercalate (← refusals.mapM (·.render.toString))))
    return
  if let ["conformance", directory] := arguments then
    Lean.initSearchPath (← Lean.findSysroot)
    -- The rules and their vectors lie in modules of their own, which the theory never imports, and
    -- the binding finds the model among its exports. A vector reads the matchers of the patterns of
    -- its steps and the instances of its monads, which extensions of the environment hold.
    Translator.Lean.Source.enableInitializers
    let environment ← Lean.importModules
      ([`Binding, `Translation.Rules, `Translation.Vectors].map ({ module := · })).toArray {}
      (loadExts := true)
    let some mathlib := Translator.mathlibOf? (← IO.FS.readFile "lake-manifest.json")
      | throw (IO.userError (← (Translator.Refusal.render .noMathlib).toString))
    let directory := System.FilePath.mk directory
    -- The suite lies at the top of its directory, beside the files of its package.
    let held ← if ← directory.pathExists then do pure ((← directory.readDir).toList.map (·.path))
      else pure []
    Translator.writeOwnFiles "the translator" held
      [(directory / "Translation.test.ts", ← Translator.runIn environment Translator.vectorFileOf),
        (directory / "ASSUMPTIONS.md",
          ← Translator.runIn environment (Translator.registerFileOf mathlib))]
    return
  let [directoryOfTheory, directory] := arguments
    | throw (IO.userError (← (Translator.Refusal.render .arguments).toString))
  Lean.initSearchPath (← Lean.findSysroot)
  let modules ← Translator.Lean.Source.modulesOf directoryOfTheory
  -- The rules of the translator and the equations of the instances and of the values lie in
  -- modules of their own, which the theory never imports. The body of a function reads the
  -- matchers of its patterns, whose information an extension of the environment holds, so the
  -- program loads the extensions as it imports, which takes the initializers of the imported
  -- modules.
  Translator.Lean.Source.enableInitializers
  let environment ← Lean.importModules
    ((modules ++ [`Translation.Rules, `Translation.Instances, `Translation.Values]).map
      ({ module := · })).toArray {}
    (loadExts := true)
  let directory := System.FilePath.mk directory
  let entrypoint := directory / "Entrypoint.ts"
  let held ← if ← directory.pathExists then do pure (← directory.walkDir).toList else pure []
  let text ← if ← entrypoint.pathExists then do pure (some (← IO.FS.readFile entrypoint))
    else pure none
  let files ← Translator.runIn environment (Translator.packageFilesOf
    (Lean.Name.mkStr `Falkara directoryOfTheory)
    (modules.map (Translator.Lean.Source.moduleOf environment)) directory held text)
  Translator.writeOwnFiles "the translator" held files

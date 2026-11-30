/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Translator.Lean.Coverage
import Translator.Translate

/-!
# Main

The module defines the program `translator`, which writes the declarations of the theory of a
package that the binding exports by the command `export_typescript` into files of TypeScript, a
file for every module of the theory, as `Translator.Translate` gives them. The program takes the
directory of the theory of the package, such as `Presentation` for `Falkara/Presentation`,
`Binding/Effect/Presentation`, and `Translation/Vectors/Presentation`, and the directory of the
source of the package, and writes every file
that the theory takes into the directory, such as `Coalgebra/MealyMachine.ts` for
`Falkara/Simulation/Coalgebra/MealyMachine.lean`, with the entry point `Entrypoint.ts` and the files
of tests. The program writes no path that holds a file by hand, which a file whose first line is no
header of the translator is, and fails there.

Given the word `rules` and the directories of the theories of packages, such as `Presentation`,
`Simulation`, and `Cli`, the program writes nothing and fails with a reason for every rule of the
translator that no expression that it reads of the theories, of their binding, and of the records
of the translation meets, and for every word of a vocabulary of the core that no rule gives a
constant, by `Translator.Lean.Coverage`, so a rule and a word that nothing uses fail the program,
and for every refusal of the audit of `Translator.Target`: a rule of Effect that assumes a statement
no vector checks, and a function of the theories that the binding exports and no vector checks.

Given the word `conformance` and a directory, such as `libraries/conformance`, the program writes
the conformance suite into the directory instead: the tests of every vector of the rules,
`Translation.test.ts`, and the register of the assumptions, `ASSUMPTIONS.md`, with the versions of
Lean, which the program runs on, and of Mathlib, which `lake-manifest.json` pins. A vector names no
module of a package, so the suite is written once, rather than into every package, and runs against
every version of Effect that a package allows.

The palette of the editor, the image of the checker, and the check of a design are the programs
`palette` and `design`, which the translator never links, so translating a package links no
elaborator of Lean.

## Implementation Notes

The program reads the files, calls the functions of `Translator.Translate` and
`Translator.Lean.Coverage`, which compute every file and every refusal, and writes what they give.
Every mode imports the modules of the theory and of its binding with their environment extensions
and runs their initializers, the writing of the files for the information of the matchers that the
body of a function takes its patterns apart by, and every mode for the instances of the monads that
a function in a monad is written at.

The rules of the translator lie in a module of their own, `Translation.Rules`, which no module of
the theory imports, so the program imports it beside the theory.
-/

/-- Writes a text into the file at a path, with the directories of the path, where the path is free
or holds a file that the translator wrote, and fails otherwise, as the translator writes over no
file by hand. -/
def Translator.writeOwnFile (path : System.FilePath) (text : String) : IO Unit := do
  if ← path.pathExists then
    if Translator.isHandwritten (← IO.FS.readFile path) then
      throw (IO.userError (← (Translator.Refusal.handwrittenFile path.toString).render.toString))
  if let some parent := path.parent then IO.FS.createDirAll parent
  IO.FS.writeFile path text

/-- Writes a file of TypeScript for every module of the theory of a package into the directory of
the source of the package, writes the conformance suite into a directory, or fails for every rule of
the translator that the theories of packages leave unread and for every refusal of the audit. -/
public def main (arguments : List String) : IO Unit := do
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
    Translator.writeOwnFile (System.FilePath.mk directory / "Translation.test.ts")
      (← Translator.runIn environment Translator.vectorFileOf)
    Translator.writeOwnFile (System.FilePath.mk directory / "ASSUMPTIONS.md")
      (← Translator.runIn environment (Translator.registerFileOf mathlib))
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
  files.forM fun (path, text) ↦ Translator.writeOwnFile path text

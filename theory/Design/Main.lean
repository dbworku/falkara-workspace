/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Design.Check
import Design.Refusal
import Design.Schema
import Translator.Translate
import TypeScript.Print

/-!
# Main

The module defines the program `design`, which checks a design file of the editor, as
`Design.Check` gives the check. The program takes the directory of the theory of a package, such as
`Simulation`, a design file of the editor, such as `applications/editor/designs/Twice.design.json`,
or a diagram of signals, such as `applications/editor/designs/Accumulator.wiring.json`, and a
directory, and writes into the directory the diagnostics of the design, such as
`Twice.design.diagnostics.json`, and, where Lean accepts the design, its program, such as
`Twice.design.ts`, and the test of the program, such as `Twice.design.test.ts`, where a box of the
design is a stream. A refusal of the design is a value of its diagnostics, so the program exits with
`0` once it has written them, and fails only for other arguments or a file that it cannot read or
write.

Given the word `schemas` and the directory of the source of the editor, such as
`applications/editor/src`, the program writes instead the schemas of a design file and of its
diagnostics, `Design.theory.ts` and `Diagnostics.theory.ts`, which `Design.Schema` states, the forms
that the editor and Lean read and write.

## Implementation Notes

The program reads the design file and the modules of the theory, calls the functions of
`Design.Check` and `Design.Schema`, and writes what they give. A check imports the modules of the
theory and of its binding with their environment extensions and runs their initializers, which the
parser of the texts of the parameters takes the notations of the imported modules from, and the
program takes the interpreter of Lean for the elaboration of the texts. The primitives take the
labels of their structures from every module of the theory, and the rules of the translator lie in
a module of their own, which the theory never imports.
-/

/-- Checks a design file of the editor and writes its diagnostics and its program into a directory,
or writes the schemas of a design file and of its diagnostics into the source of the editor. -/
public def main (arguments : List String) : IO Unit := do
  if let ["schemas", directory] := arguments then
    [(Translator.Schema.design, ``Translator.Schema.design),
        (Translator.Schema.diagnostics, ``Translator.Schema.diagnostics)].forM
      fun (form, declaration) ↦
        IO.FS.writeFile (System.FilePath.mk directory / s!"{form.name}.theory.ts")
          (form.moduleOf declaration).print
    return
  let [directoryOfTheory, file, directory] := arguments
    | throw (IO.userError (← Translator.CheckRefusal.arguments.render.toString))
  let some (name, kind) := Translator.designFileOf? ((System.FilePath.mk file).fileName.getD "")
    | throw (IO.userError (← Translator.CheckRefusal.arguments.render.toString))
  Lean.initSearchPath (← Lean.findSysroot)
  Translator.Lean.Source.enableInitializers
  let modules ← Translator.Lean.Source.modulesOf directoryOfTheory
  let environment ← Lean.importModules
    ((modules ++ [`Translation.Rules]).map ({ module := · })).toArray {}
    (loadExts := true)
  let sources ← modules.mapM fun module ↦ do
    return (module, ← IO.FS.readFile (Lean.modToFilePath "." module "lean"))
  let files ← Translator.runIn environment (Translator.checkedFilesOf
    (Lean.Name.mkStr `Falkara directoryOfTheory) (Translator.packageOf directoryOfTheory) sources
    name kind (← IO.FS.readFile file))
  IO.FS.createDirAll directory
  files.forM fun (fileName, text) ↦ IO.FS.writeFile (System.FilePath.mk directory / fileName) text

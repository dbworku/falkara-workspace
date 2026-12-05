/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Design.Check
import Design.Program
import Design.Refusal
import Design.Schema
import Translator.Translate
import TypeScript.Print

/-!
# Main

The module defines the program {lit}`design`, which checks a design file of the editor, as
{module}`Design.Check` gives the check. The program takes the directory of the theory of a package,
such as {lit}`Simulation`, a design file of the editor, such as
{lit}`applications/editor/designs/Twice.design.json`, or a diagram of signals, such as
{lit}`applications/editor/designs/Accumulator.wiring.json`, and a directory, and writes into the
directory the diagnostics of the design, such as {lit}`Twice.design.diagnostics.json`, and, where
Lean accepts the design, its program, such as {lit}`Twice.design.ts`, and the test of the program,
such as {lit}`Twice.design.test.ts`, where a box of the design is a stream. A refusal of the design
is a value of its diagnostics, so the program exits with {lit}`0` once it has written them, and
fails only for other arguments, a file that it cannot read or write, a program or a test at a path
that holds a file by hand, a file whose first line is no header of a program of the theory, and a
program or a test of the design that it wrote and that the run writes no longer, such as the
program of a design that Lean now refuses, which fails the program until a person deletes the
file, while the diagnostics carry no header, as JSON holds no comment, and are written over
whatever their path holds. The schemas fail the same way.

Given the word {lit}`schemas` and the directory of the source of the editor, such as
{lit}`applications/editor/src`, the program writes instead the schemas of a design file, of its
diagnostics, and of a value of a parameter, {lit}`Design.theory.ts`, {lit}`Diagnostics.theory.ts`,
and {lit}`Value.theory.ts`, which {module}`Design.Schema` states, the forms that the editor and Lean
read and write.

## Implementation Notes

The program reads the design file and the modules of the theory, calls the functions of
{module}`Design.Check` and {module}`Design.Schema`, and writes what they give. A check imports the
modules of the theory and of its binding with their environment extensions and runs their
initializers, which the parser of the texts of the parameters takes the notations of the imported
modules from, and the program takes the interpreter of Lean for the elaboration of the texts. The
primitives take the labels of their structures from every module of the theory, and the rules of
the translator lie in a module of their own, which the theory never imports.
-/

/-- Checks a design file of the editor and writes its diagnostics and its program into a directory,
or writes the schemas of a design file, of its diagnostics, and of a value of a parameter into the
source of the editor. -/
public def main (arguments : List String) : IO Unit := do
  if let ["schemas", directory] := arguments then
    let directory := System.FilePath.mk directory
    let held ← if ← directory.pathExists then do pure ((← directory.readDir).toList.map (·.path))
      else pure []
    Translator.writeOwnFiles "the design program" held
      ([(Translator.Schema.design, ``Translator.Schema.design),
          (Translator.Schema.diagnostics, ``Translator.Schema.diagnostics),
          (Translator.Schema.value, ``Translator.Schema.value)].map
        fun (form, declaration) ↦
          (directory / s!"{form.name}.theory.ts", (form.moduleOf declaration).print))
    return
  let [directoryOfTheory, file, directory] := arguments
    | throw (IO.userError (← Translator.CheckRefusal.arguments.render.toString))
  let some (name, kind) := Translator.designFileOf? ((System.FilePath.mk file).fileName.getD "")
    | throw (IO.userError (← Translator.CheckRefusal.arguments.render.toString))
  Lean.initSearchPath (← Lean.findSysroot)
  Translator.Lean.Source.enableInitializers
  let modules ← Translator.Lean.Source.modulesOf directoryOfTheory
  let environment ← Lean.importModules
    -- The boxes of Falkara Workspace, which the operations of the palette name.
    ((modules ++ [`Translation.Rules, `Workspace]).map ({ module := · })).toArray {}
    (loadExts := true)
  let sources ← modules.mapM fun module ↦ do
    return (module, ← IO.FS.readFile (Lean.modToFilePath "." module "lean"))
  let files ← Translator.runIn environment (Translator.checkedFilesOf
    (Lean.Name.mkStr `Falkara directoryOfTheory) (Translator.Effect.packageNameOf directoryOfTheory)
    sources
    name kind (← IO.FS.readFile file))
  let directory := System.FilePath.mk directory
  -- The program and its test carry the header of the program, and the diagnostics, which are JSON,
  -- carry none, so they are written over whatever their path holds.
  let (programs, diagnostics) := files.partition (·.1.endsWith ".ts")
  -- The files of the design are those whose names open with its name and its kind.
  let held ← if ← directory.pathExists then do
      pure (((← directory.readDir).toList.filter (·.fileName.startsWith s!"{name}.{kind}.")).map
        (·.path))
    else pure []
  Translator.writeOwnFiles "the design program" held
    (programs.map fun (fileName, text) ↦ (directory / fileName, text))
  IO.FS.createDirAll directory
  diagnostics.forM fun (fileName, text) ↦ IO.FS.writeFile (directory / fileName) text

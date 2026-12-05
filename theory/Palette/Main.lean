/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

import Checker.Image
import LeanExport.Basic
import Palette.Theory
import Translator.Translate

/-!
# Main

The module defines the program {lit}`palette`, which writes what modules of the theory give the
editor and its checker, as {module}`Palette.Theory` gives it. The program takes the directory of the
theory of a package, such as {lit}`Simulation`, the file of the palette of the editor, such as
{lit}`applications/editor/src/Palette.theory.ts`, the file of the image of the checker, such as
{lit}`applications/checker/assets/Simulation.export`, and modules of the theory, such as
{lit}`Falkara.Simulation.Coalgebra.MealyMachine`. It writes the image into its file first, the
export of Lean of every leaf of the palettes of the modules, of the definitions of the grammar of
the wiring of machines, and of every constant that they name, proofs included, and then the palette
into its file: a primitive for every declaration of the modules that lowers into the primitives of
the palette, each with its definition as the file of its module writes it, beside the plumbing of a
diagram of signals and the identity of the image that the program wrote. The program writes no
palette over a file by hand, a file whose first line is no header of a program of the theory, and
fails for every file beside the palette that it wrote and that the run writes no longer, such as a
palette of an earlier name, until a person deletes it.

## Implementation Notes

The program reads the texts of the modules and the image that it writes, calls the functions of
{module}`Palette.Theory`, and writes what they give. It imports the modules of the theory and of its
binding with their environment extensions and runs their initializers, as a function in a monad
takes the instances of the monad, which an extension of the environment holds, and the rules of the
translator lie in a module of their own, which the theory never imports.

The palette takes the identity of the image that the program writes in the same run, so the palette
and the image that the checker holds always go together.
-/

/-- Writes the image of the checker and the palette of the editor that modules of the theory of a
package take into their files. -/
public def main (arguments : List String) : IO Unit := do
  let directoryOfTheory :: paletteFile :: imageFile :: moduleNames@(_ :: _) := arguments
    | throw (IO.userError (← Translator.PaletteRefusal.arguments.render.toString))
  Lean.initSearchPath (← Lean.findSysroot)
  let theory := Lean.Name.mkStr `Falkara directoryOfTheory
  Translator.Lean.Source.enableInitializers
  let environment ← Lean.importModules
    -- The boxes of Falkara Workspace, which the operations of the palette name.
    (((← Translator.Lean.Source.modulesOf directoryOfTheory) ++
        [`Translation.Rules, `Workspace]).map ({ module := · })).toArray {}
    (loadExts := true)
  let modules ← moduleNames.mapM fun moduleName ↦ do
    let module := moduleName.toName
    return (module, ← IO.FS.readFile (Lean.modToFilePath "." module "lean"))
  -- The image is the export of Lean of its constants and of every constant that they name.
  let (imageEnvironment, roots) ← Translator.runIn environment (Translator.imageOf theory modules)
  IO.FS.withFile imageFile .write fun handle ↦
    IO.withStdout (.ofHandle handle) (LeanExport.dumpEnv imageEnvironment roots)
  let paletteFile := System.FilePath.mk paletteFile
  let directory := paletteFile.parent.getD "."
  -- Every file beside the palette, by a path of the same form as the path of the palette.
  let held ← if ← directory.pathExists then do
      pure ((← directory.readDir).toList.map (paletteFile.withFileName ·.fileName))
    else pure []
  Translator.writeOwnFiles "the palette program" held
    [(paletteFile, ← Translator.runIn environment (Translator.paletteOf theory theory modules
      (Translator.Image.identityOf (← IO.FS.readBinFile imageFile))))]

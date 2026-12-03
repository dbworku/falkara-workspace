/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Lean.Meta.Basic
public import Palette.Primitive

import Checker.Image
import Lean.AddDecl
import Palette.Grammar
import Palette.Module
import Palette.Operation
import Translator.Translate
import TypeScript.Print

/-!
# Theory

The module defines what modules of the theory give the editor and its checker: the primitives of
the palette that a module takes, as the translator reads the module into the core at the identity
monad, each with the definition of its declaration as the file of the module writes it, the file of
TypeScript of the palette of the editor with the operations of the palette, such as
{lit}`applications/editor/src/Palette.theory.ts`, and the image of the checker, such as
{lit}`applications/checker/assets/Simulation.export`: the environment with the definitions
{lit}`Checker.Image.<field>`, each a field of the grammar of the wiring of machines,
{lit}`Checker.Image.Operation.<name>`, each an operation of the palette at the rational numbers,
and {lit}`Checker.Image.package`, and the constants that the image exports, every leaf of the
palettes of the modules and the definitions, which {lit}`LeanExport.dumpEnv` writes with every
constant that they name, their proofs included.

## Implementation Notes

Every function here computes a value of an environment and reads and writes no file, so a check
reaches it, and the program {lit}`palette` reads the texts of the modules and the image it writes,
calls the functions, and writes what they give.
-/

public section

namespace Translator

open Translator.Lean

/-- Gives the primitives of the palette that a module of the theory of a package takes, given the
namespaces of the theory and of the package and the text of the file of the module, whose lines give
the definition of every declaration at the ranges that Lean holds of it, or fails with the reason of
the first declaration without a primitive. -/
def modulePrimitivesOf (theory packageNamespace module : Lean.Name) (text : String) :
    Lean.MetaM (List Palette.Primitive) := do
  -- A design builds its systems in the identity monad.
  let core ← coreModuleOf packageNamespace module (identityAlone := true)
  let definitions ← (Lean.Source.moduleOf (← Lean.getEnv) module).declarations.filterMapM
    fun name ↦ return (← Lean.findDeclarationRanges? name).map fun ranges ↦
      (name, Lean.Source.definitionOf ranges text)
  match Palette.primitivesOf theory packageNamespace definitions core with
  | .ok primitives => return primitives
  | .error refusal => Lean.throwError refusal.render

/-- Gives the file of TypeScript that holds the palette of the editor that modules of the theory of
a package take, given the namespaces of the theory and of the package, the text of the file of every
module, and the identity of the image of the checker, or fails with the reason of the first
declaration without a primitive. -/
def paletteOf (theory packageNamespace : Lean.Name) (modules : List (Lean.Name × String))
    (image : String) : Lean.MetaM String := do
  let rules ← rulesOf
  -- The operations take the rational numbers and the booleans that the rules of the translator
  -- give.
  let typeOf := fun (former : Translator.Core.Former) ↦
    ((Falkara.Translation.constantsOf rules (.type former)).take 1).map (Lean.mkConst ·)
  return (Palette.moduleOf (modules.map (·.1)) image (← modules.flatMapM fun (module, text) ↦
      modulePrimitivesOf theory packageNamespace module text)
    (← ((typeOf .rational).zip (typeOf .boolean)).flatMapM fun (rational, boolean) ↦
      Palette.operations.mapM (·.primitiveOf rules rational boolean))).print

/-- Gives the environment with the definitions of the image of the checker, every field of the
grammar of the wiring of machines at the identity monad and the namespace of the boxes, and the
constants that the image is the export of: every leaf of the palettes of modules of the theory of a
package and the definitions, given the namespace of the theory and the text of every module, or
fails where the rules of the translator give no grammar. -/
def imageOf (theory : Lean.Name) (modules : List (Lean.Name × String)) :
    Lean.MetaM (Lean.Environment × List Lean.Name) := do
  let leaves := (← modules.flatMapM fun (module, text) ↦
    modulePrimitivesOf theory theory module text).filter (·.isLeaf)
  let some grammar ← Palette.grammarOf (← rulesOf) (theory ++ `MealyMachine.behavior)
    | Lean.throwError PaletteRefusal.noGrammar.render
  let definitions := grammar.entries.map (fun (field, value) ↦
      (Wiring.Grammar.imageName field, value)) ++
    (← Palette.operations.mapM fun operation ↦
      return (Wiring.operationImageName operation.name,
        ← operation.termOf grammar.rational grammar.boolean)) ++
    [(Image.packageName, Lean.mkStrLit theory.toString)]
  for (name, value) in definitions do
    Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx name [] (← Lean.Meta.inferType value) value
      .abbrev .safe [name]))
  return (← Lean.getEnv, leaves.map (·.declaration) ++ definitions.map (·.1))

end Translator

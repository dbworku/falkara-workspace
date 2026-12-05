/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Checker.Design.Derived
public import Lean.Meta.Basic
public import Palette.Primitive

import Binding.Effect.Rules
import Checker.Image
import Core.Json
import Lean.AddDecl
import Palette.Grammar
import Palette.Module
import Palette.Operations
import Translator.Lean.Body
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
{lit}`Checker.Image.Core.<name>`, each the JSON of the term of the core of the machine of an
operation, {lit}`Checker.Image.Reference.<field>`, each the JSON of the reference of the core to the
combinator of a field of the grammar, and {lit}`Checker.Image.package`, and the constants that the image exports, every leaf
of the palettes of the modules and the definitions, which {lit}`LeanExport.dumpEnv` writes with
every constant that they name, their proofs included.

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

/-- Gives the primitive of a derived form and the form, given the primitives that its diagram may
hold: an input port for every input of the diagram and an output port for every output, each by
the id of its box and of the type of the port of the diagram that it is wired to, or fails where an
input or an output is wired to no port of a primitive that the diagram may hold. -/
def derivedPrimitiveOf (known : List Palette.Primitive) (form : Design.Derived) :
    Lean.MetaM (Palette.Primitive × Design.Derived) := do
  -- The type of a port of the diagram, among the inputs or the outputs of the primitive of its box.
  let typeAt := fun (port : Design.Port) (isInput : Bool) ↦ do
    let some type := (form.design.boxes.find? (·.id == port.box)).bind fun box ↦
        (known.find? (·.name == box.primitive)).bind fun primitive ↦
          ((if isInput then primitive.inputs else primitive.outputs).find?
            (·.name == port.port)).map (·.type)
      | Lean.throwError m!"The derived form `{form.name}` wires its port to `{port.box}` \
          `{port.port}`, which no primitive gives."
    pure type
  let inputs ← form.inputs.mapM fun box ↦ do
    let some wire := form.design.wires.find? (·.from.box == box.id)
      | Lean.throwError m!"The input `{box.id}` of the derived form `{form.name}` feeds no box."
    return ({ name := box.id, type := ← typeAt wire.to true } : Palette.Port)
  let outputs ← form.outputs.mapM fun box ↦ do
    let some wire := form.design.wires.find? (·.to.box == box.id)
      | Lean.throwError m!"The output `{box.id}` of the derived form `{form.name}` takes no wire."
    return ({ name := box.id, type := ← typeAt wire.from false } : Palette.Port)
  let primitive : Palette.Primitive := {
    name := form.primitive
    declaration := Lean.Name.anonymous
    title := Palette.titleOf form.name
    description := form.description
    typeParameters := []
    inputs
    outputs
    parameters := []
    source := { lean := "", effect := "" } }
  return (primitive, form)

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
  let operations ← ((typeOf .rational).zip (typeOf .boolean)).flatMapM fun (rational, boolean) ↦
    do (← Palette.operations).mapM fun operation ↦ do
      let (primitive, operate) ← operation.primitiveOf rules rational boolean
      return (primitive, operation.category.word, operate)
  return (Palette.moduleOf (modules.map (·.1)) image (← modules.flatMapM fun (module, text) ↦
      modulePrimitivesOf theory packageNamespace module text) operations
    -- A form may hold the boxes of a form before it, so every form knows the primitives of those.
    (← Design.derivedForms.foldlM (fun derived form ↦ do
        let known := Palette.plumbing ++ operations.map (·.1) ++ derived.map (·.1)
        return derived ++ [← derivedPrimitiveOf known form])
      [])).print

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
  let context ← contextOf theory
  let operations ← (← Palette.operations).mapM fun operation ↦ do
    let term ← operation.termOf grammar.rational grammar.boolean
    -- The machine of the operation in the core, as the program `design` reads the box of an
    -- operation.
    let some (machine, _) := grammar.machineOf term (← Lean.Meta.inferType term)
      | Lean.throwError m!"`{operation.name}` gives no machine."
    let core ← match ← termOf context theory (Target.unavailableOf Effect.rule)
        (← Lean.Meta.inferType machine) machine with
      | (_, .ok core) => pure core
      | (_, .error refusal) => Lean.throwError refusal.render
    return [(Wiring.operationImageName operation.name, term),
      (Wiring.operationCoreName operation.name, Lean.mkStrLit (Lean.toJson core).compress)]
  -- The reference of every combinator, the declaration that its field applies after its binders,
  -- as the reading of the theory names it.
  let references ← Wiring.Grammar.combinators.mapM fun field ↦ do
    let rec bodyOf : Lean.Expr → Lean.Expr
      | .lam _ _ body _ => bodyOf body
      | expression => expression
    let some name := ((grammar.entries.lookup field).map (bodyOf · |>.getAppFn.constName?)).join
      | Lean.throwError m!"The field `{field}` of the grammar applies no declaration."
    let reference := Lean.Source.referenceOf (← Lean.getEnv) theory name
    return (Wiring.Grammar.referenceName field, Lean.mkStrLit (Lean.toJson reference).compress)
  let definitions := grammar.entries.map (fun (field, value) ↦
      (Wiring.Grammar.imageName field, value)) ++ operations.flatten ++ references ++
    [(Image.packageName, Lean.mkStrLit theory.toString)]
  for (name, value) in definitions do
    Lean.addDecl (.defnDecl (Lean.mkDefinitionValEx name [] (← Lean.Meta.inferType value) value
      .abbrev .safe [name]))
  return (← Lean.getEnv, leaves.map (·.declaration) ++ definitions.map (·.1))

end Translator

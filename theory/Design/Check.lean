/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Design.Elaborate

import Binding.Effect.Rules
import Design.Elaborate.Wiring
import Design.Program
import Palette.Operation
import Palette.Theory
import Translator.Translate
import TypeScript.Print

/-!
# Check

The module defines the check of a design file of the editor, such as
{lit}`applications/editor/designs/Twice.design.json`: it reads the design, elaborates the term of
every box with the primitives of the palettes of the modules of the theory, has the kernel of Lean
check every term, and gives the diagnostics of the design, such as
{lit}`Twice.design.diagnostics.json`, and, where Lean accepts the design, its program, such as
{lit}`Twice.design.ts`, which imports the package by its name, such as {lit}`@falkara/simulation`,
and the test of the program, such as {lit}`Twice.design.test.ts`, where a box of the design is a
stream. Given a diagram of signals instead, such as
{lit}`applications/editor/designs/Accumulator.wiring.json`, the check compiles the diagram into the
machine of its signals by {module}`Checker.Design.Wiring`, elaborates its leaves, inputs, and
delays, or takes the terms of their values, has the kernel of Lean check the machine, its state, its
inputs, and its outputs, and gives the same three files, such as
{lit}`Accumulator.wiring.diagnostics.json`, whose run the checker gives as well,
{lit}`Accumulator.wiring.ts`, and {lit}`Accumulator.wiring.test.ts`. A refusal of the design is a
value of its diagnostics, so the check gives the diagnostics whatever Lean refuses.

## Implementation Notes

Every function here computes a value of an environment and reads and writes no file, so a check
reaches it, and the program {lit}`design` reads the design file and the modules of the theory, calls
the functions, and writes what they give.
-/

public section

namespace Translator

/-- Gives the name and the kind of a design file by the name of the file, its name before the
extension of its kind and the kind, {lit}`design` for a design, {lit}`<Name>.design.json`, and
{lit}`wiring` for a diagram of signals, {lit}`<Name>.wiring.json`, or none where the name of the
file is of neither. -/
def designFileOf? (fileName : String) : Option (String × String) := do
  let extension ← ["design", "wiring"].find? fun extension ↦
    fileName.endsWith s!".{extension}.json" && fileName.length > s!".{extension}.json".length
  return (String.ofList (fileName.toList.take (fileName.length - s!".{extension}.json".length)),
    extension)

/-- Gives the name of the package of a theory by the directory of the theory, which the program of
a design imports it by, such as {lit}`@falkara/simulation` for {lit}`Simulation`. -/
def packageOf (directoryOfTheory : String) : String :=
  s!"@falkara/{"-".intercalate (Palette.wordsOf directoryOfTheory |>.map String.toLower)}"

/-- Gives the primitive of the palette of every name of a primitive, as a box of a design names it,
given the namespace of the theory and the text of every module of the theory, or the reason why the
module of its declaration has no palette: the primitives of the module that declares the
declaration of the name after the namespace of the theory, or the bundled structure that its prefix
names for the constructor of the structure, such as {lit}`MealyMachine` for
{lit}`MealyMachine.make`, and no primitive for a name of no declaration. -/
def designPrimitivesOf (theory : Lean.Name) (sources : List (Lean.Name × String))
    (names : List String) : Lean.MetaM (List (String × Except String Palette.Primitive)) := do
  let environment ← Lean.getEnv
  let moduleOf? := fun (name : String) ↦ do
    let declaration ← [theory ++ name.toName, (theory ++ name.toName).getPrefix].find?
      environment.contains
    let index ← environment.getModuleIdxFor? declaration
    environment.header.moduleNames[index.toNat]?
  let names := names.eraseDups
  let palettes : List (Lean.Name × Except String (List Palette.Primitive)) ←
    (names.filterMap moduleOf?).eraseDups.mapM fun module ↦ do
      let some text := sources.lookup module
        | return (module, .error s!"`{module}` has no source.")
      tryCatch (return (module, .ok (← modulePrimitivesOf theory theory module text)))
        fun error ↦ return (module, .error (← error.toMessageData.toString))
  -- An operation takes its primitive from the operations of the palette.
  let rules ← Lean.rulesOf
  let typeOf := fun (former : Translator.Core.Former) ↦
    ((Falkara.Translation.constantsOf rules (.type former)).take 1).map (Lean.mkConst ·)
  let operations ← ((typeOf .rational).zip (typeOf .boolean)).flatMapM
    fun (rational, boolean) ↦ Palette.operations.mapM fun operation ↦ do
      return (s!"Operation.{operation.name}",
        ← tryCatch (return Except.ok (← operation.primitiveOf rules rational boolean).1)
          fun error ↦ return .error (← error.toMessageData.toString))
  return names.filterMap fun name ↦ (operations.lookup name).map (name, ·) <|> do
    match ← palettes.lookup (← moduleOf? name) with
    | .ok primitives => return (name, Except.ok (← primitives.find? (·.name == name)))
    | .error reason => return (name, Except.error reason)

/-- Gives the JSON text of the diagnostics of what Lean makes of a design of a name, and its program
and the test of the program where Lean accepts the design, given the namespace of the theory, the
name of its package, and the extension of the name of its file, such as {lit}`design`, which the
test imports the program by. -/
def designFilesOf (theory : Lean.Name) (package extension name : String)
    (outcome : Lean.Design.Outcome) : Lean.MetaM (String × Option (String × Option String)) := do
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
      (effects.lookup box).map fun (binding, effect) ↦ (box, { lean, effect, binding })
    run := if refusals.isEmpty then outcome.run else none }
  let header := s!"Written by the design program from the design `{name}`, so every change by \
    hand is lost when the design program runs."
  if !refusals.isEmpty then return (diagnostics.render, none)
  match Effect.designModuleOf theory package header outcome.design with
  | .ok program =>
    return (diagnostics.render, some (program.print,
      if outcome.design.checks.isEmpty then none
      else some (Effect.designTestModuleOf header s!"./{name}.{extension}" outcome.design).print))
  | .error refusal =>
    return ({ diagnostics with refusals := [.untranslatable name (← refusal.render.toString)] }
      |>.render, none)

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
    let primitives ← designPrimitivesOf theory sources (design.boxes.map (·.primitive))
    designFilesOf theory package "design" name (← Lean.Design.elaborate (← contextOf theory) theory
      (Target.unavailableOf Effect.rule) primitives design)

/-- Gives the JSON text of the diagnostics of a diagram of signals of a name whose file holds a
text, and its program and the test of the program where Lean accepts the diagram, given the
namespace of the theory, the name of its package, and the text of every module of the theory. The
outputs of the diagram are the behavior of its machine, the primitive {lit}`MealyMachine.behavior`
of the palette, as a design names it. -/
def wiringOf (theory : Lean.Name) (package : String) (sources : List (Lean.Name × String))
    (name text : String) : Lean.MetaM (String × Option (String × Option String)) := do
  match Design.read name text with
  | .error refusal =>
    return ({ design := name, refusals := [refusal], types := [], terms := [] :
      Design.Diagnostics }.render, none)
  | .ok design =>
    let behaviorName := "MealyMachine.behavior"
    let primitives ← designPrimitivesOf theory sources
      (design.boxes.map (·.primitive) ++ [behaviorName])
    let behavior := match primitives.lookup behaviorName with
      | some (.ok primitive) => some primitive.declaration
      | _ => none
    designFilesOf theory package "wiring" name (← Lean.Design.Wiring.elaborate
      (← contextOf theory) theory (Target.unavailableOf Effect.rule) primitives behavior design)

/-- Gives every file that the check of a design file of a name and a kind gives, each by its name
and its text: the diagnostics, {lit}`<Name>.<kind>.diagnostics.json`, and, where Lean accepts the
design, its program, {lit}`<Name>.<kind>.ts`, and the test of the program,
{lit}`<Name>.<kind>.test.ts`, where a box is a stream, given the namespace of the theory, the name
of its package, the text of every module of the theory, and the text of the design file. -/
def checkedFilesOf (theory : Lean.Name) (package : String) (sources : List (Lean.Name × String))
    (name kind text : String) : Lean.MetaM (List (String × String)) := do
  let (diagnostics, program) ← if kind == "wiring" then wiringOf theory package sources name text
    else designOf theory package sources name text
  return (s!"{name}.{kind}.diagnostics.json", diagnostics) :: match program with
    | none => []
    | some (program, test) =>
      (s!"{name}.{kind}.ts", program) :: (test.map (s!"{name}.{kind}.test.ts", ·)).toList

end Translator

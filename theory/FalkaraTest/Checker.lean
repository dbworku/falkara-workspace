module

public import Lean.Environment
public meta import Lean.Environment

import Export

meta import Lean.CoreM
meta import Lean.ToExpr

/-!
# Checker

The module defines the check of the closure of the checker: every module that the program
{lit}`checker` initializes as it runs, every module that the library {module}`Export` imports along
its imports that are no {lit}`meta import`, lies under {lit}`Init`, {lit}`Std`, {lit}`Lean`,
{lit}`LeanExport`, or a library of the package that the program of a diagram takes, {lit}`Checker`,
{lit}`Core`, {lit}`TypeScript`, {lit}`Translation`, {lit}`Binding`, {lit}`Translator`,
{lit}`Palette`, {lit}`Design`, or {lit}`Export`, and none under the
elaborator, the parser, the printer, the server, or the linters of Lean, so the checker that runs
as WebAssembly links the kernel of Lean and no elaborator, and neither Mathlib nor any other
package.

## Implementation Notes

The check reads the imports that Lean records of every module in the header of the environment, as
{lit}`FalkaraTest/Layering` does. A {lit}`meta import`, such as that of {lit}`Mathlib.Init` for the
linters of Mathlib as the modules of the checker compile, runs at the compilation alone, and Lean
initializes it in no program, so the closure leaves it out.

The module imports the library {module}`Export` alone, the root of the program {lit}`checker`, as
its program and the translator each declare a {lit}`main`, and no module imports both.

The check compares the result with its expected value by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {lit}`linter.hashCommand` of Mathlib
refuses.
-/

public section

open Lean

/-- The prefixes of the modules that the checker may link. -/
def checkerLinks : List Name := [`Init, `Std, `Lean, `LeanExport, `Checker, `Core, `TypeScript,
  `Translation, `Binding, `Translator, `Palette, `Design, `Export]

/-- The prefixes of the modules of Lean that the checker never links: the elaborator, the parser,
the printer, the server, and the linters. -/
def checkerExcludes : List Name :=
  [`Lean.Elab, `Lean.Meta, `Lean.Parser, `Lean.PrettyPrinter, `Lean.Server, `Lean.Linter]

/-- Gives every module that a program of a root module initializes, the modules that it imports
along its imports that are no {lit}`meta import`, each once, a step of the fuel for every module. -/
def runtimeClosureOf (header : EnvironmentHeader) (root : Name) : List Name :=
  let importsOf := fun (module : Name) ↦
    (((header.moduleNames.zip header.moduleData).find? (·.1 == module)).map fun (_, data) ↦
      (data.imports.filter (!·.isMeta)).toList.map (·.module)).getD []
  let rec visit : Nat → List Name → List Name → List Name
    | 0, _, visited => visited
    | _ + 1, [], visited => visited
    | fuel + 1, module :: rest, visited =>
      if visited.contains module then visit fuel rest visited
      else visit fuel (importsOf module ++ rest) (module :: visited)
  visit 1000000 [root] []

/-- Gives every module of the closure of the checker that it may not link, as a sentence. -/
def checkerViolationsOf (header : EnvironmentHeader) : List String :=
  (runtimeClosureOf header `Export).filterMap fun module ↦
    if checkerLinks.any (·.isPrefixOf module) && !checkerExcludes.any (·.isPrefixOf module) then
      none
    else some s!"the checker links `{module}`"

/-- info: [] -/
#guard_msgs in
#eval show CoreM (List String) from return checkerViolationsOf (← getEnv).header

-- The closure follows the imports: it holds the program, the replay of the kernel, the parser of
-- the export, and the printer of TypeScript, and leaves out Mathlib, which the modules of the
-- checker import by `meta import`.
/-- info: (true, true, true, true, false) -/
#guard_msgs in
#eval show CoreM (Bool × Bool × Bool × Bool × Bool) from do
  let closure := runtimeClosureOf (← getEnv).header `Export
  return (closure.contains `Export.Main, closure.contains `Lean.Replay,
    closure.contains `LeanExport.Parse, closure.contains `TypeScript.Print,
    closure.any (`Mathlib).isPrefixOf)

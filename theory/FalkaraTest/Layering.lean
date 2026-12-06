module

public import Lean.Environment

import Binding
import Certificate
import Checker.Image
import Core
import Design.Check
import Design.Refusal
import Design.Schema
import Export.Program
import Falkara
import Palette.Theory
import Workspace
import Semantics
import Translation
import Translator
import TypeScript

/-!
# Layering

The module defines the checks of the layers of the core, the theory, the translation, the binding,
the syntax of TypeScript, the checker, the translator, the palette, the design, the export, the
semantics, and the certificate that the linter {option}`linter.directoryDependency` of Mathlib
leaves out. The linter forbids, as Lean compiles every module, the imports between layers that
{lit}`scripts/forbiddenDirs.json` lists, such as the mathematics of the systems, of the
colorimetry, and of the command line importing each other, the theory importing the translation or
the binding, the translation importing the binding, the syntax of TypeScript, or the translator,
the core or the syntax of TypeScript importing any other library of the package, the model and the
exports of the binding importing the syntax of TypeScript, the translator, the palette, or the
design importing a mathematical module or a list of the translation, the checker importing the
translator, the palette, or the design, the translator importing the checker, the palette, or the
design, the palette importing the design, the export importing a mathematical module, a list of the
translation, the reading of the theory, or a program, every other library importing the export, the
semantics importing the translation or any library above it, every other library importing the
semantics, the certificate importing the checker, the palette, the design, or the export, and every
other library importing the certificate. The checks here hold what the linter cannot state: every
module of {module}`Core`, {module}`Falkara`, {module}`Translation`, {module}`Binding`,
{module}`TypeScript`, {lit}`Checker`, {module}`Translator`, {lit}`Palette`, {lit}`Design`,
{lit}`Export`, {module}`Semantics`, and {module}`Certificate` lies in a layer, which its longest
prefix in the table of the layers names, so that the linter has an entry for it; a module imports
the whole of a module, its private declarations and proofs included, by {lit}`import all`, within
its own layer alone or along an edge that the table allows for it; and every import that the
restructuring of the layers has yet to remove, which the list of the linter leaves out on purpose,
is an exception with its reason, and an exception that no import needs any more fails the check, so
the list of the linter is tightened with every move and the checks measure the restructuring
itself.

## Implementation Notes

The checks read the imports that Lean records of every module in the header of the environment,
rather than the text of the files, so they see every import of every kind, {lit}`public`,
{lit}`meta`, and {lit}`all`, as the compiler resolves it. The root modules {module}`Core`,
{module}`Falkara`, {module}`Translation`, {module}`Binding`, {module}`TypeScript`, {lit}`Checker`,
{module}`Translator`, {lit}`Palette`, {lit}`Design`, {lit}`Export`, {module}`Semantics`, and
{module}`Certificate` import every module of their library and lie in no layer, so no module may
import them. The programs of the checker, the translator, the palette, and the design each declare
a {lit}`main`, which one environment holds once, so the checks import the translator by its root
module and every other library by the modules that its program imports, the checker by
{module}`Checker.Image` and {module}`Export.Program`, which {lit}`FalkaraTest/Checker` checks with
the rest of its closure, the palette by
{module}`Palette.Theory`, and the design by {module}`Design.Check`, {module}`Design.Refusal`, and
{module}`Design.Schema`, while the linter holds the imports of the programs {lit}`palette` and
{lit}`design` as Lean compiles them.

The linter of Mathlib relates prefixes of module names, and a module whose name extends the prefix
of another layer, such as the modules of {module}`Translator.Target` under the module itself, takes
the forbidden imports of both, so the list leaves out the imports that one of them may make, until
the layers take names of their own.

The check compares the result with its expected value by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of Mathlib
refuses.
-/

public section

open Lean

/-- The layers of the core, the theory, the notions and the boxes of Falkara Workspace, the
translation, the binding, the syntax of TypeScript, the checker, the translator, the palette, the
design, and the export, from the bottom up, and the semantics and the certificate beside them, each
by its name and the prefixes of the names of its modules. A module lies in the layer of its longest
prefix. -/
def layers : List (String × List Name) := [
  ("Core", [`Core]),
  ("Linter", [`Falkara.Linter]),
  ("Mathlib", [`Falkara.Mathlib]),
  ("Simulation", [`Falkara.Simulation]),
  ("Presentation", [`Falkara.Presentation]),
  ("Cli", [`Falkara.Cli]),
  ("Circuits", [`Falkara.Circuits]),
  ("Notion", [`Workspace.Notion]),
  ("Box", [`Workspace.Box]),
  ("Translation", [`Translation]),
  ("Binding", [`Binding]),
  ("TypeScript", [`TypeScript]),
  ("Checker", [`Checker]),
  ("Support", [`Translator.Refusal, `Translator.Path, `Translator.Fresh, `Translator.Target]),
  ("Reading", [`Translator.Lean]),
  ("Effect", [`Translator.Target.Effect]),
  ("LeanTarget", [`Translator.Target.Lean]),
  ("Program", [`Translator.Translate, `Translator.Main]),
  ("Palette", [`Palette]),
  ("Design", [`Design]),
  ("Export", [`Export]),
  ("Semantics", [`Semantics]),
  ("Certificate", [`Certificate])]

/-- The edges along which a layer may import the whole of a module of another layer, its proofs
included, each with its reason. -/
def wholeImports : List ((String × String) × String) := [
  (("Translation", "Presentation"), "The values of the translation take the equations of the \
    whites with their proofs, as a theorem imported without its proof is an axiom, which the \
    command `translation_value` refuses."),
  (("Certificate", "Effect"), "The certificate proves a theorem of the lowering of a term, which \
    unfolds its definition."),
  (("Certificate", "Binding"), "The certificate proves the assumptions of the rules whose \
    templates are operators or literals, which unfolds the rules."),
  (("Certificate", "TypeScript"), "The certificate proves the assumptions of the rules whose \
    templates are operators or literals, which unfolds the instantiation of a template.")]

/-- The imports that the layers forbid and the restructuring of the layers has yet to remove, which
the list of the linter leaves out, each as an edge between two layers with its reason. -/
def exceptions : List ((String × String) × String) := []

/-- Gives every module of the core, the theory, the translation, the binding, the syntax of
TypeScript, the checker, the translator, the palette, the design, the export, the semantics, or the
certificate in no layer, every import of the whole of a module across layers along no edge of the
table, and every exception that no import needs, each as a sentence. -/
def violationsOf (header : EnvironmentHeader) : List String :=
  let roots := [`Core, `Falkara, `Workspace, `Translation, `Binding, `TypeScript, `Checker,
    `Translator, `Palette, `Design, `Export, `Semantics, `Certificate]
  let ours := fun (module : Name) ↦ roots.any (·.isPrefixOf module)
  -- The root modules import every module of their library and lie in no layer.
  let layerOf? := fun (module : Name) ↦ if roots.contains module then none else
    ((layers.flatMap fun (layer, prefixes) ↦ prefixes.map (layer, ·)).filter
        (·.2.isPrefixOf module)).foldl (fun (best : Option (String × Name)) candidate ↦
      match best with
      | some (_, longest) =>
        if candidate.2.getNumParts > longest.getNumParts then some candidate else best
      | none => some candidate) none |>.map (·.1)
  let edges := ((header.moduleNames.zip header.moduleData).toList.filter fun (module, _) ↦
      ours module && !roots.contains module).flatMap fun (module, data) ↦
    (data.imports.toList.filter (ours ·.module)).map (module, ·)
  let layered := edges.map fun (module, imported) ↦
    (module, imported, layerOf? module, layerOf? imported.module)
  let forbidden := layered.filterMap fun
    | (module, imported, some layer, some importedLayer) =>
      if imported.importAll && layer != importedLayer &&
          (wholeImports.lookup (layer, importedLayer)).isNone then
        some s!"`{module}` ({layer}) imports all of `{imported.module}` ({importedLayer})"
      else none
    | (module, _, none, _) => some s!"`{module}` lies in no layer"
    | (module, imported, some _, none) =>
      some s!"`{module}` imports `{imported.module}`, which lies in no layer"
  let stale := exceptions.filterMap fun ((layer, importedLayer), _) ↦
    if layered.any fun (_, _, from?, to?) ↦ from? == some layer && to? == some importedLayer
    then none else some s!"the exception {layer} → {importedLayer} is needed no more"
  forbidden.eraseDups ++ stale

/-- info: [] -/
#guard_msgs in
#eval show CoreM (List String) from return violationsOf (← getEnv).header

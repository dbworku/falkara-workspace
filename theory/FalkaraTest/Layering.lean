module

public import Lean.Environment

import Binding
import Checker.Image
import Citation
import Core
import Falkara
import Translator
import TypeScript

/-!
# Layering

The module defines the checks of the layers of the citations, the core, the theory, the binding,
the syntax of TypeScript, the checker, and the translator that the linter
`linter.directoryDependency` of
Mathlib leaves out. The linter forbids, as Lean compiles every module, the imports between layers
that `scripts/forbiddenDirs.json` lists, such as the mathematics of the systems, of the
colorimetry, and of the command line importing each other, the theory importing the binding, the
core or the syntax of TypeScript importing any other library of the package, or the translator
importing a mathematical module. The checks here hold what the linter cannot state: every module of
`Citation`, `Core`, `Falkara`, `Binding`, `TypeScript`, `Checker`, and `Translator` lies in a
layer, which its
longest prefix in the table of the layers names, so that the linter has an entry for it; a module
imports the whole of a
module, its private declarations and proofs included, by `import all`, within its own layer alone
or along an edge that the table allows for it; and every import that the restructuring of the
layers has yet to remove, which the list of the linter leaves out on purpose, is an exception with
its reason, and an exception that no import needs any more fails the check, so the list of the
linter is tightened with every move and the checks measure the restructuring itself.

## Implementation Notes

The checks read the imports that Lean records of every module in the header of the environment,
rather than the text of the files, so they see every import of every kind, `public`, `meta`, and
`all`, as the compiler resolves it. The root modules `Citation`, `Core`, `Falkara`, `Binding`,
`TypeScript`, `Checker`, and `Translator` import every module of their library and lie in no
layer, so no module may import them. The checks import the checker by `Checker.Image`, as the
program of the checker and that of the translator each declare a `main`, and the program of the
checker imports `Checker.Image` alone, which `FalkaraTest/Checker` checks with the rest of its
closure.

The linter of Mathlib relates prefixes of module names, and a module whose name extends the prefix
of another layer, such as `Translator.Lean.Design` under `Translator.Lean` or the modules of
`Translator.Target` under the module itself, takes the forbidden imports of both, so the list
leaves out the imports that one of them may make, until the layers take names of their own.

The check compares the result with its expected value by `#guard_msgs` on `#eval`, as `#guard`
emits no message on success, which the linter `linter.hashCommand` of Mathlib refuses.
-/

public section

open Lean

/-- The layers of the citations, the core, the theory, the binding, the syntax of TypeScript, and
the translator, from the bottom up, each by its name and the prefixes of the names of its modules. A
module lies in the layer of its longest prefix. -/
def layers : List (String × List Name) := [
  ("Citation", [`Citation]),
  ("Core", [`Core]),
  ("References", [`Falkara.References]),
  ("Mathlib", [`Falkara.Mathlib]),
  ("Simulation", [`Falkara.Simulation]),
  ("Presentation", [`Falkara.Presentation]),
  ("Cli", [`Falkara.Cli]),
  ("Translation", [`Falkara.Translation, `Falkara.TranslationRule]),
  ("Binding", [`Binding]),
  ("TypeScript", [`TypeScript]),
  ("Checker", [`Checker]),
  ("Support", [`Translator.Refusal, `Translator.Path, `Translator.Target, `Translator.Core]),
  ("Reading", [`Translator.Lean]),
  ("Effect", [`Translator.Target.Effect]),
  ("LeanTarget", [`Translator.Target.Lean]),
  ("Design", [`Translator.Lean.Design, `Translator.Target.Palette]),
  ("Program", [`Translator.Main])]

/-- The edges along which a layer may import the whole of a module of another layer, its proofs
included, each with its reason. -/
def wholeImports : List ((String × String) × String) := [
  (("Translation", "Presentation"), "The values of the translation take the equations of the \
    whites with their proofs, as a theorem imported without its proof is an axiom, which the \
    command `translation_value` refuses.")]

/-- The imports that the layers forbid and the restructuring of the layers has yet to remove, which
the list of the linter leaves out, each as an edge between two layers with its reason. -/
def exceptions : List ((String × String) × String) := []

/-- Gives every module of the citations, the core, the theory, the binding, the syntax of
TypeScript, or the translator in no layer, every import of the whole of a module across layers along
no edge of the table, and every exception that no import needs, each as a sentence. -/
def violationsOf (header : EnvironmentHeader) : List String :=
  let roots := [`Citation, `Core, `Falkara, `Binding, `TypeScript, `Checker, `Translator]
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

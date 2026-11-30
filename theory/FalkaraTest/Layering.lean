module

public import Lean.Environment

import Falkara
import Translator

/-!
# Layering

The module defines the check of the direction of the imports of the theory and the translator: every
module of `Falkara` and of `Translator` lies in a layer, which its longest prefix in the table of
the layers names, and imports modules of its own layer and of the layers that the table allows it,
and no other, and imports the whole of a module, its private declarations and proofs included, by
`import all`, within its own layer alone or along an edge that the table allows for it. The
mathematics of the systems, of the colorimetry, and of the command line never import each other,
and the translator never imports a mathematical module, as it reads the theory when it runs. An
import that the table forbids but the restructuring of the layers has yet to remove is an
exception of the table, with its reason, and an exception that no import needs any more fails the
check as well, so the list of the exceptions shrinks with every move and the check measures the
restructuring itself.

## Implementation Notes

The check reads the imports that Lean records of every module in the header of the environment,
rather than the text of the files, so it sees every import of every kind, `public`, `meta`, and
`all`, as the compiler resolves it. The root modules `Falkara` and `Translator` import every module
of their library and lie in no layer, so no module may import them.

The table lies in this module rather than in a library of the theory, as nothing but the check reads
it, and it replaces every sentence of the form "X never imports Y" of the documentation, which a
reader could only trust.

The check compares the result with its expected value by `#guard_msgs` on `#eval`, as `#guard`
emits no message on success, which the linter `linter.hashCommand` of Mathlib refuses.
-/

public section

open Lean

/-- The layers of the theory and the translator, from the bottom up, each by its name and the
prefixes of the names of its modules. A module lies in the layer of its longest prefix. -/
def layers : List (String × List Name) := [
  ("Citation", [`Falkara.Citation, `Falkara.Counterpart]),
  ("References", [`Falkara.References]),
  ("Simulation", [`Falkara.Simulation]),
  ("Presentation", [`Falkara.Presentation]),
  ("Cli", [`Falkara.Cli]),
  ("Export", [`Falkara.ExportTypeScript]),
  ("Translation", [`Falkara.Translation, `Falkara.TranslationRule]),
  ("Core", [`Translator.Core]),
  ("TypeScript", [`Translator.Target.TypeScript]),
  ("Support", [`Translator.Refusal, `Translator.Path, `Translator.Target]),
  ("Reading", [`Translator.Lean]),
  ("Effect", [`Translator.Target.Effect]),
  ("LeanTarget", [`Translator.Target.Lean]),
  ("Design", [`Translator.Design, `Translator.Lean.Design, `Translator.Target.Palette]),
  ("Program", [`Translator.Main])]

/-- The layers that every layer may import beside its own. -/
def allowed : List (String × List String) := [
  ("Citation", []),
  ("References", ["Citation"]),
  ("Simulation", ["Citation", "References"]),
  ("Presentation", ["Citation", "References"]),
  ("Cli", ["Citation", "References"]),
  ("Export", []),
  ("Translation", ["Citation", "References", "Simulation", "Presentation", "Cli", "Core"]),
  ("Core", []),
  ("TypeScript", []),
  ("Support", ["Citation", "Export", "Translation", "Core", "TypeScript"]),
  ("Reading", ["Citation", "Export", "Translation", "Core", "Support"]),
  ("Effect", ["Export", "Core", "TypeScript", "Support"]),
  ("LeanTarget", ["Translation", "Core", "Support"]),
  ("Design", ["Citation", "Export", "Translation", "Core", "TypeScript", "Support", "Reading",
    "Effect", "LeanTarget"]),
  ("Program", ["Citation", "Export", "Translation", "Core", "TypeScript", "Support", "Reading",
    "Effect", "LeanTarget", "Design"])]

/-- The edges along which a layer may import the whole of a module of another layer, its proofs
included, each with its reason. -/
def wholeImports : List ((String × String) × String) := [
  (("Translation", "Presentation"), "The values of the translation take the equations of the \
    whites with their proofs, as a theorem imported without its proof is an axiom, which the \
    command `translation_value` refuses.")]

/-- The imports that the table forbids and the restructuring of the layers has yet to remove, each
as an edge between two layers with its reason. -/
def exceptions : List ((String × String) × String) := [
  (("Citation", "Export"), "The attribute `counterpart` carries the names and the comments of \
    TypeScript beside the citation, until the attribute is split and the theory names no target."),
  (("Core", "Translation"), "The core names the primitives and the formers that the vocabulary \
    of the translation declares, until the vocabulary moves into the core.")]

/-- Gives every import of a module of the theory or the translator that the table forbids, every
module in no layer, and every exception that no import needs, each as a sentence. -/
def violationsOf (header : EnvironmentHeader) : List String :=
  let ours := fun (module : Name) ↦ (`Falkara).isPrefixOf module || (`Translator).isPrefixOf module
  let layerOf? := fun (module : Name) ↦
    ((layers.flatMap fun (layer, prefixes) ↦ prefixes.map (layer, ·)).filter
        (·.2.isPrefixOf module)).foldl (fun (best : Option (String × Name)) candidate ↦
      match best with
      | some (_, longest) =>
        if candidate.2.getNumParts > longest.getNumParts then some candidate else best
      | none => some candidate) none |>.map (·.1)
  -- The root modules import every module of their library and lie in no layer.
  let edges := ((header.moduleNames.zip header.moduleData).toList.filter fun (module, _) ↦
      ours module && ![`Falkara, `Translator].contains module).flatMap fun (module, data) ↦
    (data.imports.toList.filter (ours ·.module)).map (module, ·)
  let layered := edges.map fun (module, imported) ↦
    (module, imported, layerOf? module, layerOf? imported.module)
  let forbidden := layered.filterMap fun
    | (module, imported, some layer, some importedLayer) =>
      if layer == importedLayer ||
          ((allowed.lookup layer).getD []).contains importedLayer ||
          (exceptions.lookup (layer, importedLayer)).isSome then
        if imported.importAll && layer != importedLayer &&
            (wholeImports.lookup (layer, importedLayer)).isNone then
          some s!"`{module}` ({layer}) imports all of `{imported.module}` ({importedLayer})"
        else none
      else some s!"`{module}` ({layer}) imports `{imported.module}` ({importedLayer})"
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

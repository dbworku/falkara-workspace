/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Core.Declaration
public import Lean.CoreM
public import Translator.Refusal

import Lean.Elab.DocString.Builtin

/-!
# Source

The module defines what the records of the theory and of the binding give a module: the
declarations and the theorems that the command {lit}`export_typescript` exports, in the order of
their lines, the reference to a declaration with the words of its name, the name that a field takes
in a target, and the documentation that the command gives a declaration, a field, or a function that
a target derives from a declaration, with the address of every source that the last paragraph of
the documentation of the declaration names. The module defines as well the text of the definition
of a declaration as the file of its module writes it, from the ranges that Lean holds of the
declaration, the modules of the theory of a package and of its binding, by their files, and the
initializers of the imported modules, which every program of the translator, the palette, and the
design runs before it imports the theory.

## Implementation Notes

A comment wraps at 100 columns as the theory writes it, and its lines join into one paragraph, as
Markdown reads them.

The documentation of a declaration of the theory names its sources in its last paragraph, as the
linter {lit}`sourced` of the theory requires: a citation that lies in a link takes the address of
the link, the page of its item, every other citation the address of its work that Lean renders it
with in Markdown followed by its label, as the address leads to the work alone, and a declaration
that the role {lit}`name` names takes its page in the documentation of Mathlib. The role
{lit}`cite` of Mathlib declares its citations at the phase of metaprograms, where a program never
reads them, so the module tells a citation by the name of its type alone and takes the address of
its work from the renderer of Markdown that the theory registers for it, and a program records the
addresses before it reads the theory, as Lean renders Markdown in a computation of its core.

The words of a name are told apart from the theory alone, the words of the name of a declaration
after the namespace of its package and the name of its module, so every target joins the same
words by its own conventions, and a declaration that takes the name of its module, such as the
structure {lit}`StreamCoalgebra` in the module {lit}`StreamCoalgebra`, keeps its name, as
{lit}`Option.Option` of Effect does.

A declaration lies in the module of the theory that declares it, and a declaration that a module of
the binding declares, such as the model of Effect, in the module of the binding that exports it, as
the binding states the model itself and places it in a package by the module that exports it, such
as {lit}`Binding.Effect.Simulation.Functor.EffectFunctor` for the effect functor.

The initializers are enabled by the one {lit}`unsafe` declaration of the theory, which
{lit}`opaque` implements, as Lean runs the initializers of the modules that a program imports only
where the program enables them.
-/

public section

namespace Translator.Lean.Source

open Falkara

/-- The declarations and the theorems of a module of the theory or of the binding that the command
{lit}`export_typescript` exports, each in the order of their lines. -/
structure Module where
  /-- The module of the theory or of the binding. -/
  module : Lean.Name
  /-- The declarations of the module, which are no theorems. -/
  declarations : List Lean.Name
  /-- The theorems of the module. -/
  theorems : List Lean.Name
  deriving Repr, DecidableEq

/-- Gives the module whose file writes a declaration in a target: the imported module of the theory
that declares it, the imported module that exports it where a module of the binding declares it, or
the module being written where the declaration lies in no imported module. -/
def declaringModuleOf (environment : Lean.Environment) (name : Lean.Name) : Lean.Name :=
  match (environment.getModuleIdxFor? name).bind fun index ↦
      environment.header.moduleNames[index.toNat]? with
  | some module =>
    if (`Binding).isPrefixOf module then
      (ExportTypeScript.exportingModuleOf? environment name).getD module
    else module
  | none => environment.mainModule

/-- Gives what the records of the theory and of the binding give an imported module, its
declarations and its theorems that the command {lit}`export_typescript` exports, each in the order
of their lines. -/
def moduleOf (environment : Lean.Environment) (module : Lean.Name) : Module :=
  let marked := (ExportTypeScript.exportsOf environment).filterMap fun declared ↦
    if (environment.getModuleIdxFor? declared.declaration).isSome &&
        declaringModuleOf environment declared.declaration == module then
      some declared.declaration
    else none
  let ordered := (marked.map fun name ↦
      (name, ((Lean.declRangeExt.find? environment name).map (·.range.pos.line)).getD 0)).mergeSort
    fun first second ↦ first.snd ≤ second.snd
  let isTheorem := fun (name : Lean.Name) ↦ environment.find? name matches some (.thmInfo _)
  {
    module
    declarations := (ordered.filter (!isTheorem ·.1)).map Prod.fst
    theorems := (ordered.filter (isTheorem ·.1)).map Prod.fst }

/-- Gives the words of the name of a declaration after the namespace of its package. -/
def wordsOf (packageNamespace name : Lean.Name) : List String :=
  (name.replacePrefix packageNamespace .anonymous).components.map (·.toString)

/-- Gives the words of the name of a declaration after the namespace of its package and the name of
its module, such as {lit}`behavior` for {lit}`StreamCoalgebra.behavior` in the module
{lit}`StreamCoalgebra`, and none where the declaration takes the name of its module, such as
{lit}`StreamCoalgebra` itself. -/
def localWordsOf (packageNamespace module name : Lean.Name) : List String :=
  match wordsOf packageNamespace name, module with
  | first :: rest, .str _ last => if first.toLower == last.toLower then rest else first :: rest
  | words, _ => words

/-- Gives the reference to a declaration of the theory, with the words of its name after the name
of its module, or the words of the name of the module where the declaration takes it. -/
def referenceOf (environment : Lean.Environment) (packageNamespace name : Lean.Name) :
    Core.Reference :=
  let module := declaringModuleOf environment name
  let localWords := localWordsOf packageNamespace module name
  {
    declaration := name
    module
    words := if localWords.isEmpty then wordsOf packageNamespace name else localWords
    takesModuleName := localWords.isEmpty }

/-- Gives the name that a field of a structure takes in a target, as the clause of the command
{lit}`export_typescript` of the declaration that labels the structure names it or else as the
structure names it. -/
def fieldNameOf (environment : Lean.Environment) (structureName field : Lean.Name) : String :=
  ((ExportTypeScript.fieldClauseOf? environment structureName field).map (·.name)).getD
    field.toString

/-- Gives the text of an inline of a documentation, as a reader reads it, a break of a line as a
space. -/
partial def textOf : Lean.Doc.Inline Lean.ElabInline → String
  | .text text | .code text => text
  | .linebreak _ => " "
  | .other _ content | .emph content | .bold content | .link content _ | .concat content =>
    String.join (content.toList.map textOf)
  | _ => ""

/-- Tells whether an inline of a documentation is a citation of the role {lit}`cite` of Mathlib, by
the name of its type alone, as the role declares the type at the phase of metaprograms. -/
def isCitation : Lean.Doc.Inline Lean.ElabInline → Bool
  | .other (.custom value) _ => value.typeName == `Mathlib.VersoRoles.Citation
  | _ => false

/-- Gives the address of the link that Lean renders a citation as in Markdown, the address after
the last {lit}`](` of the rendering, where the rendering ends in a link. -/
def linkedAddressOf? (markdown : String) : Option String :=
  match (markdown.splitOn "](").getLast? with
  | some last => if markdown.contains '(' && last.endsWith ")" then
      some (last.dropEnd 1).copy else none
  | none => none

/-- Gives the addresses of the sources that an inline of a documentation names: the page of the
item of a citation that lies in a link, the address that Lean renders every other citation with in
Markdown, followed by the label of the citation, and the page of a declaration that the role
{lit}`name` names in the documentation of Mathlib. -/
partial def addressesOfInline : Lean.Doc.Inline Lean.ElabInline → Lean.CoreM (List String)
  | .link content url => return if content.any isCitation then [url] else []
  | inline@(.other (.custom value) content) => do
    if isCitation inline then
      let markdown ← Lean.Doc.MarkdownM.run' (Lean.Doc.ToMarkdown.toMarkdown inline)
      return ((linkedAddressOf? markdown).map
        (s!"{·} {String.join (content.toList.map textOf)}")).toList
    return match value.get? Lean.Doc.Data.Const with
      | some constant =>
        [s!"https://leanprover-community.github.io/mathlib4_docs/find/#doc/{constant.name}"]
      | none => []
  | .emph content | .bold content | .concat content =>
    return (← content.toList.mapM addressesOfInline).flatten
  | _ => return []

/-- Gives the addresses of the sources that the last paragraph of the documentation of a declaration
names, each once, and none where the declaration has no documentation of Verso. -/
def renderedAddressesOf (name : Lean.Name) : Lean.CoreM (List String) := do
  match Lean.versoDocStringExt.find? (level := .server) (← Lean.getEnv) name with
  | some documentation =>
    match documentation.text.back? with
    | some (.para content) => return (← content.toList.mapM addressesOfInline).flatten.eraseDups
    | _ => return []
  | none => return []

/-- The addresses of the sources that the documentation of every declaration that the binding
exports, of the structure that it labels, and of their fields names, by the name of what the
documentation documents, which a program records before it reads the theory. -/
initialize addressesExtension : Lean.EnvExtension (Lean.NameMap (List String)) ←
  Lean.registerEnvExtension (pure {})

/-- Records the addresses of the sources that the documentation of every declaration that the
binding exports, of the structure that it labels, and of their fields names, as Lean renders the
documentation in Markdown. -/
def recordAddresses : Lean.CoreM Unit := do
  let environment ← Lean.getEnv
  let labelled := (ExportTypeScript.exportsOf environment).flatMap fun declared ↦
    match (environment.find? declared.declaration).bind (·.value?) with
    | some (.const name _) => [declared.declaration, name]
    | _ => [declared.declaration]
  let documented := labelled ++ labelled.flatMap fun structureName ↦
    if Lean.isStructure environment structureName then
      (Lean.getStructureFieldsFlattened environment structureName).toList.map (structureName ++ ·)
    else []
  let addresses ← documented.foldlM (init := {}) fun recorded name ↦ do
    return match ← renderedAddressesOf name with
      | [] => recorded
      | addresses => recorded.insert name addresses
  Lean.modifyEnv (addressesExtension.setState · addresses (log := .unlogged))

/-- Gives the addresses of the sources that the documentation of a declaration names, as a program
records them, and none where it records none. -/
def addressesOf (environment : Lean.Environment) (name : Lean.Name) : List String :=
  ((addressesExtension.getState environment).find? name).getD []

/-- Gives the documentation of a declaration in Markdown as Lean renders it, without its last
paragraph where the paragraph names the sources of the declaration, as the paragraph names them
alone, and none where the declaration has no documentation of Verso. -/
def textWithoutSourcesOf? (name : Lean.Name) : Lean.CoreM (Option String) := do
  let some documentation := Lean.versoDocStringExt.find? (level := .server) (← Lean.getEnv) name
    | return none
  let named := !(← renderedAddressesOf name).isEmpty
  let text := if named then documentation.text.pop else documentation.text
  return some (← Lean.Doc.MarkdownM.run'
    (Lean.Doc.ToMarkdown.toMarkdown { documentation with text }))

/-- Gives the documentation of a text, its lines joined into one paragraph, with the address of
every source that the documentation of a declaration names, each once. -/
def documentationOf (environment : Lean.Environment) (text : String) (source : Option Lean.Name) :
    Core.Documentation := {
  text := " ".intercalate ((text.trimAscii.copy.splitOn "\n").map (·.trimAscii.copy))
  addresses := (source.map (addressesOf environment)).getD [] }

/-- Gives the documentation of a declaration, the comment that the command
{lit}`export_typescript` gives, with the address of every source that the declaration names, or
refuses where the command gives none. -/
def commentOf (environment : Lean.Environment) (name : Lean.Name) :
    Except Refusal Core.Documentation := do
  let some comment := ExportTypeScript.commentOf? environment name | throw (.noComment name)
  return documentationOf environment comment name

/-- Gives the documentation of a field of a structure, the comment that the clause of the command
{lit}`export_typescript` of the declaration that labels the structure gives, with the address of
every source that the field names, or refuses where no clause gives one. -/
def fieldCommentOf (environment : Lean.Environment) (structureName field : Lean.Name) :
    Except Refusal Core.Documentation := do
  let some comment :=
      (ExportTypeScript.fieldClauseOf? environment structureName field).bind (·.comment)
    | throw (.noFieldComment structureName field)
  return documentationOf environment comment (structureName ++ field)

/-- Gives the documentation of the function of a role that a target derives from a declaration,
such as its constructor, the comment that the command {lit}`export_typescript` gives under the
role, with the address of every source that the declaration names, or refuses where the command
gives none. -/
def derivedCommentOf (environment : Lean.Environment) (name : Lean.Name)
    (role : ExportTypeScript.Derived) : Except Refusal Core.Documentation := do
  let some comment := ExportTypeScript.derivedCommentOf? environment name role
    | throw (.noDerivedComment name role)
  return documentationOf environment comment name

/-- Gives the text of the definition of a declaration as the file of its module writes it, from the
start of the line that names the declaration to the end of the declaration, so that the
documentation comment and the attributes above that line stay out, given the ranges that Lean holds
of the declaration and the text of the file. -/
def definitionOf (ranges : Lean.DeclarationRanges) (text : String) : String :=
  let lines := ((text.splitOn "\n").drop (ranges.selectionRange.pos.line - 1)).take
    (ranges.range.endPos.line + 1 - ranges.selectionRange.pos.line)
  "\n".intercalate (lines.dropLast ++
    lines.getLast?.toList.map fun line ↦ (line.take ranges.range.endPos.column).copy)

/-- Gives every module of the theory of a package, of its binding, and of the vectors of its
functions, the files of Lean under the directory of the theory, such as
{lit}`Falkara/Presentation`, then under the directory of the theory in the binding, such as
{lit}`Binding/Effect/Presentation`, and then under the directory of the theory in the vectors, such
as {lit}`Translation/Vectors/Presentation`. -/
def modulesOf (directoryOfTheory : String) : IO (List Lean.Name) := do
  let paths ← [System.FilePath.mk "Falkara" / directoryOfTheory,
    System.FilePath.mk "Binding" / "Effect" / directoryOfTheory,
    System.FilePath.mk "Translation" / "Vectors" / directoryOfTheory].flatMapM fun root ↦ do
      return (← root.walkDir).toList
  return paths.filterMap fun path ↦
    if path.extension == some "lean" then
      some ((path.withExtension "").components.foldl Lean.Name.mkStr .anonymous)
    else none

/-- Enables the initializers of the imported modules, as {lit}`enableInitializers` does. -/
unsafe def enableInitializersUnsafe : IO Unit := Lean.enableInitializersExecution

/-- Enables the initializers of the imported modules before a program imports the theory and its
binding, which the extensions of the environment, the instances of the monads, the information of
the matchers, and the notations of the theory and of Mathlib that the parser of a term of Lean
takes are loaded by. -/
@[implemented_by enableInitializersUnsafe]
opaque enableInitializers : IO Unit

end Translator.Lean.Source

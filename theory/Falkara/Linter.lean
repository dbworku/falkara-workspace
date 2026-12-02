/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Batteries.Tactic.Lint.Basic
-- The public linter reads the citations of `cite` and the constants of `name`, whose instances of
-- `TypeName` it takes when it compiles.
public meta import Lean.Elab.DocString.Builtin -- shake: keep
public meta import Mathlib.Util.VersoRoles -- shake: keep

import Lean.DocString.Types
import Lean.Message
import Lean.ProjFns
import Mathlib.Util.VersoRoles

/-!
# Linter

The module declares the linter of the theory, {lit}`sourced`, which refuses every definition of the
theory whose documentation names no source in its last paragraph: an item of a work that
{lit}`cite` names, or a declaration of Mathlib or of the core of Lean that {lit}`name` names and that
the code of the definition or a theorem of the theory about the definition takes.

## Implementation Notes

The lint driver {lit}`runLinter` runs every linter in the environment of the root module of a
library, which imports every module of the library, so the root module imports this module, and a
module that takes {lit}`nolint` for a linter of this module imports it as well, as the attribute
finds the linter by the linters it imports.

The documentation of a definition gives its source as its last paragraph, so a program that reads
the sources reads that paragraph alone, and the text above it reads as it does without the source.
Every citation lies in a link to its item or its work, whose address a program reads, as
{lit}`cite` declares the citation at the phase of metaprograms alone, and the address begins with
the DOI or the address that {lit}`docs/references.bib` gives the work, so the bibliography stays the
one record of the works.
A name counts as a source only where the code takes it, so a name that the documentation mentions
for a comparison alone is no source. A name of the theory itself counts as no source, as the theory
would cite itself.

The linter leaves out what a person never writes or no other module reads: a private declaration, a declaration that Lean generates, an
instance with the functions that it declares, and every theorem, as a theorem rests on the cited
definitions that it names. A field of a structure that takes {lit}`nolint` for the linter is left
out with the structure.
-/

public meta section

namespace Falkara.Linter

/-- Gives the module that declares a constant, or the module being written where the constant lies
in no imported module. -/
private def moduleOf (environment : Lean.Environment) (name : Lean.Name) : Lean.Name :=
  match environment.getModuleIdxFor? name with
  | some index => environment.header.moduleNames[index.toNat]?.getD .anonymous
  | none => environment.mainModule

/-- Gives the sources that an inline of a documentation names, given the address of the link it
lies in, if any: each the key of a work that {lit}`cite` names with the address of its link, or a
constant that {lit}`name` names. -/
private partial def sourcesOfInline (address? : Option String) :
    Lean.Doc.Inline Lean.ElabInline → Array ((String × Option String) ⊕ Lean.Name)
  | .other container content =>
    let here := match container with
      | .custom value =>
        match value.get? Mathlib.VersoRoles.Citation, value.get? Lean.Doc.Data.Const with
        | some citation, _ => #[.inl (citation.key, address?)]
        | none, some constant => #[.inr constant.name]
        | none, none => #[]
      | .deferred _ => #[]
    here ++ content.flatMap (sourcesOfInline address?)
  | .link content address => content.flatMap (sourcesOfInline (some address))
  | .emph content | .bold content | .concat content => content.flatMap (sourcesOfInline address?)
  | _ => #[]

/-- Gives the sources that the last paragraph of a documentation names, or none where the
documentation is no documentation of Verso or ends in no paragraph. -/
private def sourcesOf? (environment : Lean.Environment) (declaration : Lean.Name) :
    IO (Option (Array ((String × Option String) ⊕ Lean.Name))) := do
  match ← Lean.findInternalDocString? environment declaration with
  | some (.inr documentation) =>
    match documentation.text.back? with
    | some (.para content) => return some (content.flatMap (sourcesOfInline none))
    | _ => return none
  | _ => return none

/-- Gives a field of the entry of a work in a bibliography of BibTeX by the key of the entry, where
the entry gives it, finding the entry by its key as {lit}`cite` does. -/
private def fieldOf? (bibliography key field : String) : Option String :=
  (bibliography.splitOn "\n@").findSome? fun entry ↦
    match entry.splitOn "{" with
    | _ :: rest :: _ =>
      if (rest.takeWhile (· != ',')).trimAscii.copy == key then
        (entry.splitOn "\n").findSome? fun line ↦
          if (line.trimAscii.copy.takeWhile (· != ' ')).copy == field then
            match line.splitOn "{" with
            | _ :: value :: _ => some (value.takeWhile (· != '}')).copy
            | _ => none
          else none
      else none
    | _ => none

/-- Gives the constants that the code of a declaration takes: those of its type and of its value,
and the constants of the types of its constructors where it is an inductive type. -/
private def codeOf (environment : Lean.Environment) (information : Lean.ConstantInfo) :
    Array Lean.Name :=
  let constructors := match information with
    | .inductInfo inductive_ => inductive_.ctors.toArray.filterMap fun constructor ↦
        (environment.find? constructor).map (·.type)
    | _ => #[]
  ((#[information.type] ++ information.value?.toArray ++ constructors).flatMap
    (·.getUsedConstants))

/-- Tells whether a theorem of a module in the scope takes both a declaration and a constant in its
statement. -/
private def statedTogether (inScope : Lean.Name → Bool) (environment : Lean.Environment)
    (declaration constant : Lean.Name) : Bool :=
  let theorems := environment.header.moduleNames.zipIdx.toList.flatMap fun (module, index) ↦
    if inScope module then
      (environment.header.moduleData[index]?.map (·.constNames.toList)).getD []
    else []
  let local_ := environment.constants.map₂.toList.map (·.1)
  (theorems ++ local_).any fun name ↦
    match environment.find? name with
    | some (.thmInfo information) =>
      let used := information.type.getUsedConstants
      used.contains declaration && used.contains constant
    | _ => false

/-- Gives the linter that refuses every definition of a module in the scope whose documentation
names no source in its last paragraph, or cites a work outside a link or in a link whose address
neither the DOI nor the address of the work in {lit}`docs/references.bib` begins, given the
scope. -/
def sourcedIn (inScope : Lean.Name → Bool) : Batteries.Tactic.Lint.Linter where
  noErrorsFound := "Every definition in the scope names its source."
  errorsFound := "DEFINITIONS IN THE SCOPE NAME NO SOURCE:"
  isLocal := true
  test declaration := do
    let environment ← Lean.getEnv
    unless inScope (moduleOf environment declaration) do
      return none
    if (← Batteries.Tactic.Lint.isPrivateOrAutoDecl declaration) ||
        (← Lean.Meta.isInstance declaration) || (← Lean.Meta.isInstance declaration.getPrefix) then
      return none
    let information ← Lean.getConstInfo declaration
    match information with
    | .defnInfo _ | .inductInfo _ | .opaqueInfo _ | .axiomInfo _ => pure ()
    | _ => return none
    if let some projection ← Lean.getProjectionFnInfo? declaration then
      unless ← Batteries.Tactic.Lint.shouldBeLinted `sourced projection.ctorName.getPrefix do
        return none
    let some sources ← sourcesOf? environment declaration
      | return m!"its documentation ends in no paragraph of Verso that names its source"
    let bibliography ← IO.FS.readFile ("docs" / "references.bib")
    for source in sources do
      match source with
      | .inl (key, none) =>
        return m!"it cites `{key}` outside a link, while a program reads the address of a \
          citation from its link"
      | .inl (key, some address) =>
        unless (fieldOf? bibliography key "doi").any (address == s!"https://doi.org/{·}") ||
            (fieldOf? bibliography key "url").any (address.startsWith ·) do
          return m!"it links its citation of `{key}` to `{address}`, which neither the DOI nor \
            the address of the work in `docs/references.bib` begins"
      | .inr _ => pure ()
    let code := codeOf environment information
    let counted := sources.filter fun
      | .inl _ => true
      | .inr constant => !inScope (moduleOf environment constant) &&
          (code.contains constant || statedTogether inScope environment declaration constant)
    if counted.isEmpty then
      return m!"the last paragraph of its documentation names no source: an item of a work by \
        `cite`, or by `name` a declaration of Mathlib that its code or a theorem about it takes"
    return none

/-- The linter that refuses every definition of the theory whose documentation names no source in
its last paragraph, for the scope of the theory, every module whose name starts with
{lit}`Falkara` but this module, whose linters are no theory. -/
@[env_linter]
def sourced : Batteries.Tactic.Lint.Linter :=
  sourcedIn fun module ↦ (`Falkara).isPrefixOf module && module != `Falkara.Linter

end Falkara.Linter

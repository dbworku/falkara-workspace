module

meta import Falkara.Linter
import Falkara.Linter

/-!
# Linter

The module defines the checks of the linter {lit}`sourced`. The linter refuses a definition of a
module in its scope that cites a work in a link to the DOI of the work itself or in a link whose
address extends neither the DOI nor the address of the work, and one whose documentation names no
source in its last paragraph: one with a documentation of Markdown, one whose source stands in a
paragraph before the last, one that names a declaration of Mathlib or of the core of Lean that
neither its code nor a theorem about it takes, and one that names a declaration of its own scope.
It passes a definition that cites an item of a work outside a link or in a link to the page of the
item, one that names a declaration that its code takes, one that names a declaration that a theorem
about it takes, a field of a structure that takes {lit}`nolint` for the linter, a theorem, and a
definition of a module outside its scope. The checks give the linter a scope of their own, every module whose name starts with
{lit}`FalkaraTest`, and the scope of the theory, which their module lies outside.

The checks write their documentation in Verso, as the theory does, so that the linter reads it.
-/

@[expose] public section

/-- The definition that the checks lint, which cites an item of a work outside a link.

{cite "jacobs2017introduction"}[Definition 2.3.1] -/
def citedDefinition : Nat := 0

/-- The definition that the checks lint, which cites an item of a work in a link to the page of the
item.

[{cite "cie2020ilv"}[17-23-053]](https://cie.co.at/eilvterm/17-23-053) -/
def pagedDefinition : Nat := 0

/-- The definition that the checks lint, which cites an item of a work in a link to the DOI of the
work itself.

[{cite "jacobs2017introduction"}[Definition 2.3.1]](https://doi.org/10.1017/CBO9781316823187) -/
def workLinkedDefinition : Nat := 0

/-- The definition that the checks lint, which cites an item of a work in a link whose address
extends neither the DOI nor the address of the work.

[{cite "jacobs2017introduction"}[Definition 2.3.1]](https://example.com/jacobs) -/
def misaddressedDefinition : Nat := 0

/-- The definition that the checks lint, which names a declaration of the core that its code
takes.

{name}`Nat.succ` -/
def usedDefinition : Nat := Nat.succ 0

/-- The definition that the checks lint, which names a declaration of the core that a theorem
about it takes.

{name}`Nat.zero` -/
def provenDefinition : Nat := 0

/-- The theorem about the definition that the checks lint, which takes the declaration that the
definition names. -/
theorem provenDefinition_eq : provenDefinition = Nat.zero :=
  rfl

/-- The definition that the checks lint, which names a declaration of the core that neither its
code nor a theorem about it takes.

{name}`Nat.succ` -/
def mentionedDefinition : Nat := 0

/-- The definition that the checks lint, which names a declaration of its own scope.

{name}`citedDefinition` -/
def ownDefinition : Nat := 0

/-- The definition that the checks lint, whose source stands in a paragraph before the last,
{cite "jacobs2017introduction"}[Definition 2.3.1].

The paragraph that names no source. -/
def earlierDefinition : Nat := 0

set_option doc.verso false in
/-- The definition that the checks lint, whose documentation is of Markdown. -/
def markdownDefinition : Nat := 0

/-- The structure that the checks lint, which takes {lit}`nolint` for the linter for its field as
well. -/
@[nolint sourced]
structure OwnStructure where
  /-- The value of the structure. -/
  value : Nat

/--
info: [none, none,
  some
    "it links its citation of `jacobs2017introduction` to `https://doi.org/10.1017/CBO9781316823187`, which extends neither the DOI nor the address of the work in `docs/references.bib`, while a citation of the work itself takes no link",
  some
    "it links its citation of `jacobs2017introduction` to `https://example.com/jacobs`, which extends neither the DOI nor the address of the work in `docs/references.bib`, while a citation of the work itself takes no link",
  none, none,
  some
    "the last paragraph of its documentation names no source: an item of a work by `cite`, or by `name` a declaration of Mathlib that its code or a theorem about it takes",
  some
    "the last paragraph of its documentation names no source: an item of a work by `cite`, or by `name` a declaration of Mathlib that its code or a theorem about it takes",
  some
    "the last paragraph of its documentation names no source: an item of a work by `cite`, or by `name` a declaration of Mathlib that its code or a theorem about it takes",
  some "its documentation ends in no paragraph of Verso that names its source", none, none]
-/
#guard_msgs in
#eval show Lean.MetaM (List (Option String)) from do
  [``citedDefinition, ``pagedDefinition, ``workLinkedDefinition, ``misaddressedDefinition,
      ``usedDefinition, ``provenDefinition, ``mentionedDefinition,
      ``ownDefinition, ``earlierDefinition, ``markdownDefinition, ``OwnStructure.value,
      ``provenDefinition_eq].mapM fun declaration ↦ do
    match ← (Falkara.Linter.sourcedIn (Lean.Name.isPrefixOf `FalkaraTest)).test declaration with
    | some message => return some (← message.toString)
    | none => return none

/-- info: none -/
#guard_msgs in
#eval show Lean.MetaM (Option String) from do
  match ← (Falkara.Linter.sourcedIn (Lean.Name.isPrefixOf `Falkara)).test
      ``mentionedDefinition with
  | some message => return some (← message.toString)
  | none => return none

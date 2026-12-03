/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Lean.EnvExtension

/-!
# Citation

The module defines a work that a project cites, a file of a data set, an item of a work, the record
of the item that a declaration states, which the attribute {lit}`counterpart` of
{lit}`Citation.Counterpart` fills while a module compiles and a program of the project may read when
it runs, the record of the reason that a declaration states no item, which the attribute fills as
well and the linter of {lit}`Citation.Linter` reads, and the address of an item: the page of the
item where the work has a page for every item, and the DOI of the work followed by the label of the
item otherwise, such as {lit}`https://doi.org/10.1017/CBO9781316823187 Definition 1.4.5`, as the DOI
leads to the work alone.

## Implementation Notes

The record lies apart from the attribute, as a program reads it when it runs and the attribute
fills it while a module compiles, so the record is ordinary code and the attribute a metaprogram,
which imports this module at both phases.

The address takes the environment alone and no computation of Lean, so it reads the page of an
item and the DOI of a work by the kernel of Lean, which reduces the field of the declaration of the
work, as evaluating the declaration takes code that Lean marks {lit}`unsafe`.
-/

public section

namespace Citation

/-- A file of a data set, with the address the file is published at and the SHA-256 of the file. -/
structure File where
  /-- The name of the file as the data set writes it. -/
  name : String
  /-- The address the file is published at. -/
  url : String
  /-- The SHA-256 of the file, in hexadecimal digits. -/
  sha256 : String

/-- A work that a project cites, with the fields a bibliography gives it. -/
structure Work where
  /-- The author of the work, a person or an organization. -/
  author : String
  /-- The title of the work as the work writes it. -/
  title : String
  /-- The year in which the work was published. -/
  year : Nat
  /-- The publisher of the work with its place, where the work names one. -/
  publisher : Option String := none
  /-- The DOI of the work, where the work has one. -/
  doi : Option String := none
  /-- The address that the label of an item follows to give the page of the item, where every item
  of the work has a page of its own. -/
  itemAddress : Option String := none
  /-- The license of the work, where the work names one. -/
  license : Option String := none
  /-- The files of the work that a project formalizes, where the work is a data set. -/
  files : List File := []

/-- An item of a work, such as a section, an equation, or a column of a data table. -/
structure Item where
  /-- The label of the item as the work writes it. -/
  label : String
  /-- The name of the declaration of the work. -/
  work : Lean.Name
  deriving Inhabited, Repr

/-- The record of the item of a work that a declaration states. -/
initialize citationExtension : Lean.MapDeclarationExtension Item ← Lean.mkMapDeclarationExtension

/-- Gives the item of a work that a declaration states, where it cites one. -/
def citationOf? (environment : Lean.Environment) (declaration : Lean.Name) : Option Item :=
  citationExtension.find? environment declaration

/-- The record of the reason that a declaration that states no item of a work states none, such as
a construction of the project itself. -/
initialize noCounterpartExtension : Lean.MapDeclarationExtension String ←
  Lean.mkMapDeclarationExtension

/-- Gives the reason that a declaration states no item of a work, where it records one. -/
def noCounterpartReasonOf? (environment : Lean.Environment) (declaration : Lean.Name) :
    Option String :=
  noCounterpartExtension.find? environment declaration

/-- Gives the text of a string field of a work, such as its DOI, where the field holds some text,
as the kernel of Lean reduces it. -/
private def textOf? (environment : Lean.Environment) (field work : Lean.Name) : Option String :=
  match Lean.Kernel.whnf environment {} (Lean.mkApp (Lean.mkConst field) (Lean.mkConst work)) with
  | .ok (.app (.app (.const ``Option.some _) _) (.lit (.strVal text))) => some text
  | _ => none

/-- Gives the address of an item of a work, the page of the item where the work has a page for
every item and the DOI of the work followed by the label of the item otherwise, where the work has
either. -/
def addressOf? (environment : Lean.Environment) (item : Item) : Option String :=
  match textOf? environment ``Work.itemAddress item.work,
      textOf? environment ``Work.doi item.work with
  | some address, _ => some s!"{address}{item.label}"
  | none, some doi => some s!"https://doi.org/{doi} {item.label}"
  | none, none => none

end Citation

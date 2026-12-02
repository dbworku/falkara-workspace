/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public meta import Citation.Citation
public meta import Lean.Elab.InfoTree.Main
public meta import Lean.ExtraModUses
public meta import Lean.Structure -- shake: keep

import Citation.Citation
import Citation.Linter -- shake: keep
import Lean.Message

/-!
# Counterpart

The module defines the attribute `counterpart`, which gives a declaration of the theory its
counterpart outside Lean, the item of a work that the declaration states, and the items that its
fields state. A declaration takes the attribute above it, as

```
@[counterpart CIE.internationalLightingVocabulary "17-23-052"
  (x := "17-23-053")
  (y := "17-23-053")]
structure Chromaticity where
```

with `<work> <label>` the item that the declaration states, as a reference names the work and then
the place in it, `<work>` the name of the work in the module `Falkara.References` and `<label>` the
label of the item as the work writes it, a string, or the name of the declaration where the item is
one, such as an item of Mathlib, then a clause `(<field> := <label>)` for every field with the
item that it states, of the work of the declaration unless the clause names another before the
label. A declaration whose fields cite nothing takes the item alone, as
`@[counterpart Jacobs.introductionToCoalgebra "(2.22)"]`. A declaration that states no item of a
work takes `none` in place of the work and the reason it states none in place of the label, as
`@[counterpart none "a candidate for a contribution to Mathlib"]`, and its fields state no item
either unless a clause names the work of its item. In short, the attribute takes the form

```
counterpart [<work> <label> | none <reason>]
  (<field> := [<work>] <label>)*
```

with brackets around what a declaration may leave out, `|` between two forms of which it takes one,
and `*` after what it may repeat.

## Implementation Notes

The attribute looks a work up in the module `Falkara.References`, which holds every work, so a
citation names the work without the namespace of the module. It refuses every name that is no
declaration of a work, so a citation of a work the theory never declares fails to elaborate.

A field takes no attribute of its own in Lean, so its structure gives the item that the field
states in a clause, which the attribute records for the projection of the field, such as
`Chromaticity.x`. A clause of a field takes `:=` for its item, as Mathlib gives a value.

The reason that a declaration states no item lies in a record of its own, beside the record of the
citations, so a reader of the citations, such as the translator, finds an item for every citation
it reads. The work `none` is no work of the module `Falkara.References`, so it never names one.

The attribute runs while a module compiles, so it lies in a meta section, and it writes into the
record of `Citation.Citation`, which it imports at both phases, as its functions name the item of a
work.

The module imports the linter of `Citation.Linter`, which uses nothing of it, so that every module
that gives a declaration its counterpart brings the linter into the environment that the lint
driver checks.
-/

public meta section

namespace Falkara.Counterpart

/-- The syntax of the label of an item, a string as the work writes it, or the name of a declaration
of Lean where the item is one, such as an item of Mathlib. -/
syntax counterpartLabel := str <|> ident

/-- Gives the item of a work by its label and the name of the work in the module
`Falkara.References`, or fails with the reason where the label names no declaration or the name is
no declaration of a work. -/
def itemOf (label : Lean.TSyntax ``counterpartLabel) (work : Lean.Ident) :
    Lean.AttrM Citation.Item :=
  -- The citation records the names of the item and the work alone, so no public declaration
  -- depends on them.
  Lean.withoutExporting do
  let text ← match label with
    | `(counterpartLabel| $text:str) => pure text.getString
    | `(counterpartLabel| $declaration:ident) => do
      -- A label that names a declaration is its full name, which Lean resolves, so a misspelt name
      -- fails to elaborate.
      let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo declaration
      Lean.recordExtraModUseFromDecl name (isMeta := false)
      pure name.toString
    | _ => Lean.throwError "A label is a string or the name of a declaration."
  -- The work is named as in the module `Falkara.References`, which holds every work.
  let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo
    (Lean.mkIdentFrom work (`Falkara.References ++ work.getId))
  -- The citation needs the module of the work, which `lake shake` sees in no constant.
  Lean.recordExtraModUseFromDecl name (isMeta := false)
  let information ← Lean.getConstInfo name
  unless information.type == Lean.mkConst ``Citation.Work do
    Lean.throwError m!"`{name}` is no declaration of a work, as its type is \
      `{information.type}` rather than `Citation.Work`."
  return { label := text, work := name }

/-- The category of the syntax of the item of a work that a field states, its work and its label, or
its label alone where the field states an item of the work of the declaration. -/
declare_syntax_cat fieldItem

/-- The syntax of the item of a work that a field states, with the work that it lies in. -/
syntax ident ppSpace counterpartLabel : fieldItem

/-- The syntax of the item that a field states, of the work of the declaration. -/
syntax counterpartLabel : fieldItem

/-- The syntax of a clause of a field with the item of a work that the field states, of the work
of the declaration unless the clause names another before the label. -/
syntax citationClause := "(" ident " := " fieldItem ")"

/-- The syntax of the attribute that gives a declaration its counterpart outside Lean: the item of a
work that it states, or `none` and the reason it states none, and the items that its fields
state. -/
syntax (name := counterpart) "counterpart" (ppSpace ident ppSpace counterpartLabel)?
  (ppSpace citationClause)* : attr

/-- The attribute that gives a declaration its counterpart outside Lean or the reason it states no
item of a work, refusing a declaration of another module that it cites, a declaration that cites an
item or states none already, a reason that is no string or is empty, a field that cites an item
already, a field that the declaration does not have, a second clause of one field, and a name that
is no declaration of a work. -/
initialize Lean.registerBuiltinAttribute {
  name := `counterpart
  descr := "give a declaration the item of a work that it states, or the reason it states none, \
    and the items that its fields state"
  add := fun declaration attributeSyntax kind ↦ do
    unless kind == .global do
      Lean.throwError "A counterpart is global, as the record of the citations is."
    let `(attr| counterpart $[$work? $label?]? $citationClauses*) := attributeSyntax
      | Lean.throwError "A counterpart takes the item of a work that the declaration states and \
          the items that its fields state."
    let environment ← Lean.getEnv
    let another := (environment.getModuleIdxFor? declaration).isSome
    let fields := if Lean.isStructure environment declaration then
      (Lean.getStructureFields environment declaration).toList
    else []
    -- The work `none` marks a declaration that states no item of a work, with the reason as its
    -- label, so the declaration gives its clauses no work.
    let none? := work?.any (·.getId == `none)
    let declarationWork? := if none? then none else work?
    if work?.isSome then
      if another then
        Lean.throwError m!"`{declaration}` lies in another module, which alone cites it."
      if (Citation.citationOf? environment declaration).isSome then
        Lean.throwError m!"`{declaration}` cites an item already."
      if (Citation.noCounterpartReasonOf? environment declaration).isSome then
        Lean.throwError m!"`{declaration}` states no item already."
    let reason? ← match label?, none? with
      | some label, true => match label with
        | `(counterpartLabel| $reason:str) =>
          if reason.getString.isEmpty then
            Lean.throwError "A declaration that states no item takes the reason it states none."
          else pure (some reason.getString)
        | _ => Lean.throwError "A declaration that states no item takes the reason it states \
            none, a string."
      | _, _ => pure none
    let item? ← match label?, declarationWork? with
      | some label, some work => some <$> itemOf label work
      | _, _ => pure none
    let fieldCitations ← citationClauses.toList.mapM
      fun (clause : Lean.TSyntax ``citationClause) ↦ do
        let `(citationClause| ($field:ident := $fieldItem)) := clause
          | Lean.throwErrorAt clause "A clause of a field takes the field and the item of a work \
              that it states."
        let (fieldWork, fieldLabel) ← match fieldItem with
          | `(fieldItem| $fieldWork:ident $fieldLabel:counterpartLabel) =>
            pure (some fieldWork, fieldLabel)
          | `(fieldItem| $fieldLabel:counterpartLabel) => pure (none, fieldLabel)
          | _ => Lean.throwErrorAt fieldItem "The item of a field takes its label, after its work \
              where the work is another than the work of the declaration."
        unless fields.contains field.getId do
          Lean.throwErrorAt field m!"`{field.getId}` is no field of `{declaration}`."
        let projection := declaration ++ field.getId
        if another then
          Lean.throwErrorAt field m!"`{projection}` lies in another module, which alone cites it."
        if (Citation.citationOf? environment projection).isSome then
          Lean.throwErrorAt field m!"`{projection}` cites an item already."
        let some fieldWork := fieldWork <|> declarationWork?
          | Lean.throwErrorAt clause m!"The clause of `{field.getId}` takes the work of its item, \
              as the declaration cites none."
        return (projection, ← itemOf fieldLabel fieldWork)
    let cited := fieldCitations.map (·.1)
    if cited.eraseDups.length != cited.length then
      Lean.throwError "A field takes one clause alone."
    if item?.isNone && reason?.isNone && fieldCitations.isEmpty then
      Lean.throwError "A counterpart takes at least one of the item of a work that the declaration \
        states and the items that its fields state."
    Lean.modifyEnv fun environment ↦
      let environment := match reason? with
        | some reason => Citation.noCounterpartExtension.insert environment declaration reason
        | none => environment
      ((item?.map (declaration, ·)).toList ++ fieldCitations).foldl
        (fun environment (name, item) ↦ Citation.citationExtension.insert environment name item)
        environment
}

end Falkara.Counterpart

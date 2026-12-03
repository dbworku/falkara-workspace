/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public meta import Mathlib.Util.VersoRoles
public import Mathlib.Util.VersoRoles

/-!
# Bibliography

The module defines the reading of the bibliography of the theory, {lit}`docs/references.bib`, where
the role {lit}`cite` of Mathlib finds the work of a citation by its key: a field of the entry of a
work and the addresses of the work, and the rendering of a citation in Markdown as a link to the
work, which Lean renders every documentation by where it shows the documentation as Markdown, such
as in the editor and in every program that reads it.

## Implementation Notes

The module finds an entry by its key as {lit}`cite` does, by the line that opens the entry, and
reads a field from the line that names it, as the bibliography gives every field on a line of its
own. Lean runs the module at the phase of metaprograms alone, where the linter and the renderer of
Markdown run, as the role {lit}`cite` declares its citations there.

A citation links to the DOI of its work where the entry gives one, as the DOI is the address that
stays, and to the address of the work otherwise. A citation that lies in a link to the page of its
item keeps that link alone, as Lean renders a link in a link as its text.
-/

public meta section

namespace Falkara.Linter.Bibliography

/-- The path of the bibliography of the theory, from the directory of the package, as the role
{lit}`cite` of Mathlib reads it. -/
def path : System.FilePath :=
  "docs" / "references.bib"

/-- Gives a field of the entry of a work in a bibliography of BibTeX by the key of the entry, where
the entry gives it, finding the entry by its key as {lit}`cite` does. -/
def fieldOf? (bibliography key field : String) : Option String :=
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

/-- Gives the addresses at which a bibliography of BibTeX gives the work of a key: the address of
its DOI and its address, each where its entry gives it. -/
def addressesOf (bibliography key : String) : List String :=
  ((fieldOf? bibliography key "doi").map (s!"https://doi.org/{·}")).toList ++
    (fieldOf? bibliography key "url").toList

/-- Renders a citation of the role {lit}`cite` in Markdown as a link from its label to the first
address that the bibliography of the theory gives its work, and as its label where the bibliography
gives none. -/
@[doc_inline_md]
def citationMarkdown : Lean.Doc.InlineMdRendererOf Mathlib.VersoRoles.Citation :=
  fun go citation content ↦ do
    match (addressesOf (← IO.FS.readFile path) citation.key).head? with
    | some address => go (.link content address)
    | none => go (.concat content)

/-- The renderer of a citation in Markdown as the registry of renderers of Lean takes it, which
reads the citation from the saved value of the custom element. -/
add_decl_doc citationMarkdown.mdRenderer

end Falkara.Linter.Bibliography

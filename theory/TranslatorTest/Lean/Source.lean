module

meta import Translator.Lean.Source
import Binding.Effect.ExportTypeScript
import Falkara.Linter.Bibliography -- shake: keep

import all TranslatorTest.Fixture.Point

/-!
# Source

The module defines the checks of what the records of the theory and of the binding give a module:
the declarations and the theorems of a module that the command {lit}`export_typescript` exports,
each in the order of their lines, the documentation of a declaration, of a field, and of a function
that a target derives from a declaration, a comment whose lines join into one paragraph with the
address of every source that the last paragraph of the documentation of the declaration names:
the DOI of a work followed by the label of the citation, the page of an item, and the page of a
declaration of Mathlib, each once, while a link around no citation and a paragraph before the last
name none, and a reason where the theory gives no counterpart. The
checks compare as well the definition of a declaration, from the line that names it to the end of
its range, without its documentation comment, its attributes, and what follows on its last line.

## Implementation Notes

The checks compare the records with their expected values by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of Mathlib
refuses.

The checks import the module of the theory with its private records, as the records of the lines
of its declarations, which order them, and the kinds of its theorems stay private to the module
otherwise.

The checks cite the works of the bibliography of the theory, as the role {lit}`cite` finds every
work there, and write their documentation in Verso, as the theory does.
-/

public section

/-- The declaration whose sources the checks read, which names {name}`Nat.succ` in a paragraph
before the last, and links an address that cites nothing.

{cite "jacobs2017introduction"}[Definition 2.3.1],
[{cite "cie2020ilv"}[17-23-053]](https://cie.co.at/eilvterm/17-23-053), {name}`Nat.zero`,
[the page of Lean](https://lean-lang.org), and
[{cite "cie2020ilv"}[17-23-053]](https://cie.co.at/eilvterm/17-23-053) once more -/
def citedDeclaration : Nat := 0

export_typescript citedDeclaration
  r"The declaration that cites the table
  of the records over two lines."

/-- The declaration that the binding never gives a counterpart in TypeScript. -/
def unmarkedDeclaration : Nat := 0

/--
info: { module := `TranslatorTest.Fixture.Point,
  declarations := [`Geometry.Point, `Geometry.pointAt],
  theorems := [`Geometry.pointAt_first, `Geometry.pointAt_eq] }
-/
#guard_msgs in
#eval show Lean.MetaM Translator.Lean.Source.Module from do
  return Translator.Lean.Source.moduleOf (← Lean.getEnv) `TranslatorTest.Fixture.Point

/--
info: [{ text := "Gives the point at a coordinate.", addresses := [] },
 { text := "The first coordinate of the point.", addresses := [] },
 { text := "A schema of a point, which decodes its first coordinate.", addresses := [] },
 { text := "The declaration that cites the table of the records over two lines.",
   addresses := ["https://doi.org/10.1017/CBO9781316823187 Definition 2.3.1", "https://cie.co.at/eilvterm/17-23-053",
                 "https://leanprover-community.github.io/mathlib4_docs/find/#doc/Nat.zero"] }]
-/
#guard_msgs in
#eval show Lean.MetaM (List Translator.Core.Documentation) from do
  Translator.Lean.Source.recordAddresses
  let environment ← Lean.getEnv
  let readings := [Translator.Lean.Source.commentOf environment ``Geometry.pointAt,
    Translator.Lean.Source.fieldCommentOf environment ``Geometry.Point `first,
    Translator.Lean.Source.derivedCommentOf environment ``Geometry.Point .schema,
    Translator.Lean.Source.commentOf environment ``citedDeclaration]
  readings.mapM fun
    | .ok documentation => pure documentation
    | .error refusal => Lean.throwError refusal.render

/--
error: `unmarkedDeclaration` has no documentation comment in TypeScript, as the theory never gives it a counterpart in TypeScript.
-/
#guard_msgs in
#eval show Lean.MetaM Translator.Core.Documentation from do
  match Translator.Lean.Source.commentOf (← Lean.getEnv) ``unmarkedDeclaration with
  | .ok documentation => pure documentation
  | .error refusal => Lean.throwError refusal.render

/--
info: def shift (x : Nat) : Nat :=
  x + 1
-/
#guard_msgs in
#eval IO.print (Translator.Lean.Source.definitionOf
  {
    range := { pos := ⟨1, 0⟩, charUtf16 := 0, endPos := ⟨4, 7⟩, endCharUtf16 := 7 }
    selectionRange := { pos := ⟨3, 4⟩, charUtf16 := 4, endPos := ⟨3, 9⟩, endCharUtf16 := 9 } }
  "/-- The shift of a number. -/\n@[simp]\ndef shift (x : Nat) : Nat :=\n  x + 1 -- after\n\n\
    def next : Nat := 0\n")

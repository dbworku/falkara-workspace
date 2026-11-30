module

public import Citation.Citation

public meta import Translator.Lean.Source
public meta import Translator.Target.Effect.Declaration
public meta import Translator.Target.TypeScript.Print
import Binding.Effect.ExportTypeScript
import Citation.Counterpart

/-!
# Comment

The module defines the checks of the documentation comments of TypeScript that the declarations of
the theory take: a declaration that cites an item of a work with a page for every item takes the
page of the item, a declaration that cites any other work takes the DOI of the work, a declaration
that cites no work takes the comment of its command `export_typescript` alone, a declaration that
the binding never gives a counterpart in TypeScript takes none, and a function that the translator
derives from a declaration takes the comment that the command gives under its role, with the DOI of
the work that the declaration cites, and none under a role that the command leaves out. A field
that cites an item of a work takes the DOI of the work in its comment.
The checks cite works of their own, so they hold for the works of every
theory, and take the DOI prefix 10.5555, which Crossref reserves for examples.
-/

public section

namespace Falkara.References

/-- The vocabulary that the checks cite, a work with a page for every entry. -/
def Checks.vocabulary : Citation.Work where
  author := "Falkara"
  title := "The Vocabulary of the Checks"
  year := 2026
  itemAddress := some "https://example.com/term/"

/-- The table that the checks cite, a work with a DOI. -/
def Checks.table : Citation.Work where
  author := "Falkara"
  title := "The Table of the Checks"
  year := 2026
  doi := some "10.5555/checks"

end Falkara.References

/-- The declaration that cites an entry of the vocabulary. -/
def entryDeclaration : Nat := 0

attribute [counterpart Checks.vocabulary "17-23-053"] entryDeclaration

export_typescript entryDeclaration
  r"The declaration that cites an entry of the vocabulary."

/-- The declaration that cites a data table. -/
def tableDeclaration : Nat := 0

attribute [counterpart Checks.table "sumOfColumns"] tableDeclaration

export_typescript tableDeclaration
  r"The declaration that cites a data table."
  constructor
    r"Creates the declaration from the sum of its columns."

/-- The declaration that cites no work. -/
def uncitedDeclaration : Nat := 0

export_typescript uncitedDeclaration
  r"The declaration that cites no work."

/-- The declaration that the binding never gives a counterpart in TypeScript. -/
def unmarkedDeclaration : Nat := 0

/-- Prints the documentation comment of TypeScript that a reading of the records gives, or fails
with the reason where the reading refuses. -/
meta def printComment (reading : Except Translator.Refusal Translator.Core.Documentation) :
    Lean.MetaM Unit :=
  match reading with
  | .ok documentation => IO.print (Translator.Effect.documentationOf documentation).print
  | .error refusal => Lean.throwError refusal.render

/--
info: /**
 * The declaration that cites an entry of the vocabulary.
 *
 * @see https://example.com/term/17-23-053
 */
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  printComment (Translator.Lean.Source.commentOf (← Lean.getEnv) ``entryDeclaration)

/--
info: /**
 * The declaration that cites a data table.
 *
 * @see https://doi.org/10.5555/checks sumOfColumns
 */
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  printComment (Translator.Lean.Source.commentOf (← Lean.getEnv) ``tableDeclaration)

/-- info: /** The declaration that cites no work. */ -/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  printComment (Translator.Lean.Source.commentOf (← Lean.getEnv) ``uncitedDeclaration)

/--
info: /**
 * Creates the declaration from the sum of its columns.
 *
 * @see https://doi.org/10.5555/checks sumOfColumns
 */
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  printComment
    (Translator.Lean.Source.derivedCommentOf (← Lean.getEnv) ``tableDeclaration .constructor)

/-- error: `tableDeclaration` has no comment of its schema in TypeScript, as its command `export_typescript` gives none under `schema`. -/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  printComment (Translator.Lean.Source.derivedCommentOf (← Lean.getEnv) ``tableDeclaration .schema)

/-- error: `unmarkedDeclaration` has no documentation comment in TypeScript, as the theory never gives it a counterpart in TypeScript. -/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  printComment (Translator.Lean.Source.commentOf (← Lean.getEnv) ``unmarkedDeclaration)

/-- The structure whose field cites the table. -/
structure Shelf where
  /-- The book on the shelf. -/
  book : Nat

attribute [counterpart
  (book := Checks.table "sumOfColumns")] Shelf

export_typescript Shelf
  r"The structure whose field cites the table."
  (book
    r"The book that the shelf holds.")

/--
info: /**
 * The book that the shelf holds.
 *
 * @see https://doi.org/10.5555/checks sumOfColumns
 */
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  printComment (Translator.Lean.Source.fieldCommentOf (← Lean.getEnv) ``Shelf `book)

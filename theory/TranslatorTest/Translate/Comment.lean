module

public meta import Lean.Meta.Basic
public meta import Translator.Lean.Source
public meta import Translator.Target.Effect.Declaration
public meta import TypeScript.Print
import Binding.Effect.ExportTypeScript
import Falkara.Linter.Bibliography -- shake: keep

/-!
# Comment

The module defines the checks of the documentation comments of TypeScript that the declarations of
the theory take: a declaration that cites an item of a work with a page for every item takes the
page of the item, a declaration that cites any other work takes the DOI of the work, a declaration
that cites no work takes the comment of its command {lit}`export_typescript` alone, a declaration
that the binding never gives a counterpart in TypeScript takes none, and a function that the
translator derives from a declaration takes the comment that the command gives under its role, with
the DOI of the work that the declaration cites, and none under a role that the command leaves out. A
field that cites an item of a work takes the DOI of the work in its comment.
The checks cite the works of the bibliography of the theory, as the role {lit}`cite` finds every
work there, and write their documentation in Verso, as the theory does.
-/

public section

/-- The declaration that cites an entry of the vocabulary.

[{cite "cie2020ilv"}[17-23-053]](https://cie.co.at/eilvterm/17-23-053) -/
def entryDeclaration : Nat := 0

export_typescript entryDeclaration
  r"The declaration that cites an entry of the vocabulary."

/-- The declaration that cites a data table.

{cite "cie2019colour"}[sumOfColumns] -/
def tableDeclaration : Nat := 0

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
 * @see https://cie.co.at/eilvterm/17-23-053
 */
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  Translator.Lean.Source.recordAddresses
  printComment (Translator.Lean.Source.commentOf (← Lean.getEnv) ``entryDeclaration)

/--
info: /**
 * The declaration that cites a data table.
 *
 * @see https://doi.org/10.25039/CIE.DS.xvudnb9b sumOfColumns
 */
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  Translator.Lean.Source.recordAddresses
  printComment (Translator.Lean.Source.commentOf (← Lean.getEnv) ``tableDeclaration)

/-- info: /** The declaration that cites no work. */ -/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  printComment (Translator.Lean.Source.commentOf (← Lean.getEnv) ``uncitedDeclaration)

/--
info: /**
 * Creates the declaration from the sum of its columns.
 *
 * @see https://doi.org/10.25039/CIE.DS.xvudnb9b sumOfColumns
 */
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  Translator.Lean.Source.recordAddresses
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
  /-- The book on the shelf.

  {cite "cie2019colour"}[sumOfColumns] -/
  book : Nat

export_typescript Shelf
  r"The structure whose field cites the table."
  (book
    r"The book that the shelf holds.")

/--
info: /**
 * The book that the shelf holds.
 *
 * @see https://doi.org/10.25039/CIE.DS.xvudnb9b sumOfColumns
 */
-/
#guard_msgs in
#eval show Lean.MetaM Unit from do
  Translator.Lean.Source.recordAddresses
  printComment (Translator.Lean.Source.fieldCommentOf (← Lean.getEnv) ``Shelf `book)

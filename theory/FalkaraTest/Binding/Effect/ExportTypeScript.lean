module

public import Citation.Citation

meta import Binding.Effect.Export
meta import Citation.Citation
import Binding.Effect.ExportTypeScript
import Citation.Counterpart

/-!
# Export TypeScript

The module defines the checks of the command `export_typescript`. The command marks the declaration
that takes a counterpart in TypeScript and leaves every other declaration unmarked, exports a
declaration of another module, gives the declaration the comment that the command requires, names
the binder and the field that a clause names and gives the field its comment, keeps the name of a
field whose clause names none, gives the fields of a structure through the declaration that labels
it, and keeps the citation of a declaration beside its export. It refuses a name that names no
declaration, a name that is neither a binder nor a field of the declaration, a clause with neither
a name nor a comment, two clauses of one field, and a second counterpart in TypeScript. The command
records the comment that a function the translator derives from the declaration takes under each
of the roles `schema`, `constructor`, `primitiveConstructor`, `guard`, `axioms`, and `instance`,
and none where the command gives
none, still takes a clause for a field named as a role, and refuses a second comment of one role
and a comment out of the order of the roles.
-/

public section

open Falkara

namespace Falkara.References

/-- The work that the checks cite. -/
def Checks.work : Citation.Work where
  author := "Falkara"
  title := "The Work of the Checks"
  year := 2026

end Falkara.References

/-- The declaration that the checks give a counterpart in TypeScript. -/
def markedDeclaration : Nat := 0

export_typescript markedDeclaration
  r"The declaration that the checks mark."

/-- The declaration that the checks leave unmarked. -/
def unmarkedDeclaration : Nat := 0

export_typescript Nat.succ
  r"The successor of a natural number, which another module declares."
  (n → "number")

/-- info: (true, false, true) -/
#guard_msgs in
#eval show Lean.CoreM (Bool × Bool × Bool) from do
  let environment ← Lean.getEnv
  return (ExportTypeScript.isExported environment ``markedDeclaration,
    ExportTypeScript.isExported environment ``unmarkedDeclaration,
    ExportTypeScript.isExported environment ``Nat.succ)

/-- error: `markedDeclaration` has a counterpart in TypeScript already. -/
#guard_msgs in
export_typescript markedDeclaration
  r"The declaration that the checks mark again."

/-- error: Unknown constant `missingDeclaration` -/
#guard_msgs in
export_typescript missingDeclaration
  r"The declaration that no module declares."

/-- The structure whose field of items the checks name and comment. -/
structure Shelf where
  /-- The type of the items on the shelf. -/
  Item : Type
  /-- The type of the labels of the shelf. -/
  Label : Type

export_typescript Shelf
  r"A shelf of books."
  (Item → "Book"
    r"The type of the books on the shelf.")

/-- The declaration that labels the shelf and names its field of labels. -/
abbrev Cabinet := Shelf

export_typescript Cabinet
  r"The declaration that labels the shelf and names its field of labels."
  (Label → "Tag")

/-- The structure whose binder of the type of its slots the checks name. -/
structure Rack (S : Type) where
  /-- The slot that the rack holds. -/
  slot : S

export_typescript Rack
  r"The structure whose binder of the type of its slots the checks name."
  (S → "Slot")

/-- The structure whose field keeps its name in TypeScript. -/
structure Crate where
  /-- The content of the crate. -/
  content : Nat

export_typescript Crate
  r"The structure whose field keeps its name in TypeScript."
  (content
    r"The content of the crate.")

/--
info: (some "A shelf of books.", some "Book", some "The type of the books on the shelf.", some "Tag", none, some "Slot",
  some "content")
-/
#guard_msgs in
#eval show Lean.CoreM (Option String × Option String × Option String × Option String ×
    Option String × Option String × Option String) from do
  let environment ← Lean.getEnv
  return (ExportTypeScript.commentOf? environment ``Shelf,
    (ExportTypeScript.fieldClauseOf? environment ``Shelf `Item).map (·.name),
    (ExportTypeScript.fieldClauseOf? environment ``Shelf `Item).bind (·.comment),
    (ExportTypeScript.fieldClauseOf? environment ``Shelf `Label).map (·.name),
    (ExportTypeScript.fieldClauseOf? environment ``Shelf `Label).bind (·.comment),
    ExportTypeScript.nameOf? environment ``Rack `S,
    (ExportTypeScript.fieldClauseOf? environment ``Crate `content).map (·.name))

/-- error: `Item` is neither a binder nor a field of `unmarkedDeclaration`. -/
#guard_msgs in
export_typescript unmarkedDeclaration
  r"The declaration that the checks leave unmarked."
  (Item → "Mark")

/-- The structure whose clauses the checks refuse. -/
structure Single where
  /-- The value of the structure. -/
  value : Nat

/-- error: The clause of `value` takes a name or a comment in TypeScript. -/
#guard_msgs in
export_typescript Single
  r"The structure whose clauses the checks refuse."
  (value)

/-- error: A binder or a field takes one clause alone. -/
#guard_msgs in
export_typescript Single
  r"The structure whose clauses the checks refuse."
  (value → "first")
  (value → "second")

/-- The structure that the checks cite and give a counterpart in TypeScript. -/
@[counterpart Checks.work "Section 4"
  (coordinate := "Section 4.1")]
structure Point where
  /-- The coordinate of the point. -/
  coordinate : Nat

export_typescript Point
  r"A point by its coordinate $\bar{c}$, which keeps every backslash as written."
  (coordinate
    r"The coordinate of the point.")

/--
info: (some { label := "Section 4", work := `Falkara.References.Checks.work },
 some { label := "Section 4.1", work := `Falkara.References.Checks.work },
 some "A point by its coordinate $\\bar{c}$, which keeps every backslash as written.",
 some "The coordinate of the point.")
-/
#guard_msgs in
#eval show Lean.CoreM (Option Citation.Item × Option Citation.Item × Option String ×
    Option String) from do
  let environment ← Lean.getEnv
  return (Citation.citationOf? environment ``Point,
    Citation.citationOf? environment ``Point.coordinate,
    ExportTypeScript.commentOf? environment ``Point,
    (ExportTypeScript.fieldClauseOf? environment ``Point `coordinate).bind (·.comment))

/-- The structure whose field takes the name of a role and whose derived functions the checks
comment under every role. -/
structure Form where
  /-- The schema of the form. -/
  schema : Nat

export_typescript Form
  r"A form by its schema."
  (schema
    r"The schema that the form follows.")
  schema
    r"A schema of a form, which decodes the schema that the form follows."
  constructor
    r"Creates a form from its schema $\bar{s}$, which keeps every backslash as written."
  primitiveConstructor
    r"Creates a form of any kind from its fields."
  guard
    r"Tells whether a value is a form."
  axioms
    r"Gives the axioms of a form as predicates."
  instance
    r"Gives the instance of a form."

/--
info: (some "The schema that the form follows.", some "A schema of a form, which decodes the schema that the form follows.",
  some "Creates a form from its schema $\\bar{s}$, which keeps every backslash as written.",
  some "Creates a form of any kind from its fields.", some "Tells whether a value is a form.",
  some "Gives the axioms of a form as predicates.", some "Gives the instance of a form.", none)
-/
#guard_msgs in
#eval show Lean.CoreM (Option String × Option String × Option String × Option String ×
    Option String × Option String × Option String × Option String) from do
  let environment ← Lean.getEnv
  return ((ExportTypeScript.fieldClauseOf? environment ``Form `schema).bind (·.comment),
    ExportTypeScript.derivedCommentOf? environment ``Form .schema,
    ExportTypeScript.derivedCommentOf? environment ``Form .constructor,
    ExportTypeScript.derivedCommentOf? environment ``Form .primitiveConstructor,
    ExportTypeScript.derivedCommentOf? environment ``Form .guard,
    ExportTypeScript.derivedCommentOf? environment ``Form .axioms,
    ExportTypeScript.derivedCommentOf? environment ``Form .instance,
    ExportTypeScript.derivedCommentOf? environment ``Point .constructor)

/-- error: `constructor` takes one comment alone. -/
#guard_msgs in
export_typescript unmarkedDeclaration
  r"The declaration that the checks leave unmarked."
  constructor
    r"Creates the declaration."
  constructor
    r"Creates the declaration once more."

/-- error: `schema` stands before `constructor`, as the comments take the order `schema`, `constructor`, `primitiveConstructor`, `guard`, `effectConstructor`, `axioms`, `instance`, and `effect`. -/
#guard_msgs in
export_typescript unmarkedDeclaration
  r"The declaration that the checks leave unmarked."
  constructor
    r"Creates the declaration."
  schema
    r"A schema of the declaration."

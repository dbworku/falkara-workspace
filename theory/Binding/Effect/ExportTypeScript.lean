/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public meta import Binding.Effect.Export
public meta import Lean.Elab.Command
public import Lean.Meta.Basic

import Binding.Effect.Export
import Lean.Structure
-- The documentation records its example of the command by the code block of Mathlib.
meta import Mathlib.Util.VersoRoles -- shake: keep

/-!
# Export TypeScript

The module defines the command {lit}`export_typescript`, which gives a declaration of the theory
the declaration that the translator writes as TypeScript, as

```code lean
export_typescript Falkara.Presentation.Chromaticity
  r"A property of a color stimulus that its chromaticity coordinates $x$ and $y$ define."
  (x
    r"The quotient of the tristimulus value $X$ and the sum $X + Y + Z$.")
  (y
    r"The quotient of the tristimulus value $Y$ and the sum $X + Y + Z$.")
  schema
    r"A schema that decodes a chromaticity from its coordinates $x$ and $y$."
  constructor
    r"Creates a chromaticity from its coordinates $x$ and $y$ without checking them."
```

with the declaration, the documentation comment that it takes in TypeScript as a raw string literal,
a clause for every binder or field with the name that it takes there, as {lit}`(V → "State")`,
where it is another than its own, and its documentation comment, then, for every function that the
translator derives from the declaration, the word of its role, {lit}`schema`, {lit}`constructor`,
{lit}`primitiveConstructor`, {lit}`guard`, {lit}`effectConstructor`, {lit}`axioms`,
{lit}`instance`, or {lit}`effect`, in that order, and the documentation comment that the function
takes in TypeScript, where {lit}`primitiveConstructor` is the constructor that builds every value
of a bundled structure that no other declaration labels and of every bundled structure that
applies it, {lit}`guard` the function that tells such a value, {lit}`effectConstructor` the
constructor of a kind of system in a monad at the monad of Effect, and {lit}`effect` a function in
a monad at the monad of Effect. In short, the command takes the form

```
export_typescript <declaration> <comment>
  (<binder> [→ <name>] [<comment>])*
  (<role> <comment>)*
```

with brackets around what a declaration may leave out and {lit}`*` after what it may repeat,
{lit}`<comment>` a raw string literal, {lit}`<name>` a string, and {lit}`<role>` one of
{lit}`schema`, {lit}`constructor`, {lit}`primitiveConstructor`, {lit}`guard`,
{lit}`effectConstructor`, {lit}`axioms`, {lit}`instance`, and {lit}`effect`, in that order.

## Implementation Notes

The command gives a declaration its counterpart in TypeScript by hand rather than every declaration
of a library, so a declaration that the theory alone needs, such as a data table licensed otherwise
than the packages, stays out of the packages. It lies in a module of the binding apart from the
module of the theory that declares the declaration, so the theory names no target, and it resolves
the declaration and checks every clause against the binders and the fields of the declaration as
the module compiles, so a renamed binder or a declaration that no module declares fails to
elaborate.

A type parameter or a field takes in TypeScript the term that names what it is, such as
{lit}`State` for the carrier of a coalgebra, {lit}`Endofunctor` for its functor, or
{lit}`structure` for its structure, rather than the letter or the abbreviation that the mathematics
gives it, such as {lit}`V`, {lit}`F`, or {lit}`str`, as the packages lie a layer above Effect,
whose own modules name a type lambda {lit}`F`. A clause that names no name keeps the name of the
binder or the field.

Every declaration and every field that TypeScript writes takes its comment from the command, which
requires the comment of the declaration, and never from the documentation comment of the theory, as
the theory speaks of mathematics and TypeScript to the developers who use Effect, even where the two
comments say the same. A comment in TypeScript is a raw string literal rather than a documentation
comment of Lean, so it reads as the text that the translator writes into another language rather
than as the documentation of Lean code, and keeps every backslash of a formula unescaped; the syntax
refuses an ordinary string literal there, which would escape them. A comment in TypeScript cites no
work of its own, as it speaks in the terms of a developer rather than of a work, and the item that
the attribute {lit}`counterpart` gives the declaration gives the developer the source of the
declaration.

A function that the translator derives from a declaration, such as the constructor of a structure,
takes its comment from the command as the declaration does, under the word of its role, as a person
tells a developer what the function does and a sentence that the translator composes from the names
of the declaration tells only what its type already names. A role takes one comment alone, and the
comments take the order that the translator writes their functions in, so every declaration lists
them alike. The command records a comment under any role, and the translator, which alone knows the
functions it derives from a declaration, refuses a declaration that lacks the comment of one of them
or gives a comment that no function takes. The words of the roles but {lit}`instance` are no
keywords, so a binder or a field of such a name still takes a clause, and a comment of a role
stands after the last clause without parentheses.

The clauses of a structure of Mathlib lie on the declaration of the theory that labels it, such as
{lit}`Coalgebra` for {lit}`CategoryTheory.Endofunctor.Coalgebra`, as the label is what the theory
writes as TypeScript, so the translator finds the clauses of a field by the label of its structure.

A label that no other declaration labels the structure of, such as {lit}`Coalgebra`, takes the
comments of a primitive constructor and of a guard, as Effect writes a value that holds functions,
such as a schedule, by one constructor that gives it a brand and {lit}`pipe`, which every other
constructor calls, and tells it by the brand alone; every bundled structure that applies the
label, such as a Mealy machine, is built by the primitive constructor of the label, so it takes
neither.

The command runs while a module compiles, so it lies in a meta section, and it writes into the
record of {module}`Binding.Effect.Export`, which it imports at both phases.
-/

public meta section

namespace Falkara.ExportTypeScript

/-- Gives the structure that a functor gives at every object and its fields, such as {name}`Prod`
with {name}`Prod.fst` and {name}`Prod.snd` for the product that the functor of binary products
gives, where it gives one, following the functors that a curried functor gives, with at most as
many steps as the fuel. -/
def objectFieldsOf : (fuel : Nat) → (functor type : Lean.Expr) → Lean.MetaM (List Lean.Name)
  | 0, _, _ => return []
  | fuel + 1, functor, type => do
  let type ← Lean.Meta.whnfR type
  let .const `CategoryTheory.Functor levels := type.getAppFn | return []
  Lean.Meta.withLocalDeclD `object (type.getArg! 0) fun object ↦ do
    let image := Lean.mkAppN (.const `CategoryTheory.Functor.obj levels)
      (type.getAppArgs ++ #[functor, object])
    let imageType ← Lean.Meta.inferType image
    if (← Lean.Meta.whnfR imageType).isAppOf `CategoryTheory.Functor then
      return ← objectFieldsOf fuel image imageType
    let .const structureName _ := (← Lean.Meta.whnfD image).getAppFn | return []
    let environment ← Lean.getEnv
    return if Lean.isStructure environment structureName then
      structureName :: (Lean.getStructureFields environment structureName).toList
    else []

/-- Gives the names that a declaration binds: the binders of its type, its fields and those of the
structure that it labels, the object that its definition names where its type is a functor, such as
{lit}`X` of {lit}`CategoryTheory.Limits.Types.binaryProductFunctor`, which maps every type
{lit}`X` to a functor, and the structure that the functor gives at every object with its fields,
such as {name}`Prod` with {name}`Prod.fst` and {name}`Prod.snd` for the product that the functor
gives. -/
def bindersOf (declaration : Lean.Name) : Lean.MetaM (List Lean.Name) := do
  let information ← Lean.getConstInfo declaration
  let environment ← Lean.getEnv
  let labelled := match information.value? with
    | some (.const name _) => [declaration, name]
    | _ => [declaration]
  let fields := labelled.flatMap fun structureName ↦
    if Lean.isStructure environment structureName then
      (Lean.getStructureFieldsFlattened environment structureName).toList
    else []
  -- The definition gives the object of a functor as a function, whose binder names the object.
  let objects ← Lean.Meta.forallTelescope information.type fun arguments body ↦ do
    let body ← Lean.Meta.whnfR body
    let .const `CategoryTheory.Functor levels := body.getAppFn | return []
    let functor := Lean.mkAppN (.const declaration (information.levelParams.map .param)) arguments
    let .lam name .. ← Lean.Meta.whnfD (Lean.mkAppN (.const `CategoryTheory.Functor.obj levels)
        (body.getAppArgs.push functor)) | return []
    return [name]
  -- A functor names the structure that it gives and its fields, such as the product of a functor of
  -- binary products, through at most two functors, as a curried functor gives a functor in turn.
  let objectFields ← Lean.Meta.forallTelescope information.type fun arguments body ↦
    objectFieldsOf 2
      (Lean.mkAppN (.const declaration (information.levelParams.map .param)) arguments) body
  return information.type.getForallBinderNames ++ fields ++ objects ++ objectFields

/-- Passes where a raw string literal follows and fails otherwise, reading nothing, so that a
comment in TypeScript is a raw string literal and never an ordinary one. -/
def rawStringAheadFn : Lean.Parser.ParserFn := fun context state ↦
  if context.get state.pos == 'r' then state else state.mkError "raw string literal"

/-- The parser that passes where a raw string literal follows, reading nothing. -/
def rawStringAhead : Lean.Parser.Parser := { fn := rawStringAheadFn }

/-- The formatter of {name}`rawStringAhead`, which writes nothing, as the parser reads nothing. -/
@[combinator_formatter rawStringAhead]
def rawStringAhead.formatter : Lean.PrettyPrinter.Formatter := pure ()

/-- The parenthesizer of {name}`rawStringAhead`, which adds nothing, as the parser reads nothing. -/
@[combinator_parenthesizer rawStringAhead]
def rawStringAhead.parenthesizer : Lean.PrettyPrinter.Parenthesizer := pure ()

/-- The syntax of a documentation comment in TypeScript, a raw string literal, which reads as the
text that the translator writes into TypeScript rather than as the documentation of Lean code, and
keeps every backslash of its formulas as written. -/
syntax typeScriptComment := rawStringAhead str

/-- The syntax of a clause of a binder or a field in TypeScript, with the name that it takes there
where it is another than its own, and its documentation comment. -/
syntax typeScriptClause := "(" ident (" → " str)? (ppSpace typeScriptComment)? ")"

/-- The syntax of the word that names the role of a function that the translator derives from a
declaration, such as its constructor. -/
syntax derivedRole := &"schema" <|> &"constructor" <|> &"primitiveConstructor" <|> &"guard" <|>
  &"effectConstructor" <|> &"axioms" <|> "instance" <|> &"effect"

/-- The syntax of the documentation comment in TypeScript of a function that the translator derives
from a declaration, after the word of its role. -/
syntax derivedComment := derivedRole ppSpace typeScriptComment

/-- The syntax of the counterpart of a declaration in TypeScript: the declaration, the documentation
comment that it takes there, the clauses of its binders and fields, and the comments of the
functions that the translator derives from it. -/
syntax (name := exportTypeScript) "export_typescript " ident ppSpace typeScriptComment
  (ppSpace typeScriptClause)* (ppSpace derivedComment)* : command

/-- Gives the text of a documentation comment in TypeScript, the contents of its raw string
literal. -/
def textOf (comment : Lean.TSyntax ``typeScriptComment) : String :=
  (⟨comment.raw[0]⟩ : Lean.StrLit).getString

/-- The command that gives a declaration its counterpart in TypeScript, refusing a name that names
no declaration, a declaration whose counterpart in TypeScript the binding gives already, a name
that the declaration does not bind, a clause with neither a name nor a comment, a second clause of
one binder or field, a second comment of one role, and a comment out of the order of the roles. -/
@[command_elab exportTypeScript]
def elaborateExport : Lean.Elab.Command.CommandElab := fun command ↦ do
  let `(export_typescript $identifier:ident $comment:typeScriptComment $clauses*
      $derivedComments:derivedComment*) := command
    | Lean.Elab.throwUnsupportedSyntax
  -- The export records the name of its declaration alone, so no public declaration depends on it.
  Lean.Elab.Command.liftTermElabM <| Lean.withoutExporting do
  let declaration ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo identifier
  -- An export records the name of its declaration alone, which `lake shake` sees in no constant.
  Lean.recordExtraModUseFromDecl declaration (isMeta := false)
  if isExported (← Lean.getEnv) declaration then
    Lean.throwErrorAt identifier m!"`{declaration}` has a counterpart in TypeScript already."
  let binders ← bindersOf declaration
  let clauses ← clauses.toList.mapM fun (clause : Lean.TSyntax ``typeScriptClause) ↦ do
    let `(typeScriptClause| ($binder:ident $[→ $name?]? $[$fieldComment?]?)) := clause
      | Lean.throwErrorAt clause "A clause in TypeScript takes a binder or a field, the name that \
          it takes there, and its comment."
    unless binders.contains binder.getId do
      Lean.throwErrorAt binder m!"`{binder.getId}` is neither a binder nor a field of \
        `{declaration}`."
    if name?.isNone && fieldComment?.isNone then
      Lean.throwErrorAt clause m!"The clause of `{binder.getId}` takes a name or a comment in \
        TypeScript."
    return ({
      binder := binder.getId
      name := (name?.map (·.getString)).getD binder.getId.toString
      comment := fieldComment?.map textOf } : Clause)
  let derived ← derivedComments.toList.mapM fun (derivedComment : Lean.TSyntax ``derivedComment) ↦ do
    let `(derivedComment| $word:derivedRole $text:typeScriptComment) := derivedComment
      | Lean.throwErrorAt derivedComment "A comment of a function that the translator derives \
          takes the word of its role and its text."
    -- The syntax of a role holds its word in a node of the word alone.
    let some role := Derived.order.find? (·.word == word.raw[0][0].getAtomVal)
      | Lean.throwErrorAt word "A role is one of `schema`, `constructor`, \
          `primitiveConstructor`, `guard`, `effectConstructor`, `axioms`, `instance`, and \
          `effect`."
    return (word, role, textOf text)
  -- The comments take the order that the translator writes their functions in, so every
  -- declaration lists them alike.
  derived.zipIdx.forM fun ((word, role, _), index) ↦ do
    let earlier := (derived.take index).map (·.2.1)
    if earlier.contains role then
      Lean.throwErrorAt word m!"`{role.word}` takes one comment alone."
    let position := Derived.order.idxOf
    if let some later := earlier.find? (position · > position role) then
      Lean.throwErrorAt word m!"`{role.word}` stands before `{later.word}`, as the comments take \
        the order `schema`, `constructor`, `primitiveConstructor`, `guard`, \
        `effectConstructor`, `axioms`, `instance`, and `effect`."
  let named := clauses.map (·.binder)
  if named.eraseDups.length != named.length then
    Lean.throwError "A binder or a field takes one clause alone."
  Lean.modifyEnv (exportExtension.addEntry · {
    declaration
    comment := textOf comment
    clauses
    derived := derived.map fun (_, role, text) ↦ (role, text) })

end Falkara.ExportTypeScript

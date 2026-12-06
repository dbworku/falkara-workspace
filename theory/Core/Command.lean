/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public meta import Lean.Elab.Command
import Lean.Parser.Term

/-!
# Command

The module defines the command {lit}`vocabulary`, which gives an inductive type whose constructors
take no arguments the list of its values and the word of every value, as {lit}`vocabulary Former`
declares {lit}`Former.all`, every value in the order of its declaration, and {lit}`Former.word`, the
name of the constructor of every value.

## Implementation Notes

The command writes both as ordinary definitions, a list of the constructors and a match on them,
which the kernel reduces as it reduces a definition written out, so that the words and the values
stay one to one without a second list to keep beside the type.
-/

public meta section

namespace Translator.Core

/-- The syntax of the command that gives an inductive type the list of its values and the word of
every value. -/
syntax (name := vocabularyCommand) "vocabulary " ident : command

/-- The command that gives an inductive type the list of its values and the word of every value,
refusing a type that is no inductive type or that has a constructor that takes an argument. -/
@[command_elab vocabularyCommand]
def elaborateVocabulary : Lean.Elab.Command.CommandElab := fun command ↦ do
  let `(vocabulary $type:ident) := command | Lean.Elab.throwUnsupportedSyntax
  let name ← Lean.Elab.Command.liftCoreM (Lean.Elab.realizeGlobalConstNoOverloadWithInfo type)
  let some (.inductInfo information) := (← Lean.getEnv).find? name
    | Lean.throwErrorAt type m!"`{name}` is no inductive type."
  unless information.numIndices == 0 && information.numParams == 0 &&
      (← information.ctors.allM fun constructor ↦ do
        return ((← Lean.getConstInfo constructor).type.getForallBinderNames.isEmpty)) do
    Lean.throwErrorAt type m!"`{name}` has a constructor that takes an argument."
  let identifier := fun (suffix : Lean.Name) ↦ Lean.mkIdent (`_root_ ++ name ++ suffix)
  let values := information.ctors.toArray.map fun constructor ↦ Lean.mkIdent constructor
  let alternatives ← information.ctors.toArray.mapM fun constructor ↦
    `(Lean.Parser.Term.matchAltExpr|
      | $(Lean.mkIdent constructor) => $(Lean.quote constructor.getString!))
  Lean.Elab.Command.elabCommand (← `(
    /-- Every value, in the order of its declaration. -/
    def $(identifier `all) : List $(Lean.mkIdent name) := [$values,*]
    /-- Gives the word that names a value, the name of its constructor. -/
    def $(identifier `word) : $(Lean.mkIdent name) → String $alternatives:matchAlt*))

end Translator.Core

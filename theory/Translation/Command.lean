/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public meta import Lean.Elab.Command
public meta import Translation.Rule

import Lean.Message
import Translation.Rule

/-!
# Command

The module defines the command {lit}`translation_rule`, which gives a constant of Lean a rule of a
translator, and the command {lit}`translation_vector`, which gives a primitive or a function of the
theory a vector, as

```
translation_rule Rat 0 type rational
translation_rule HAdd.hAdd 6 at Rat primitive rationalAdd
translation_rule Prod.mk 4 structural pair
translation_rule Functor.map 6 at parameter primitive monadMap
translation_rule Falkara.Simulation.MealyMachine.series 8 combinator series
translation_vector rationalAdd Checks.sumOfHalves
translation_vector Falkara.Simulation.MealyMachine.series Checks.doubleThenAccumulate
```

with the constant, the number of arguments that an application of it takes, after {lit}`at` the
constant that its first argument names, or {lit}`parameter` for a first argument that is a
parameter, where the rule holds there alone, and the action of the rule: {lit}`type` with the word
of a former, {lit}`structural` with the word of a structural part, {lit}`primitive` with the word of
a primitive, {lit}`combinator` with the word of a combinator, {lit}`erase` with the index of the
argument that the application stands for, or {lit}`unfold`. A vector takes the words of its
primitives, or functions of the theory, and a closed declaration of the theory, which applies each
function, the equation of an instance, {lit}`translation_instance`, a functor and the theorem that
states its action on a morphism at a value, the sample of a functor that takes functors,
{lit}`translation_sample`, the functor and a declaration that applies it to functors with instances,
and the equation of a value, {lit}`translation_value`, a closed declaration and the theorem that
states it equal to a closed term.

## Implementation Notes

The commands resolve every constant while the module compiles, so a misspelt constant fails to
elaborate rather than leave a rule that no application ever meets.

A rule refuses a number of arguments beyond the binders of the type of its constant, and an erasure
of an argument beyond the number of arguments, so an application that the rule names can take the
arguments it reads.

A vector reads every identifier before its last as the word of a primitive where it is one and as a
constant otherwise, as a word names no constant of the theory and a function is named by its whole
name, and a vector of a function refuses a declaration whose value never names the function, so
every vector of a function applies it.

The commands run while a module compiles, so they lie in a meta section, and they write into the
record of {module}`Translation.Rule`, which they import at both phases.
-/

public meta section

namespace Falkara.TranslationRule

/-- The syntax of the action of a rule: a former, a structural part, a primitive, or a combinator by
its word, the erasure of an application to the argument at an index, or the unfolding of the
definition of the constant. -/
syntax translationAction := (&"type" ident) <|> (&"structural" ident) <|> (&"primitive" ident) <|>
  (&"combinator" ident) <|> (&"erase" num) <|> &"unfold"

/-- The syntax of where a rule holds: at a first argument that is a parameter, or at one that a
constant names. -/
syntax translationDomain := (&"parameter") <|> ident

/-- The syntax of a rule of a translator: its constant, the number of arguments that an application
of it takes, where it holds where it holds at one domain alone, and its action. -/
syntax (name := translationRule) "translation_rule " ident ppSpace num
  (" at " translationDomain)? ppSpace translationAction : command

/-- The syntax of a vector: the words of primitives or functions of the theory, and a closed
declaration that is the vector of each. -/
syntax (name := translationVector) "translation_vector " (ident ppSpace)+ : command

/-- The syntax of the equation of an instance: the functor and the theorem that states its action
on a morphism at a value. -/
syntax (name := translationInstance) "translation_instance " ident ppSpace ident : command

/-- The syntax of the sample of a functor that takes functors: the functor and the declaration that
applies it to functors with instances. -/
syntax (name := translationSample) "translation_sample " ident ppSpace ident : command

/-- The syntax of the equation of a value: the closed declaration and the theorem that states its
value. -/
syntax (name := translationValue) "translation_value " ident ppSpace ident : command

/-- Gives the constant that an identifier names, recording the module of the constant as one that
the module of the command uses, or fails where the identifier names no constant. -/
def constantOf (identifier : Lean.Ident) : Lean.Elab.Command.CommandElabM Lean.Name :=
  Lean.Elab.Command.liftCoreM do
    let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo identifier
    -- A rule records the name of its constant alone, which `lake shake` sees in no constant.
    Lean.recordExtraModUseFromDecl name (isMeta := false)
    return name

/-- Gives the value of a vocabulary that a word names, or fails with the words of the vocabulary. -/
def wordOf {α : Type} (kind : String) (all : List α) (word : α → String) (identifier : Lean.Ident) :
    Lean.Elab.Command.CommandElabM α := do
  let text := identifier.getId.toString
  match all.find? (word · == text) with
  | some value => return value
  | none => Lean.throwErrorAt identifier m!"`{text}` is no {kind}, as the {kind}s are \
      {", ".intercalate (all.map fun value ↦ s!"`{word value}`")}."

/-- Gives the action that the syntax of an action names, or fails with the reason. -/
def actionOf (action : Lean.TSyntax ``translationAction) :
    Lean.Elab.Command.CommandElabM Translation.Action :=
  -- The syntax of an action holds its keyword and its argument in a node of the two alone, as the
  -- keywords are no tokens that a quotation tells apart.
  let argument := action.raw[0][1]
  match action.raw[0][0].getAtomVal, argument.isIdent, argument.isNatLit? with
  | "type", true, _ =>
    .type <$> wordOf "former" Translator.Core.Former.all Translator.Core.Former.word ⟨argument⟩
  | "structural", true, _ =>
    .structural <$> wordOf "structural part" Translator.Core.Structural.all
      Translator.Core.Structural.word ⟨argument⟩
  | "primitive", true, _ =>
    .primitive <$>
      wordOf "primitive" Translator.Core.Primitive.all Translator.Core.Primitive.word ⟨argument⟩
  | "combinator", true, _ =>
    .combinator <$>
      wordOf "combinator" Translator.Core.Combinator.all Translator.Core.Combinator.word ⟨argument⟩
  | "erase", _, some kept => pure (.erase kept)
  | "unfold", _, _ => pure .unfold
  | _, _, _ => Lean.throwErrorAt action "An action is a former, a structural part, a primitive, a \
      combinator, an erasure, or an unfolding."

/-- The command that gives a constant a rule of a translator, refusing a name that names no
constant, a number of arguments beyond the binders of the type of the constant, an erasure of an
argument beyond the number of arguments, and a second rule of one constant at one number of
arguments and one type. -/
@[command_elab translationRule]
def elaborateRule : Lean.Elab.Command.CommandElab := fun command ↦ do
  let `(translation_rule $constant:ident $arity:num $[at $domain?]? $action:translationAction) :=
      command
    | Lean.throwErrorAt command "A rule takes a constant, its number of arguments, where it holds \
        where it holds at one domain alone, and its action."
  let name ← constantOf constant
  -- The syntax of a domain holds the word `parameter` as an atom and a constant as an identifier.
  let domain ← match domain? with
    | none => pure Translation.Domain.every
    | some domain =>
      if domain.raw[0].isIdent then Translation.Domain.constant <$> constantOf ⟨domain.raw[0]⟩
      else pure .parameter
  let action ← actionOf action
  let some information := (← Lean.getEnv).find? name
    | Lean.throwErrorAt constant m!"`{name}` is no constant."
  let binders := information.type.getForallBinderNames.length
  if arity.getNat > binders then
    Lean.throwErrorAt arity m!"`{name}` takes at most {binders} arguments, as its type binds no \
      more."
  if let .erase kept := action then
    unless kept < arity.getNat do
      Lean.throwErrorAt command m!"An erasure keeps one of the {arity.getNat} arguments of the \
        application, so its index lies below {arity.getNat}."
  let rule : Translation.Rule := { constant := name, arity := arity.getNat, domain, action }
  if (Translation.rulesOf (← Lean.getEnv)).any fun other ↦
      other.constant == rule.constant && other.arity == rule.arity && other.domain == rule.domain
  then
    Lean.throwErrorAt constant m!"`{name}` has a rule at {arity.getNat} arguments already."
  Lean.modifyEnv (Translation.translationExtension.addEntry · (.rule rule))

/-- The command that gives primitives or functions of the theory a vector, refusing an identifier
that names neither a primitive nor a constant, a name that names no constant, and a declaration
whose value never names a function. -/
@[command_elab translationVector]
def elaborateVector : Lean.Elab.Command.CommandElab := fun command ↦ do
  let `(translation_vector $identifiers:ident*) := command | Lean.Elab.throwUnsupportedSyntax
  let some declaration := identifiers.back? | Lean.Elab.throwUnsupportedSyntax
  if identifiers.size < 2 then
    Lean.throwErrorAt command "A vector takes primitives or functions and a closed declaration."
  let declarationName ← constantOf declaration
  for subject in identifiers.pop do
    match Translator.Core.Primitive.all.find? (·.word == subject.getId.toString) with
    | some primitive =>
      Lean.modifyEnv (Translation.translationExtension.addEntry ·
        (.vector { primitive, declaration := declarationName }))
    | none =>
      let function ← try constantOf subject catch _ =>
        Lean.throwErrorAt subject m!"`{subject.getId}` is neither the word of a primitive nor a \
          constant."
      unless ((← Lean.getEnv).find? declarationName).any fun information ↦
          information.value?.any fun value ↦ (value.find? (·.isConstOf function)).isSome do
        Lean.throwErrorAt declaration m!"`{declarationName}` is no vector of `{function}`, as its \
          value never names `{function}`."
      Lean.modifyEnv (Translation.translationExtension.addEntry ·
        (.functionVector { function, declaration := declarationName }))

/-- The command that gives a functor the equation of its instance, refusing a name that names no
constant, an equation that is no theorem, and a second equation of one functor. -/
@[command_elab translationInstance]
def elaborateInstance : Lean.Elab.Command.CommandElab := fun command ↦ do
  let `(translation_instance $functor:ident $equation:ident) := command
    | Lean.throwErrorAt command "An equation of an instance takes a functor and a theorem."
  let functor ← constantOf functor
  let equationName ← constantOf equation
  unless (← Lean.getEnv).find? equationName matches some (.thmInfo _) do
    Lean.throwErrorAt equation m!"`{equationName}` is no theorem."
  if (Translation.instanceEquationOf? (← Lean.getEnv) functor).isSome then
    Lean.throwErrorAt command m!"`{functor}` has an equation of its instance already."
  Lean.modifyEnv (Translation.translationExtension.addEntry ·
    (.instanceEquation { functor, equation := equationName }))

/-- The command that gives a functor that takes functors its sample, refusing a name that names no
constant, a sample that is no definition or whose value applies another functor, and a second
sample of one functor. -/
@[command_elab translationSample]
def elaborateSample : Lean.Elab.Command.CommandElab := fun command ↦ do
  let `(translation_sample $functor:ident $sample:ident) := command
    | Lean.throwErrorAt command "A sample takes a functor and a declaration."
  let functor ← constantOf functor
  let sampleName ← constantOf sample
  let some (.defnInfo information) := (← Lean.getEnv).find? sampleName
    | Lean.throwErrorAt sample m!"`{sampleName}` is no definition."
  let head ← Lean.Elab.Command.liftTermElabM
    (Lean.Meta.lambdaTelescope information.value fun _ body ↦ pure body.getAppFn)
  unless head.isConstOf functor do
    Lean.throwErrorAt sample m!"`{sampleName}` is no sample of `{functor}`, as its value applies \
      another functor."
  if (Translation.instanceSampleOf? (← Lean.getEnv) functor).isSome then
    Lean.throwErrorAt command m!"`{functor}` has a sample already."
  Lean.modifyEnv (Translation.translationExtension.addEntry ·
    (.instanceSample { functor, sample := sampleName }))

/-- The command that gives a closed declaration the equation of its value, refusing a name that
names no constant, an equation that is no theorem, a statement that is no equality of the
declaration and a closed term, and a second equation of one declaration. -/
@[command_elab translationValue]
def elaborateValue : Lean.Elab.Command.CommandElab := fun command ↦ do
  let `(translation_value $value:ident $equation:ident) := command
    | Lean.throwErrorAt command "An equation of a value takes a declaration and a theorem."
  let value ← constantOf value
  let equationName ← constantOf equation
  let some (.thmInfo information) := (← Lean.getEnv).find? equationName
    | Lean.throwErrorAt equation m!"`{equationName}` is no theorem."
  -- A statement without binders is closed, so its right side is a closed term.
  unless information.type.eq?.any (·.2.1.isConstOf value) do
    Lean.throwErrorAt equation m!"`{equationName}` states no value of `{value}`, as it is no \
      equality of `{value}` and a closed term."
  if (Translation.valueEquationOf? (← Lean.getEnv) value).isSome then
    Lean.throwErrorAt command m!"`{value}` has an equation of its value already."
  Lean.modifyEnv (Translation.translationExtension.addEntry ·
    (.valueEquation { value, equation := equationName }))

end Falkara.TranslationRule

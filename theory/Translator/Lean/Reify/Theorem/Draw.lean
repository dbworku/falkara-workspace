/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module


public import Core.Specification
public import Lean.Meta.Basic
public import Translation.Rule

import Translator.Fresh
import Translator.Lean.Reify.Declaration
import Translator.Lean.Term.Shape

/-!
# Draw

The module defines the data that a test draws for a variable of a theorem of the theory, as the
reading of the theorem reads them from the type of the variable, with the hypothesis that the
variable states, and the failure, the requirements, and the value of a type of a computation of the
monad of Effect.

## Implementation Notes

A test draws a type variable and the state space of a system that is a variable at three values, a
function from a type variable as the table of its three values, a record or a tuple for a product,
an option and a result for an option and a coproduct of data, nothing for the type of one value, the
schema of a structure of data, a stream as a prefix of it, and a system as the table of its
structure, so the reading draws the data from the type of a variable, as
{name}`Translator.Lean.normalizedOf` reads it.

A morphism of the category of types is drawn as a function whose parameter takes the name of its
domain where its domain is a type parameter whose name is a word, as a type of the theory names it,
and the name {lit}`value` otherwise.
-/

public section

namespace Translator.Lean

open Falkara

/-- Gives the failure, the requirements, and the value of a type of a computation of the monad of
Effect, as the theory states it, by the declaration that states the monad of Effect, or as it
unfolds, {lit}`ReaderT R (Except E) X`, where the type is one. -/
def computationOf? (rules : List Translation.Rule) (type : Lean.Expr) :
    Lean.MetaM (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
  match type with
  | .app (.app (.app (.const head _) first) second) value =>
    if (← effectLabelOf? rules) == some head then return some (first, second, value)
    match second with
    | .app (.const except _) failure =>
      return if Translation.formerOf? rules head == some .reader &&
        Translation.formerOf? rules except == some .except then some (failure, first, value)
        else none
    | _ => return none
  | _ => return none

/-- Gives the data that a test draws for a value of a type, as {name}`normalizedOf` reads the type,
or refuses with the reason where the type has none or the fuel runs out. -/
def drawOf (rules : List Translation.Rule) (packageNamespace : Lean.Name) :
    Nat → Lean.Expr → (used : List String := []) → Lean.MetaM Core.Draw
  | 0, type, _ => Lean.throwError (Refusal.render (.fuel type))
  | fuel + 1, type, used => do
    let environment ← Lean.getEnv
    -- A part of an option, a tuple, or a result is data alone, as a schema draws them.
    let dataOf := fun (part : Lean.Expr) ↦ do
      let draw ← drawOf rules packageNamespace fuel part used
      if draw.reads then Lean.throwError (Refusal.render (.drawnFunctionInData type))
      return draw
    -- An object that is a structure whose fields the declaration of its functor names takes a
    -- record, as a type of the theory takes one.
    if let some record ← recordOf? rules type then
      return .record (← record.fields.mapM fun (_, name, fieldType) ↦ do
        return (name, ← drawOf rules packageNamespace fuel (← normalizedOf rules fieldType) used))
    if let some (domain, codomain) := morphismOf? rules type then
      let name ← match domain with
        | .fvar parameter => do
          let parameterName := (← parameter.getUserName).toString
          pure (if parameterName.all Char.isAlphanum then parameterName.decapitalize else "value")
        | _ => pure "value"
      unless domain.isFVar &&
          (← Lean.Meta.whnfR (← Lean.Meta.inferType domain)).isSort do
        Lean.throwError (Refusal.render (.drawnFunction type))
      let chosen := Core.freshName used name
      return .table [chosen] (← drawOf rules packageNamespace fuel codomain (chosen :: used))
    -- A computation of the monad of Effect, as the theory states it or as it unfolds, takes the
    -- result of the value that it fails with or gives.
    if let some (failure, _, value) ← computationOf? rules type then
      return .computation (← dataOf failure) (← drawOf rules packageNamespace fuel value used)
    match type with
    | .mdata _ inner => drawOf rules packageNamespace fuel inner used
    | .forallE .. =>
      let rec collect (seen : List String) (parameters : List String) :
          Nat → Lean.Expr → Lean.MetaM (List String × Lean.Expr)
        | 0, remaining => Lean.throwError (Refusal.render (.fuel remaining))
        | fuel + 1, .mdata _ inner => collect seen parameters fuel inner
        | fuel + 1, remaining@(.forallE name domain body _) => do
          if let .fvar parameter := domain then
            if (← Lean.Meta.whnfR (← parameter.getType)).isSort && !body.hasLooseBVars then
              let raw := name.eraseMacroScopes.toString
              let chosen := Core.freshName seen raw
              return ← collect (chosen :: seen) (parameters ++ [chosen]) fuel body
          if parameters.isEmpty then Lean.throwError (Refusal.render (.drawnFunction remaining))
          return (parameters, remaining)
        | _, remaining => return (parameters, remaining)
      let (parameters, result) ← collect used [] (fuel + 1) type
      return .table parameters
        (← drawOf rules packageNamespace fuel result (parameters ++ used))
    | .app (.const former _) element =>
      if Translation.formerOf? rules former == some .option then
        return .option (← dataOf element)
      undrawn rules type
    | .app (.app (.const former _) first) second =>
      match Translation.formerOf? rules former with
      | some .product => return .tuple (← dataOf first) (← dataOf second)
      | some .sum => return .result (← dataOf first) (← dataOf second)
      | _ => undrawn rules type
    | .const name _ =>
      match Translation.formerOf? rules name with
      | some .unit => return .unit
      | some .rational => return .rational
      | _ =>
        unless ExportTypeScript.isExported environment name &&
            (← kindOf name) matches .dataStructure do
          Lean.throwError (Refusal.render (.undrawnDeclaration name))
        testModuleOf name
        return .schema (← declarationReferenceOf packageNamespace name)
    | _ => undrawn rules type
where
  /-- Gives the three values of a type variable or of the state space of a system that is a
  variable, such as {lit}`machine.V`, or refuses where the type is neither. -/
  undrawn (rules : List Translation.Rule) (type : Lean.Expr) : Lean.MetaM Core.Draw := do
    if (← parameterObjectOf rules type).isSome then
      Lean.throwError (Refusal.render (.drawnMonadicSystem type))
    let environment ← Lean.getEnv
    let stateSpace := match type.getAppFn, type with
      | .const name _, .app _ (.fvar _) => (environment.getProjectionFnInfo? name).isSome
      | _, _ => false
    unless (type.isFVar || stateSpace) &&
        (← Lean.Meta.whnfR (← Lean.Meta.inferType type)).isSort do
      Lean.throwError (Refusal.render (.undrawnType type))
    return .values

/-- Gives the variable that a test draws for a binder of a theorem, with the hypothesis that it
states where it is one, or neither where it binds a type variable or an instance, or refuses with
the reason where it has no data or states no hypothesis that a test can skip the values of. -/
def variableOf (rules : List Translation.Rule) (packageNamespace name : Lean.Name)
    (statements : List Lean.Expr) (effect : Bool) (binder : Lean.Expr) :
    Lean.MetaM (Option Core.Variable × Option (Bool × Lean.Expr × Lean.Expr × Lean.Expr)) := do
  let environment ← Lean.getEnv
  let type ← Lean.Meta.inferType binder
  -- A type variable takes the three values that the test draws at, and an instance of a class on
  -- it constrains it, so neither is a variable of the test.
  if isParameterType rules type || (← Lean.Meta.isClass? type).isSome then
    return (none, none)
  if ← Lean.Meta.isProp type then
    return ← match type.getAppFn, type.getAppArgs.toList with
      | .const ``Ne _, [sides, left, right] => pure (none, some (false, sides, left, right))
      | .const ``Eq _, [sides, left, right] => pure (none, some (true, sides, left, right))
      | _, _ => Lean.throwError (Refusal.render (.noHypothesis type))
  let binderName ← binderNameOf binder
  if ["actual", "expected"].contains binderName then
    Lean.throwError (Refusal.render (.sideVariable name binderName))
  -- A natural number of a theorem in a monad is the count of the prefixes that it compares.
  if effect && type == .const ``Nat [] then return (some (.value binderName .count), none)
  let reduced ← Lean.Meta.whnfR type
  if let .app (.const stream _) element := type then
    if Translation.formerOf? rules stream == some .stream then
      -- A stream is drawn as a prefix of it, which has a first element where the theorem takes
      -- the first element of the stream.
      let elementDraw ← drawOf rules packageNamespace (fuelOf element) element
      if elementDraw.reads then Lean.throwError (Refusal.render (.drawnFunctionInData type))
      let headed := statements.any fun statement ↦ (statement.find? fun
        | .app (.app (.const head _) _) taken =>
          Translation.isStructural rules .head head && taken == binder
        | _ => false).isSome
      return (some (.stream binderName elementDraw headed), none)
  if let some structureName ← bundledOf reduced then
    let .const declaration _ := type.getAppFn
      | Lean.throwError (Refusal.render (.undrawnType type))
    unless ExportTypeScript.isExported environment declaration &&
        (← kindOf declaration) matches .bundled do
      Lean.throwError (Refusal.render (.undrawnDeclaration declaration))
    -- A system is drawn as the table of its structure, which its constructor reads.
    let (field, table) ← bundledFieldsOf rules reduced fun _ fields ↦ do
      match fields with
      | [(field, shape)] =>
        return (← fieldNameOf structureName field,
          ← drawOf rules packageNamespace (fuelOf shape) shape [s!"{binderName}Table", binderName])
      | _ => Lean.throwError (Refusal.render (.drawnSystemFields declaration))
    testModuleOf declaration
    return (some (.system binderName (← declarationReferenceOf packageNamespace declaration) field
      table effect), none)
  return (some (.value binderName
    (← drawOf rules packageNamespace (fuelOf type) type [binderName])), none)

end Translator.Lean

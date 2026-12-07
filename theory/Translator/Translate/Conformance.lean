/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Translator.Translate.Declaration -- shake: keep

import Translator.Target
import Translator.Target.Effect.Register
import Translator.Target.Effect.Vector
import TypeScript.Print

/-!
# Conformance

The module defines the conformance suite: the tests of every vector of the rules, which check every
rule of the translator that assumes a statement of Effect against the value that the kernel of Lean
computes, and the register of the assumptions, by {module}`Translator.Target.Effect.Register`, with
the versions of Lean and of Mathlib, which {lit}`lake-manifest.json` pins, and the audit of the
rules of Effect and of the functions that the binding exports, which refuses an assumption and a
function that no vector checks.

## Implementation Notes

Every function here computes a value of an environment and reads and writes no file, so a check
reaches it, and the program {lit}`translator` writes what they give.
-/

public section

namespace Translator

open Translator.Lean

/-- Gives every vector of the rules of the translator in the core, in the order of the primitives,
or fails with the reason where a vector has no term or no value. -/
def vectorsOf : Lean.MetaM (List Core.Vector) := do
  let environment ← Lean.getEnv
  Core.Primitive.all.flatMapM fun primitive ↦
    (Falkara.Translation.vectorsOf environment primitive).mapM fun vector ↦ do
      let (term, expected) ← vectorTermOf .anonymous vector.declaration
      return { primitive, term, expected }

/-- Gives every function of the theory that the binding exports, a declaration that is no theorem
and takes parameters, in the order of the exports. -/
def exportedFunctionsOf : Lean.MetaM (List Lean.Name) := do
  let environment ← Lean.getEnv
  (Falkara.ExportTypeScript.exportsOf environment).filterMapM fun exported ↦ do
    if environment.find? exported.declaration matches some (.thmInfo _) then return none
    return if (← kindOf exported.declaration) matches .function then some exported.declaration
      else none

/-- Gives the refusals of the audit of the rules of Effect and of the functions that the binding
exports, by the vectors that the records of the translation hold. -/
def auditOf : Lean.MetaM (List Refusal) := do
  let environment ← Lean.getEnv
  return Target.audit Effect.rule
    (fun primitive ↦ !(Falkara.Translation.vectorsOf environment primitive).isEmpty)
    (← exportedFunctionsOf)
    fun function ↦ !(Falkara.Translation.functionVectorsOf environment function).isEmpty

/-- Gives the file of the tests of every vector of the rules of the translator, or fails with the
reason where a vector has no test. -/
def vectorFileOf : Lean.MetaM String := do
  match (← vectorsOf).mapM Effect.lowerVector with
  | .ok tests =>
    return TypeScript.Module.print (Effect.vectorModuleOf
      "Written by the translator from the vectors of its rules, so every change by hand is lost \
        when the translator runs." tests)
  | .error refusal => Lean.throwError refusal.render

/-- Gives the tag and the commit of Mathlib that a manifest of Lake pins, from the text of the
manifest, where the manifest names Mathlib. -/
def mathlibOf? (manifest : String) : Option (String × String) := do
  let packages ← (Lean.Json.parse manifest).toOption.bind fun json ↦
    (json.getObjValAs? (Array Lean.Json) "packages").toOption
  let mathlib ← packages.find? fun package ↦
    (package.getObjValAs? String "name").toOption == some "mathlib"
  return (← (mathlib.getObjValAs? String "inputRev").toOption,
    ← (mathlib.getObjValAs? String "rev").toOption)

/-- Gives the register of the assumptions of the binding of Effect, given the tag and the commit of
Mathlib, with the model of an effect that the theory gives a counterpart, as its declaration applied
to its parameters, its value, and its comment joined into one paragraph, and every function that
the binding exports and whose constant the statement of no theorem that the binding exports names.
-/
def registerFileOf (mathlib : String × String) : Lean.MetaM String := do
  let environment ← Lean.getEnv
  let rules ← rulesOf
  let model ← match ← effectLabelOf? rules with
    | none => pure none
    | some name => do
      let some value := (environment.find? name).bind (·.value?) | pure none
      Lean.Meta.lambdaTelescope value fun binders body ↦ do
        let comment := (← Lean.Source.textWithoutSourcesOf? name).getD ""
        return some (" ".intercalate (name.toString :: (← binders.toList.mapM binderNameOf)),
          toString (← Lean.Meta.ppExpr body),
          " ".intercalate ((comment.trimAscii.copy.splitOn "\n").map (·.trimAscii.copy)))
  -- Every constant that the statement of a theorem that the binding exports names.
  let stated := (Falkara.ExportTypeScript.exportsOf environment).flatMap fun exported ↦
    match environment.find? exported.declaration with
    | some (.thmInfo theorem_) => theorem_.type.getUsedConstants.toList
    | _ => []
  return Effect.registerOf rules
    (fun primitive ↦ (Falkara.Translation.vectorsOf environment primitive).map (·.declaration))
    model ((← exportedFunctionsOf).filter (!stated.contains ·)) Lean.versionString mathlib


end Translator

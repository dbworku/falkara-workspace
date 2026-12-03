/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Design.Core
public import Translator.Refusal
public import TypeScript.Syntax

import Binding.Effect.Harness
import Palette.Primitive
import Translator.Target.Effect.Term
import TypeScript.Imports

/-!
# Program

The module defines the program of Effect that a design of the core takes, {lit}`<Name>.design.ts`,
or {lit}`<Name>.wiring.ts` for a diagram of signals, and its test, {lit}`<Name>.design.test.ts` or
{lit}`<Name>.wiring.test.ts`. The program binds the expression of the term of every box to an
exported constant by the name of its binding, after the boxes wired into it, and imports every
module of the package that the expressions name from the package by its name, such as
{lit}`import { MealyMachine } from '@falkara/simulation';`, as an application of the package does,
and every module of Effect by name. The test of {lit}`@effect/vitest` checks every box whose term is
a stream against the values that the kernel of Lean computes for the first elements of the term, as
a vector checks a rule, and imports the program as the namespace {lit}`Design`.

## Implementation Notes

The test checks that the program computes what the kernel of Lean computes for the terms of the
design, the chain from the design to the program, and not that the program is correct, as a prefix
of a stream is no proof of the stream. It names every function of Effect that runs a box by its
member of the harness of {module}`Binding.Effect.Harness`.
-/

public section

namespace Translator.Effect

/-- Gives the name of TypeScript that the term of a box binds to, the words of its id between
hyphens in camel case, such as {lit}`box1` for {lit}`box-1`, where the words give a name that is no
reserved word of JavaScript. -/
def bindingNameOf? (id : String) : Option String :=
  let name := TypeScript.camelCaseOf ((id.splitOn "-").filter (!·.isEmpty))
  match name.toList with
  | first :: rest =>
    if (first.isAlpha || first == '_' || first == '$') &&
        rest.all (fun character ↦ character.isAlphanum || character == '_' || character == '$') &&
        !TypeScript.reservedWords.contains name then some name
    else none
  | [] => none

/-- Gives the name of the package of a theory by the directory of the theory, which the program of
a design imports it by, such as {lit}`@falkara/simulation` for {lit}`Simulation`. -/
def packageNameOf (directoryOfTheory : String) : String :=
  s!"@falkara/{"-".intercalate (Palette.wordsOf directoryOfTheory |>.map String.toLower)}"

/-- Gives the header of the program of a design and of its test, given the name of the design. -/
def designHeaderOf (name : String) : String :=
  s!"Written by the design program from the design `{name}`, so every change by hand is lost when \
    the design program runs."

/-- Gives the expression of TypeScript that the term of a binding of a design takes, or refuses
where the rule of a primitive names an argument that an application does not give. -/
def bindingExpressionOf (theory : Lean.Name) (binding : Core.Design.Binding) :
    Except Refusal TypeScript.Expression :=
  lowerTerm { theory, readers := [] } binding.term

/-- Gives the program of a design, given the namespace of the theory, the name of its package,
such as {lit}`@falkara/simulation`, and the header of the file, or refuses where the term of a box
has no expression. -/
def designModuleOf (theory : Lean.Name) (package header : String) (design : Core.Design) :
    Except Refusal TypeScript.Module := do
  let statements ← design.bindings.mapM fun binding ↦ do
    return TypeScript.Statement.constant
      (some { text := s!"The term of the box `{binding.box}` of the design, which the kernel of \
        Lean checks.", addresses := [] })
      true binding.name none (← bindingExpressionOf theory binding)
  let symbols := statements.flatMap TypeScript.Statement.symbols
  let modules := (symbols.filterMap fun
    | (.package qualifier _ _, _) => some qualifier
    | _ => none).eraseDups.mergeSort fun first second ↦ decide (first ≤ second)
  let effect := TypeScript.effectImportsOf symbols
  let imports : List TypeScript.Import :=
    (if modules.isEmpty then [] else [.named false (modules.map (⟨false, ·⟩)) package]) ++
    if effect.isEmpty then [] else
      [.named false (effect.map fun (module, usage) ↦ ⟨usage == .type, module⟩) "effect"]
  return { header, imports := [imports], statements }

/-- Gives the test of a design, given the header of the file and the path of the program of the
design, such as {lit}`./Twice.design`, which checks the first elements of every box whose term is a
stream against the values that the kernel of Lean computes. -/
def designTestModuleOf (header program : String) (design : Core.Design) : TypeScript.Module :=
  let tests := design.checks.map fun check ↦ TypeScript.Statement.expression
    (some { text := s!"Checks that the box `{check.box}` gives the first elements that the \
      kernel of Lean computes for its term, which checks the chain from the design to the \
      program and not the correctness of the program, as a prefix of a stream is no proof of the \
      stream.", addresses := [] })
    (.call (.identifier "it")
      [.literal (.string check.box),
        .arrow [] [] .inline none (.block
          [.constant none false "actual" none
              (.call (.symbol (Harness.symbol .effectRunSync))
                [.call (.symbol (Harness.symbol .streamRunCollect))
                  [.call (.symbol (Harness.symbol .streamTake))
                    [.member (.identifier "Design") check.name,
                      .literal (.number check.values.length)]]]),
            .constant none false "expected" none (.array (check.values.map initializerOf)),
            .expression none (.call (.member (.call (.identifier "expect")
              [.identifier "actual"]) "toEqual") [.identifier "expected"])])])
  let statements := [TypeScript.Statement.expression none
    (.call (.identifier "describe")
      [.literal (.string design.name), .arrow [] [] .inline none (.block tests)])]
  let effect := TypeScript.effectImportsOf (statements.flatMap (·.symbols))
  { header
    imports := [
      .named false [⟨false, "describe"⟩, ⟨false, "expect"⟩, ⟨false, "it"⟩] "@effect/vitest" ::
        if effect.isEmpty then [] else
          [.named false (effect.map fun (module, _) ↦ ⟨false, module⟩) "effect"],
      [.namespaced false "Design" program]]
    statements }

end Translator.Effect

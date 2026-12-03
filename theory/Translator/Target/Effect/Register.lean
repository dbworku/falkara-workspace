/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Translation.Rule
public import TypeScript.Template

import Binding.Effect.Harness
import Binding.Effect.Rules
import TypeScript.Print

/-!
# Register

The module defines the register of the assumptions of the binding of Effect, the page of Markdown
that the translator writes into the conformance suite beside the tests of the vectors: the versions
of Lean and of Mathlib by which the kernel computes the value of every vector, the model of an
effect, every primitive of the core by the trust of its rule, each with the constants of Lean that
read as the primitive, the template by which Effect writes it, the statement that it assumes, and
the vectors that check it, the reason of every primitive that Effect does not implement, every
function that the binding exports and no theorem that it exports states, which its vectors alone
check, and the harness of a test.

## Implementation Notes

The register lists every primitive by the rule of {module}`Binding.Effect.Rules` and every function
of the harness by {name}`Translator.Effect.Harness.all`, and takes the constants, the vectors, and
the model from the records of the environment, so a primitive, a vector, or a function of the
harness that the binding adds takes its place in the register as the translator runs, and the
workflow of the theory fails until the register is written anew.

A template writes the argument at an index as a hole named after the index, such as {lit}`$0`, a
name of TypeScript, and an argument that it takes for a function that gives a function as the
function of both parameters that applies it, {lit}`(x, y) => $0(x)(y)`.

The register is Markdown rather than data for a program, as a person reads it and no program does:
the tests of the vectors come from the same records, so a test that read the register would check
the translator against itself.
-/

public section

namespace Translator.Effect

/-- Gives the expression that a template writes, with every argument a hole named after its index,
such as {lit}`$0`, and every argument that it takes for a function that gives a function as the
function of both parameters that applies it, such as {lit}`(x, y) => $0(x)(y)`. -/
def holedOf : TypeScript.Template → TypeScript.Expression
  | .argument index => .identifier s!"${index}"
  | .symbol symbol => .symbol symbol
  | .literal literal => .literal literal
  | .call callee arguments =>
    .call (holedOf callee) (arguments.attach.map fun ⟨argument, _⟩ ↦ holedOf argument)
  | .array elements => .array (elements.attach.map fun ⟨element, _⟩ ↦ holedOf element)
  | .uncurried index =>
    .arrow [] [.mk (.identifier "x") none, .mk (.identifier "y") none] .inline none
      (.expression (.call (.call (.identifier s!"${index}") [.identifier "x"]) [.identifier "y"]))
  | .closed expression => expression
  | .binary operator left right => .binary operator (holedOf left) (holedOf right)
  | .conditional condition whenTrue whenFalse =>
    .conditional (holedOf condition) (holedOf whenTrue) (holedOf whenFalse)
  | .not operand => .not (holedOf operand)
  | .method object name arguments =>
    .call (.member (holedOf object) name) (arguments.attach.map fun ⟨argument, _⟩ ↦
      holedOf argument)

/-- Gives the register of the assumptions of the binding of Effect as Markdown, given the rules of
the translator, the vectors of every primitive, the model of an effect, as its declaration applied
to its parameters, its value, and its comment, where the binding gives one, the functions that the
binding exports and no theorem that it exports states, the version of Lean, and the tag and the
commit of Mathlib. -/
def registerOf (rules : List Falkara.Translation.Rule) (vectors : Core.Primitive → List Lean.Name)
    (model : Option (String × String × String)) (unstated : List Lean.Name) (lean : String)
    (mathlib : String × String) : String :=
  -- The constants of Lean that read as a primitive, each with where its rule holds.
  let readingOf := fun (primitive : Core.Primitive) ↦ ", ".intercalate
    ((rules.filter (·.action == .primitive primitive)).map fun rule ↦
      match rule.domain with
      | .every => s!"`{rule.constant}`"
      | .constant name => s!"`{rule.constant}` at `{name}`"
      | .parameter => s!"`{rule.constant}` at a type parameter").eraseDups
  let vectorsOf := fun (primitive : Core.Primitive) ↦ match vectors primitive with
    | [] => "none"
    | names => ", ".intercalate (names.map fun name ↦ s!"`{name}`")
  -- A section of the primitives whose rules earn a trust, each with the lines of its entry.
  let sectionOf := fun (heading introduction : String)
      (entries : List (Core.Primitive × List String)) ↦
    s!"## {heading}\n\n{introduction}\n\n" ++ match entries with
      | [] => "None.\n"
      | entries => "\n".intercalate (entries.map fun (primitive, lines) ↦
          s!"### `{primitive.word}`\n\n" ++ "\n".intercalate (lines.map (s!"- {·}")) ++ "\n")
  let implementedOf := fun (lines : Core.Primitive → TypeScript.Template → Target.Trust →
      Option (List String)) ↦ Core.Primitive.all.filterMap fun primitive ↦
    match rule primitive with
    | .implemented template trust => (lines primitive template trust).map (primitive, ·)
    | .unavailable _ => none
  "\n".intercalate [
    "<!-- Written by the translator from the rules of Effect, their vectors, the model, and the \
      harness, so every change by hand is lost when the translator runs. -->\n",
    "# Assumptions\n",
    "The register lists everything that Falkara assumes of Effect: the model of an effect, the \
      rule by which Effect writes every primitive of the core that the translator reads the \
      theory into, and the functions of Effect that a test measures with. The translator writes \
      it from the rules of `Binding/Effect/Rules`, the vectors of `Translation/Vectors`, the model \
      of `Binding/Effect/Model`, and the harness of `Binding/Effect/Harness`, beside the tests of \
      the vectors in `Translation.test.ts`, so it lists every rule, the model, and the harness as \
      the binding states them. The lowering of the core into TypeScript is the translator's own, \
      which its checks test, and lies outside the register.\n",
    "A vector is a closed declaration of the theory that applies a primitive, whose value the \
      kernel of Lean computes, and its test compares that value with the value of the expression \
      that the rule writes. It checks the rule at its own values alone, and a stream and a \
      resumption at their first elements, so the vectors test the assumptions and prove none. A \
      template writes the argument at an index as a hole, such as `$0`, and an argument that it \
      takes for a function that gives a function as the function of both parameters, \
      `(x, y) => $0(x)(y)`.\n",
    "## Versions\n",
    s!"- Lean `{lean}`, whose kernel computes the value of every vector\n\
      - Mathlib `{mathlib.1}`, at the commit `{mathlib.2}`\n\
      - `effect` as the workspace resolves it, which `vp test` runs the tests of the vectors \
        against, and the floor and the latest of the peer range of every package, which the \
        workflow Conformance runs them against every night and before every release\n",
    "## Model\n",
    (match model with
      | some (declaration, value, comment) =>
        s!"The binding assumes that an effect of Effect behaves as its model on every expression \
          that the translator writes.\n\n\
          - Declaration: `{declaration}`\n\
          - Value: `{value}`\n\
          - Comment: {comment}\n"
      | none => "The binding gives Effect no model.\n"),
    sectionOf "Assumptions" "An assumption states what an expression of Effect gives, and the \
        audit of the rules refuses one that no vector checks."
      (implementedOf fun primitive template ↦ fun
        | .assumption statement => some [s!"Read from: {readingOf primitive}",
            s!"Written as: `{(holedOf template).print}`", s!"Assumes: {statement}",
            s!"Vectors: {vectorsOf primitive}"]
        | _ => none),
    sectionOf "Structural rules" "A structural rule maps a constructor of Lean to a constructor of \
        Effect that holds the same values, so it holds by its form."
      (implementedOf fun primitive template ↦ fun
        | .structural => some [s!"Read from: {readingOf primitive}",
            s!"Written as: `{(holedOf template).print}`", s!"Vectors: {vectorsOf primitive}"]
        | _ => none),
    sectionOf "Erasures" "An erasure leaves out a part of Lean that Effect has no counterpart of, \
        so it holds by its form."
      (implementedOf fun primitive template ↦ fun
        | .erasure => some [s!"Read from: {readingOf primitive}",
            s!"Written as: `{(holedOf template).print}`", s!"Vectors: {vectorsOf primitive}"]
        | _ => none),
    sectionOf "Unavailable primitives" "A primitive that Effect does not implement fails the \
        translation of every definition that applies it."
      (Core.Primitive.all.filterMap fun primitive ↦
        match rule primitive with
        | .unavailable reason =>
          some (primitive, [s!"Read from: {readingOf primitive}", s!"Reason: {reason}"])
        | .implemented .. => none),
    "## Exported functions without a theorem\n",
    "A function that the binding exports and that no theorem that it exports states is checked by \
      its vectors alone, at their own values, as no test of a theorem draws data for it.\n",
    match unstated with
      | [] => "None.\n"
      | names => "\n".intercalate (names.map fun name ↦ s!"- `{name}`") ++ "\n",
    "## Harness\n",
    "A test trusts, beyond the rules, the functions of Effect below, which draw, read, run, and \
      compare its values, as it measures with them and no rule states them.\n",
    "\n".intercalate (Harness.all.map fun harness ↦
      s!"- `{(TypeScript.Expression.symbol harness.symbol).print}`") ++ "\n"]

end Translator.Effect

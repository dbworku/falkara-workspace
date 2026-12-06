/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Checker.Image
public import Design.Core

import Checker.Design.Derived
import Core.Json
import Design.Program
import TypeScript.Print

meta import Mathlib.Init -- shake: keep

/-!
# Program

The module defines the program of Effect of a diagram of signals that the checker gives with the
kernel of Lean alone, {lit}`<Name>.wiring.ts`, and its test, {lit}`<Name>.wiring.test.ts`, the same
files that the program {lit}`design` writes. The design of the core of the diagram binds the term
of every box of an operation, which the image holds as the program {lit}`palette` reads it from the
theory, and the machine, the state, the inputs, and the outputs of the diagram, which the module
builds from the compilation of the diagram, with the combinators by the references that the image
holds, and checks the inputs and the outputs against the values that the kernel of Lean computes.
The module lowers and prints the design as {module}`Design.Program` does for the program
{lit}`design`.

## Implementation Notes

The module builds the terms of the core from the compilation of the diagram rather than reading
the terms of Lean, as the reading of the theory takes the elaborator of Lean, which the checker
does not link. The program {lit}`palette` reads every part that only a reading gives, the term of
every operation and the module of every combinator, into the image, so the module states only the
shapes of the plumbing, and a check of the checker in Node.js holds every file it gives equal to
the file of the program {lit}`design`.

A diagram whose leaf is no operation gives no program, as the image holds the term of the core of
no other leaf, and neither does a rational number that is no integer, as the target Effect has no
expression of a fraction.
-/

public section

namespace Translator.Export

open Translator

/-- Gives the string that a definition of the image holds, or none where it holds none. -/
def stringOf? (image : Image) (name : Lean.Name) : Option String :=
  match image.environment.find? name with
  | some (.defnInfo information) => match information.value with
    | .lit (.strVal text) => some text
    | _ => none
  | _ => none

/-- Reads the value that a definition of the image holds as its JSON, or refuses with the reason
where the image holds none or the JSON gives none. -/
def jsonOf {α : Type} [Lean.FromJson α] (image : Image) (name : Lean.Name) : Except String α := do
  let some text := stringOf? image name | throw s!"The image holds no `{name}`."
  Lean.fromJson? (← Lean.Json.parse text)

/-- Gives the term of the core of a value, a rational number as the literal of a natural number,
negated where it is negative, as the reading of the theory gives the term of Lean of the value, or
refuses with the reason where a rational number is no integer. -/
def valueTermOf : Value → Except String Core.Term
  | .rational numerator denominator =>
    let divisor := numerator.natAbs.gcd denominator
    if denominator == 0 || denominator / divisor != 1 then
      throw s!"The rational number `{numerator}/{denominator}` is no integer, and the target \
        Effect has no expression of a fraction."
    else
      let literal := Core.Term.primitive .rationalLiteral [.natural (numerator.natAbs / divisor)]
      pure (if numerator < 0 then .primitive .rationalNegate [literal] else literal)
  | .boolean value => pure (.primitive (if value then .booleanTrue else .booleanFalse) [])
  | .pair first second => return .pair none (← valueTermOf first) (← valueTermOf second)
  | .stream opening rest => do
    let rest ← valueTermOf rest
    let opening ← opening.attach.mapM fun ⟨value, _⟩ ↦ valueTermOf value
    return opening.foldr (fun value stream ↦ .primitive .streamCons [value, stream])
      (.primitive .streamConst [rest])

/-- Gives the value of the core of a value that the kernel of Lean computes for a signal, or
refuses with the reason where it is a stream. -/
def coreValueOf : Value → Except String Core.Value
  | .rational numerator denominator => pure (.rational numerator denominator)
  | .boolean value => pure (.boolean value)
  | .pair first second => return .pair (← coreValueOf first) (← coreValueOf second)
  | .stream .. => throw "A value of a signal is no stream."

/-- Gives the type of the core of the values of a type of the plumbing, a pair as the product of
its two components by the fields {lit}`fst` and {lit}`snd`. -/
def typeTermOf : Wiring.ValueType → Core.TypeTerm
  | .rational => .rational
  | .boolean => .boolean
  | .unit => .unit
  | .pair first second =>
    .product none [.mk "fst" (typeTermOf first), .mk "snd" (typeTermOf second)]

/-- Gives the term of the core of a selection of a value, given the term of the value and the term
of the value of every constant box by its id, or refuses with the reason where a constant box has
no term. -/
def selectionTermOf (constants : List (String × Core.Term)) (value : Core.Term) :
    Wiring.Selection → Except String Core.Term
  | .whole => pure value
  | .first of => return .element (← selectionTermOf constants value of) 0
  | .second of => return .element (← selectionTermOf constants value of) 1
  | .pair first second =>
    return .pair none (← selectionTermOf constants value first)
      (← selectionTermOf constants value second)
  | .constant id => match constants.lookup id with
    | some term => pure term
    | none => throw s!"The constant box `{id}` has no term."

/-- Gives the type of the values of the plumbing that a value of a constant takes, or none for a
stream, which no constant gives. -/
def valueTypeOf : Value → Option Wiring.ValueType
  | .rational .. => some .rational
  | .boolean _ => some .boolean
  | .pair first second => return .pair (← valueTypeOf first) (← valueTypeOf second)
  | .stream .. => none

/-- Gives the type of the values of a selection of a value of a type, given the type of the value
of every constant box by its id, or none where the selection takes a component of no pair or names
a constant box of no type. -/
def selectionTypeOf (constantTypes : List (String × Wiring.ValueType)) (type : Wiring.ValueType) :
    Wiring.Selection → Option Wiring.ValueType
  | .whole => some type
  | .first of => match selectionTypeOf constantTypes type of with
    | some (.pair first _) => some first
    | _ => none
  | .second of => match selectionTypeOf constantTypes type of with
    | some (.pair _ second) => some second
    | _ => none
  | .pair first second =>
    return .pair (← selectionTypeOf constantTypes type first)
      (← selectionTypeOf constantTypes type second)
  | .constant id => constantTypes.lookup id

/-- What the term of the core of the machine of a diagram names: the reference to the combinator of
every field of the grammar that names one, the type of the values of every type of the plumbing,
the term and the type of the value of every constant box, and the name of the binding of every leaf
box, each by its id. -/
structure Names where
  /-- The reference to the combinator of every field of the grammar that names one. -/
  references : List (String × Core.Reference)
  /-- The type of the values of every type of the plumbing. -/
  valueTypes : List (Lean.Expr × Wiring.ValueType)
  /-- The term of the value of every constant box by its id. -/
  constants : List (String × Core.Term)
  /-- The type of the value of every constant box by its id. -/
  constantTypes : List (String × Wiring.ValueType)
  /-- The name of the binding of every leaf box by its id. -/
  leaves : List (String × String)

/-- Gives the reference to the combinator of a field of the grammar, or refuses with the reason
where the image holds none. -/
def Names.referenceOf (names : Names) (field : String) : Except String Core.Reference :=
  match names.references.lookup field with
  | some reference => pure reference
  | none => throw s!"The image holds no reference to the combinator `{field}`."

/-- Gives the term of the core of the machine of a term of the grammar, the term that the reading
of the theory gives the term of Lean that {name}`Wiring.Term.toExpr` builds, every leaf box the
local of its binding, or refuses with the reason where a box or a type has none. -/
def machineTermOf (names : Names) : Wiring.Term → Except String Core.Term
  | .box id => match names.leaves.lookup id with
    | some name => pure (.bound name)
    | none => throw s!"The box `{id}` has no binding."
  | .identity _ => return .call (.global (← names.referenceOf "identity") []) []
  | .ofFunction domain selection => do
    let some type := names.valueTypes.lookup domain
      | throw "A function of the plumbing takes a type that carries no values of a signal."
    -- The type of the value of the function, as the reading of the theory gives the function of
    -- the term of Lean.
    return .global (← names.referenceOf "ofFunction")
      [.lambda [{ pattern := .name "value", type := some (typeTermOf type) }]
        (← selectionTermOf names.constants (.bound "value") selection)
        ((selectionTypeOf names.constantTypes type selection).map typeTermOf)]
  | .series first second =>
    return .global (← names.referenceOf "series")
      [← machineTermOf names first, ← machineTermOf names second]
  | .parallel first second =>
    return .global (← names.referenceOf "parallel")
      [← machineTermOf names first, ← machineTermOf names second]
  | .feedback body => return .global (← names.referenceOf "feedback") [← machineTermOf names body]

/-- Gives the term of the core of a state, given the term of the initial value of every delay box
by its id, every leaf box of an operation the one value of the type of one value, or refuses with
the reason where a delay box has no initial value. -/
def stateTermOf (initials : List (String × Core.Term)) : Wiring.State → Except String Core.Term
  | .unit | .box _ => pure .unit
  | .delay id => match initials.lookup id with
    | some term => pure term
    | none => throw s!"The delay box `{id}` has no initial value."
  | .pair first second =>
    return .pair none (← stateTermOf initials first) (← stateTermOf initials second)

/-- Gives the term of the core of the stream of the inputs of a diagram, the right-nested zip of
the streams of its input boxes, or none for none. -/
def inputsTermOf : List Core.Term → Option Core.Term
  | [] => none
  | [stream] => some stream
  | stream :: rest => (inputsTermOf rest).map fun rest ↦ .primitive .streamZip [stream, rest]

/-- The number of the first elements of a stream that a test of a design checks. -/
def checkedCount : Nat := 5

/-- Gives the design of the core of a diagram of signals that the kernel of Lean checks against the
image, or refuses with the reason where a leaf box is no operation or a term has no term of the
core. -/
def designOf (image : Image) (design : Design) (diagram : Image.Diagram) :
    Except DesignRefusal Core.Design := do
  let boxOf := fun (id : String) ↦ design.boxes.find? (·.id == id)
  -- Every leaf box is an operation, whose term the image holds.
  let operations ← diagram.leaves.mapM fun id ↦ do
    let some operation := (boxOf id).bind (Wiring.operationOf? ·.primitive)
      | throw (.untranslatable id s!"`{id}` is a leaf of the palette, whose program only the \
          program `design` gives.")
    let some name := Effect.bindingNameOf? id
      | throw (.untranslatable id s!"`{id}` gives no name of TypeScript.")
    let term ← (jsonOf image (Wiring.operationCoreName operation)).mapError
      (DesignRefusal.untranslatable id ·)
    return ({ box := id, name, term } : Core.Design.Binding)
  for binding in operations do
    if ["machine", "state", "inputs", "outputs"].contains binding.name then
      throw (.untranslatable binding.box
        s!"A box takes the name `{binding.name}` of a binding of the diagram.")
  let references ← Wiring.Grammar.combinators.mapM fun field ↦ do
    return (field, ← (jsonOf image (Wiring.Grammar.referenceName field)).mapError
      (DesignRefusal.untranslatable "machine" ·))
  -- The term of the value of a parameter of a box.
  let parameterOf := fun (id parameter : String) ↦
    match (boxOf id).bind (·.values.lookup parameter) with
    | some value => (valueTermOf value).mapError (DesignRefusal.untranslatable id ·)
    | none => throw (DesignRefusal.missingParameter id parameter)
  let constants ← (design.boxes.filter (·.primitive == "Wiring.constant")).mapM fun box ↦ do
    return (box.id, ← parameterOf box.id "value")
  let constantTypes := (design.boxes.filter (·.primitive == "Wiring.constant")).filterMap fun box ↦
    (box.values.lookup "value" >>= valueTypeOf).map (box.id, ·)
  let initials ← diagram.compiled.delays.mapM fun (id, _) ↦ do
    return (id, ← parameterOf id "initial")
  let streams ← diagram.compiled.inputs.mapM (parameterOf · "inputs")
  let names : Names := {
    references, valueTypes := diagram.run.valueTypes, constants, constantTypes
    leaves := operations.map fun binding ↦ (binding.box, binding.name) }
  let machine ← (machineTermOf names diagram.compiled.term).mapError
    (DesignRefusal.untranslatable "machine" ·)
  let state ← (stateTermOf initials diagram.compiled.state).mapError
    (DesignRefusal.untranslatable "state" ·)
  let some inputs := inputsTermOf streams
    | throw (.untranslatable "inputs" s!"`{design.name}` has no input box.")
  let behavior ← (names.referenceOf "behavior").mapError (DesignRefusal.untranslatable "outputs" ·)
  -- The first values of the inputs and the outputs that the kernel of Lean computes.
  let inputValues ← (image.valuesOf Value.depth diagram.compiled.input
        ((List.range checkedCount).map fun index ↦ Lean.mkApp diagram.inputs (Lean.mkNatLit index))
      >>= (·.mapM coreValueOf)).mapError
    fun reason ↦ DesignRefusal.untranslatable "inputs"
      s!"The kernel of Lean computes no value of the inputs: {reason}."
  let outputValues ← (diagram.run.outputs.mapM coreValueOf).mapError
    (DesignRefusal.untranslatable "outputs" ·)
  return {
    name := design.name
    bindings := operations ++ [
      { box := "machine", name := "machine", term := machine },
      { box := "state", name := "state", term := state },
      { box := "inputs", name := "inputs", term := inputs },
      { box := "outputs", name := "outputs",
        term := .global behavior [.bound "machine", .bound "state", .bound "inputs"] }]
    checks := [
      { box := "inputs", name := "inputs", values := inputValues },
      { box := "outputs", name := "outputs", values := outputValues }] }

/-- Gives the program of a diagram of signals of a name whose file holds a text and the test of the
program, the texts that the program {lit}`design` writes to {lit}`<Name>.wiring.ts` and
{lit}`<Name>.wiring.test.ts`, checked against the image, or refuses with the reasons. -/
def programOf (image : Image) (name text : String) :
    IO (Except (List DesignRefusal) (String × String)) := do
  let core := do
    let design ← ((Design.read name text).map Design.unfold).mapError ([·])
    (designOf image design (← image.diagramOf design)).mapError ([·])
  match core with
  | .error refusals => return .error refusals
  | .ok core =>
    let theory := image.package
    let directory := match theory with
      | .str _ last => last
      | _ => ""
    let header := Effect.designHeaderOf name
    match Effect.designModuleOf theory (Effect.packageNameOf directory) header core with
    | .error refusal =>
      return .error [.untranslatable name (← refusal.render.toString)]
    | .ok program =>
      return .ok (program.print,
        (Effect.designTestModuleOf header s!"./{name}.wiring" core).print)

end Translator.Export

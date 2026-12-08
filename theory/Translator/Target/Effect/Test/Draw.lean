/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Binding.Effect.Harness
public import Core.Specification
public import Translator.Target.Effect.Term

/-!
# Draw

The module defines the data that a property test of {lit}`@effect/vitest` draws for the variables of
a specification of the core: the schema of Effect of every draw, the expression that reads a value
from the data that it draws, and the parts of a test that every property test writes, the three
values {lit}`0`, {lit}`1`, and {lit}`2`, their union, an assertion of Vitest, and the call of
{lit}`it.prop`.

## Implementation Notes

A variable that the test draws as data other than its value, the table of a function, a stream or a
computation, reads its value from the data: a function as {lit}`(output: 0 | 1 | 2) =>
table[output]`, a stream as {lit}`Stream.fromIterable(inputs)`, and a computation as
{lit}`Effect.fromResult(result)`.
-/

public section

namespace Translator.Effect

/-- Gives the three numeric literal expressions {lit}`0`, {lit}`1`, and {lit}`2`. -/
def threeLiterals : List TypeScript.Expression :=
  [0, 1, 2].map (.literal ∘ .number)

/-- Gives the union type {lit}`0 | 1 | 2` of the three drawn values. -/
def threeUnion : TypeScript.TypeExpression :=
  .union ([0, 1, 2].map (.literal ∘ .number))

/-- The names that a test binds and calls itself, which no name of its terms takes. -/
def testNames : List String := ["actual", "expected", "expect", "it"]

/-- Gives a Vitest assertion statement {lit}`expect(actual).<matcher>(expected)`. -/
def expectCall (actual : TypeScript.Expression) (matcher : String)
    (expected : TypeScript.Expression) : TypeScript.Statement :=
  .expression none (.call (.member (.call (.identifier "expect") [actual]) matcher) [expected])

/-- Gives an {lit}`it.prop` property test call over named arbitraries. -/
def propTestOf (name : String) (arbitraries : List (String × TypeScript.Expression))
    (body : TypeScript.Body) : TypeScript.Expression :=
  .call (.member (.identifier "it") "prop")
    [.literal (.string name),
      .object (arbitraries.map fun (field, schema) ↦ .mk none field schema),
      .arrow [] [.mk (.object (arbitraries.map fun (field, _) ↦ (field, .identifier field))) none]
        .inline none body]

mutual

/-- Gives the schema of Effect that a test draws data from. -/
def schemaOf (theory : Lean.Name) : Core.Draw → TypeScript.Expression
  | .values => .call (.symbol (Harness.symbol .schemaLiterals)) [.array threeLiterals]
  | .unit => .symbol (Harness.symbol .schemaVoid)
  | .rational => .symbol (Harness.symbol .schemaRational)
  | .schema reference => .symbol (packageOf theory reference (typeNameOf reference))
  | .option element => .call (.symbol (Harness.symbol .schemaOption)) [schemaOf theory element]
  | .tuple first second =>
    .call (.symbol (Harness.symbol .schemaTuple))
      [.array [schemaOf theory first, schemaOf theory second]]
  | .result left right =>
    -- A result of Effect succeeds with a value of the right summand.
    .call (.symbol (Harness.symbol .schemaResult)) [schemaOf theory right, schemaOf theory left]
  | .record fields =>
    .call (.symbol (Harness.symbol .schemaStruct)) [.object (fieldSchemasOf theory fields)]
  | .table parameters result =>
    parameters.foldr (init := schemaOf theory result) fun _ acc ↦
      .call (.symbol (.declared "tableOf")) [acc]
  | .computation failure value =>
    .call (.symbol (Harness.symbol .schemaResult))
      [schemaOf theory value, schemaOf theory failure]
  | .count =>
    .call (.symbol (Harness.symbol .schemaLiterals))
      [.array ((List.range 5).map fun count ↦ .literal (.number count))]

/-- Gives the properties of the schema of a record that the schemas of its fields take. -/
def fieldSchemasOf (theory : Lean.Name) : List (String × Core.Draw) → List TypeScript.Property
  | [] => []
  | (name, draw) :: rest => .mk none name (schemaOf theory draw) :: fieldSchemasOf theory rest

end

mutual

/-- Gives the expression that reads a value from an expression of the data that a test draws for
it, where the two differ: a function from the table of its values, and a record from the data of
its fields. -/
def readerOf : Core.Draw → TypeScript.Expression → Option TypeScript.Expression
  | .table parameters result, data =>
    let value := parameters.foldl (init := data) fun acc parameter ↦
      .element acc (.identifier parameter)
    some (.arrow []
      (parameters.map fun parameter ↦ .mk (.identifier parameter) (some threeUnion))
      .inline none (.expression ((readerOf result value).getD value)))
  | .record fields, data =>
    if (Core.Draw.record fields).reads then
      some (.parenthesized (.object (fieldReadersOf fields data)))
    else none
  | .computation .., data => some (.call (.symbol (Harness.symbol .effectFromResult)) [data])
  | _, _ => none

/-- Gives the properties of a record that read its fields from the data of each. -/
def fieldReadersOf : List (String × Core.Draw) → TypeScript.Expression → List TypeScript.Property
  | [], _ => []
  | (name, draw) :: rest, data =>
    let value := TypeScript.Expression.member data name
    .mk none name ((readerOf draw value).getD value) :: fieldReadersOf rest data

end

end Translator.Effect

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Binding.Effect.Harness
public import Core.Specification
public import Translator.Target.Effect.Term

import Translator.Fresh
import TypeScript.Imports

/-!
# Test

The module defines the test of {lit}`@effect/vitest` that a specification of the core takes, and the
file of the tests of a module. A specification with variables takes a property test, which draws
every variable from a schema: the three values {lit}`0`, {lit}`1`, and {lit}`2` by
{lit}`Schema.Literals`, the type of one value by {lit}`Schema.Void`, a rational number by
{lit}`Schema.Rational`, a structure of data by its schema, an option, a tuple, a result, and a
record of the schemas of their parts, the table of a function by {lit}`tableOf` of the schema of its
value, a stream as an array of the schemas of its elements, which is not empty where the theorem
takes its first element, and a system as the table of its structure.
A specification without variables takes a test of its values. The test opens with a statement for
every system, which gives the system from its table by the constructor of its kind, skips the values
that break a hypothesis, binds every {lit}`have`, and compares the two sides of the conclusion by
{lit}`expect(actual).toEqual(expected)`, two streams by a prefix of each that {lit}`Stream.take`
gives.

## Implementation Notes

A variable that the test draws as data other than its value, the table of a function, a stream or a
computation, reads its value from the data: a function as
{lit}`(output: 0 | 1 | 2) => table[output]`, a stream as {lit}`Stream.fromIterable(inputs)`, and a
computation as {lit}`Effect.fromResult(result)`.

A test trusts, beyond the rules, the functions of Effect that draw, read, run and compare its
values, the harness of {module}`Binding.Effect.Harness`, which no rule states, as they read no
constant of Lean, and the module names every function of Effect by its member of the harness.

A file of tests imports every module of the package that its tests name in the order of the modules
of the theory, as they import each other, and every module of Effect by name, as a value, as a test
calls every one.

A file of tests whose tests draw a table opens its {lit}`describe` with {lit}`tableOf`, the tuple of
the schema of a value at each of the three values, so a table of tables, such as the table of a
system whose structure gives a function, names the schema of its value once rather than nine times.

A law of the class of functors takes a property test of the predicate of the law that the axioms
of the class give, at the instance and at a comparison of two values of the functor:
{lit}`Equal.equals` for data, which it compares by their structure, two functions by their values
at each of the three values, and two computations by their results, which {lit}`Effect.runSync`
gives, as a test provides no requirements.
-/

public section

namespace Translator.Effect

/-- Gives the three numeric literal expressions {lit}`0`, {lit}`1`, and {lit}`2`. -/
private def threeLiterals : List TypeScript.Expression :=
  [0, 1, 2].map (.literal ∘ .number)

/-- Gives the union type {lit}`0 | 1 | 2` of the three drawn values. -/
private def threeUnion : TypeScript.TypeExpression :=
  .union ([0, 1, 2].map (.literal ∘ .number))

/-- Gives a Vitest assertion statement {lit}`expect(actual).<matcher>(expected)`. -/
private def expectCall (actual : TypeScript.Expression) (matcher : String)
    (expected : TypeScript.Expression) : TypeScript.Statement :=
  .expression none (.call (.member (.call (.identifier "expect") [actual]) matcher) [expected])

/-- Gives an {lit}`it.prop` property test call over named arbitraries. -/
private def propTestOf (name : String) (arbitraries : List (String × TypeScript.Expression))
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

/-- Gives the test of {lit}`@effect/vitest` that a specification takes, with its documentation
comment, given the functions that the modules of the package declare, by their modules and their
names, among which a test at the monad of Effect finds a function at that monad, or refuses where
the rule of a primitive names an argument that an application does not give. -/
def lowerSpecification (theory : Lean.Name) (specification : Core.Specification)
    (functions : List (Lean.Name × String) := []) : Except Refusal TypeScript.Statement := do
  let readers := specification.variables.filterMap fun
    | .value name draw => (readerOf draw (.identifier name)).map (name, ·)
    | .stream name .. =>
      some (name, .call (.symbol (Harness.symbol .streamFromIterable)) [.identifier name])
    | .system .. => none
  let context : TermContext := {
    theory, readers, functions
    monad := if specification.computation then some (.computation "E" "R") else none }
  let arbitraries := specification.variables.map fun
    | .value name draw => (name, schemaOf theory draw)
    | .stream name element headed =>
      (name, .call
        (.symbol (Harness.symbol (if headed then .schemaNonEmptyArray else .schemaArray)))
        [schemaOf theory element])
    | .system name _ _ table _ => (s!"{name}Table", schemaOf theory table)
  -- A system is given from the table of its structure by the constructor of its kind, at the monad
  -- of Effect where its every step is an effect.
  let systems := specification.variables.filterMap fun
    | .system name declaration field table computation =>
      let data := TypeScript.Expression.identifier s!"{name}Table"
      some (TypeScript.Statement.constant none false name none
        (.call (.symbol (packageOf theory declaration
            (if computation then s!"{constructorNameOf declaration}Effect"
              else constructorNameOf declaration)))
          [.object [.mk none field ((readerOf table data).getD data)]]))
    | _ => none
  -- Every hoisted constant of every hypothesis, local binding, and side runs in the same test
  -- block, so linear freshening keeps them disjoint from each other and from the harness names.
  let systemNames := specification.variables.filterMap fun
    | .system name .. => some name
    | _ => none
  let kept := ["actual", "expected", "expect", "it"] ++ arbitraries.map (·.1) ++ systemNames ++
    specification.haves.map (·.1)
  let (hypotheses, haves, left, right) := (show StateM (List String) _ from do
    let hypotheses ← specification.hypotheses.mapM fun hypothesis ↦ do
      return { hypothesis with
        left := ← hypothesis.left.freshenState kept []
        right := ← hypothesis.right.freshenState kept [] }
    let haves ← specification.haves.mapM fun (name, value) ↦
      return (name, ← value.freshenState kept [])
    let left ← specification.left.freshenState kept []
    let right ← specification.right.freshenState kept []
    return (hypotheses, haves, left, right)).run' [] |>.run
  -- Every step runs the statements of the bodies of its terms and then its own at their
  -- expressions.
  let conditions ← hypotheses.mapM fun hypothesis ↦ do
    return ([← lowerBody context hypothesis.left, ← lowerBody context hypothesis.right],
      fun (sides : List TypeScript.Expression) ↦
        let equals := TypeScript.Expression.call (.symbol (Harness.symbol .equalEquals)) sides
        [TypeScript.Statement.returnIf (if hypothesis.equal then .not equals else equals)])
  let haves ← haves.mapM fun (name, value) ↦ do
    return ([← lowerBody context value], fun (values : List TypeScript.Expression) ↦
      [TypeScript.Statement.constant none false name none (values.headD (.literal .undefined))])
  let sides := [← lowerBody context left, ← lowerBody context right]
  let (wrap, extra) : (TypeScript.Expression → TypeScript.Expression) × List TypeScript.Statement :=
    match specification.comparison with
    | .values => (id, [])
    | .prefix stream infinite =>
      -- A prefix as long as the stream that the test draws, or of 6 elements, which tell apart two
      -- systems of 3 states each.
      let length : TypeScript.Expression := match stream with
        | some stream => .member (.identifier stream) "length"
        | none => .literal (.number 6)
      (fun side ↦ .call (.symbol (Harness.symbol .effectRunSync))
          [.call (.symbol (Harness.symbol .streamRunCollect))
            [.call (.symbol (Harness.symbol .streamTake)) [side, length]]],
        -- An infinite stream never ends, so its prefix has every one of its elements.
        if infinite then [expectCall (.identifier "actual") "toHaveLength" length] else [])
    | .computation count stream =>
      -- A prefix as long as the count, and at most as long as the stream that the test draws, as
      -- the theorem takes the stream without end, and the result that the effects of the prefix
      -- give or fail with.
      (fun side ↦
          let taken := TypeScript.Expression.call (.symbol (Harness.symbol .streamTake))
            [side, .identifier count]
          .call (.symbol (Harness.symbol .effectRunSync))
            [.call (.symbol (Harness.symbol .effectResult))
              [.call (.symbol (Harness.symbol .streamRunCollect))
                [match stream with
                  | some stream =>
                    .call (.symbol (Harness.symbol .streamTake))
                      [taken, .member (.identifier stream) "length"]
                  | none => taken]]],
        [])
  let check := expectCall (.identifier "actual") "toEqual" (.identifier "expected")
  let compare := fun (expressions : List TypeScript.Expression) ↦
    [.constant none false "actual" none (wrap (expressions.headD (.literal .undefined))),
      .constant none false "expected" none (wrap (expressions.getD 1 (.literal .undefined)))] ++
      extra ++ [check]
  let steps := conditions ++ haves ++ [(sides, compare)]
  let body := TypeScript.Body.block (systems ++
    steps.foldr (fun (bodies, step) rest ↦ sequence bodies (step · ++ rest)) [])
  let test := if arbitraries.isEmpty then
      .call (.identifier "it")
        [.literal (.string specification.name), .arrow [] [] .inline none body]
    else propTestOf specification.name arbitraries body
  return .expression (some (documentationOf specification.documentation)) test

/-- Gives the comparison of two values of the data that a draw gives, where the draw compares: two
functions by their values at each of the three values, two computations by their results, as the
vectors observe a computation, and data by {lit}`Equal.equals`, which compares data by their
structure. -/
def comparisonOf :
    Core.Draw → TypeScript.Expression → TypeScript.Expression → TypeScript.Expression
  | .table parameters result, self, that =>
    let three := TypeScript.Expression.asConst (.array threeLiterals)
    let arguments := parameters.map TypeScript.Expression.identifier
    parameters.foldr
      (init := comparisonOf result (.call self arguments) (.call that arguments))
      fun parameter body ↦
        .call (.member three "every")
          [.arrow [] [.mk (.identifier parameter) none] .inline none (.expression body)]
  | .computation .., self, that =>
    .call (.symbol (Harness.symbol .equalEquals))
      [.call (.symbol (Harness.symbol .effectRunSync))
          [.call (.symbol (Harness.symbol .effectResult)) [self]],
        .call (.symbol (Harness.symbol .effectRunSync))
          [.call (.symbol (Harness.symbol .effectResult)) [that]]]
  | _, self, that => .call (.symbol (Harness.symbol .equalEquals)) [self, that]

mutual

/-- Gives the expression of an instance that a test of a law calls: the function of the instance in
the module of the package of its functor, at its type arguments, the three values or no
requirements, called with its instances. -/
def lawInstanceExpressionOf (theory : Lean.Name) (functorClass : Option Core.Reference) :
    Core.LawInstance → TypeScript.Expression
  | .mk functor typeArguments instances =>
    let function := TypeScript.Expression.symbol
      (packageOf theory functor (instanceNameOf functorClass functor))
    .call
      (if typeArguments.isEmpty then function
        else .instantiation function (typeArguments.map fun
          | .values => threeUnion
          | .requirements => .keyword .never))
      (lawInstancesExpressionOf theory functorClass instances)

/-- Gives the expressions of the instances that an instance of a test of a law takes. -/
def lawInstancesExpressionOf (theory : Lean.Name) (functorClass : Option Core.Reference) :
    List Core.LawInstance → List TypeScript.Expression
  | [] => []
  | lawInstance :: rest =>
    lawInstanceExpressionOf theory functorClass lawInstance ::
      lawInstancesExpressionOf theory functorClass rest

end

/-- Gives the test of {lit}`@effect/vitest` that a law of the class of functors takes at an
instance, given the class, with the documentation of the law: a property test, named after the
instance and the law, which draws every morphism of the law and a value of the functor and expects
the predicate of the law, which the predicates of the axioms of the class give at the instance and
at the comparison of the values of the functor, to hold. -/
def lowerInstanceLaw (theory : Lean.Name) (functorClass : Core.Reference)
    (law : Core.InstanceLaw) : TypeScript.Statement :=
  let .mk functor .. := law.instance
  let arbitraries := law.morphisms ++ [("value", law.value)]
  -- Data that compare by their structure take `Equal.equals` itself as their equivalence.
  let equivalence := if law.value.reads then
      TypeScript.Expression.arrow [] [.mk (.identifier "self") none, .mk (.identifier "that") none]
        .inline none
        (.expression (comparisonOf law.value (.identifier "self") (.identifier "that")))
    else .symbol (Harness.symbol .equalEquals)
  let predicate := TypeScript.Expression.call
    (.member
      (.call (.symbol (packageOf theory functorClass
          (if functorClass.takesModuleName then "axioms"
            else s!"{valueNameOf functorClass}Axioms")))
        [lawInstanceExpressionOf theory (some functorClass) law.instance, equivalence])
      law.law)
    (arbitraries.map fun (name, draw) ↦ (readerOf draw (.identifier name)).getD (.identifier name))
  .expression (some (documentationOf law.documentation))
    (propTestOf
      s!"{match functor.module with
        | .str _ last => last
        | _ => ""}.{instanceNameOf (some functorClass) functor}.{law.law}"
      (arbitraries.map fun (name, draw) ↦ (name, schemaOf theory draw))
      (.block [expectCall predicate "toBe" (.identifier "true")]))

/-- The schema of the table of a function from three values, a tuple of the schema of its value at
each of them, which the {lit}`describe` of a file of tests opens with where one of its tests draws a
table. -/
def tableSchema : TypeScript.Statement :=
  let value := TypeScript.Expression.identifier "value"
  .constant
    (some ⟨"A schema of the table of a function from three values, its value at each of them.", []⟩)
    false "tableOf" none
    (.arrow
      [.mk .inferred "Value" (some (.reference (.symbol (Harness.symbol .schemaConstraint)) []))
        none]
      [.mk (.identifier "value") (some (.reference (.identifier "Value") []))] .inline none
      (.expression
        (.call (.symbol (Harness.symbol .schemaTuple)) [.array [value, value, value]])))

/-- Gives the file of the tests of a module of the theory, with its header, the imports that its
tests name, the modules of the package in the order that a rank gives their paths, and a
{lit}`describe` of the path of the module, which opens with the schema of a table where a test draws
one. -/
def testModuleOf (header path : String) (rank : String → Nat)
    (tests : List TypeScript.Statement) : TypeScript.Module :=
  let tables := tests.any fun test ↦ test.symbols.any (·.1 == .declared "tableOf")
  let statements := [TypeScript.Statement.expression none
    (.call (.identifier "describe")
      [.literal (.string path),
        .arrow [] [] .inline none (.block (if tables then tableSchema :: tests else tests))])]
  { header, imports := TypeScript.testImportsOf rank (statements.flatMap (·.symbols)), statements }

end Translator.Effect

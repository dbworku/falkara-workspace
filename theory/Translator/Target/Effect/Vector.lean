/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module


public import Core.Specification
public import Translator.Target.Effect.Term

import Translator.Target.Effect.Test.Draw
import TypeScript.Imports

/-!
# Vector

The module defines the test of {lit}`@effect/vitest` that a vector of a primitive takes, which
checks the rule of Effect for the primitive: the expression that the rule gives the term of the
vector, a prefix of three elements of it where the vector is a stream or a sequence, equals the
value that the kernel of Lean computes, the result of a computation, which {lit}`Effect.result`
gives as the result that it succeeds or fails with, equals the result that the kernel computes, and
the result of the prefix of every count of a stream of effects equals the result of the prefix that
the kernel computes, and so does the prefix of every count of steps of a resumption, with the
statement that the rule assumes as its comment, and the file of the tests of every vector. A vector
of a function of the theory takes the same test, which checks the function that the translator
writes from its definition, with the comment of the declaration of the vector, in the file of the
tests of the module of the function.

## Implementation Notes

A channel of Effect gives its result only once it ends, so the test of a resumption reads it as
one stream, its outputs as successes and then its result as a failure, by
{lit}`Channel.concatWith`, whose prefix of a count is the prefix of the resumption of the count of
steps, as every step gives one output or the result.

A vector of a primitive names no module of a package, so the file of every such vector is written
once, into the conformance suite, which runs it against every version of Effect that a package
allows, as every package computes by the rules of Effect. A vector of a function calls the module of
the function, so its test lies in the package beside the tests of the theorems of the module, and
builds every structure of its value by the constructor of its module in the package.

A test of a vector names every function of Effect that observes the term of the vector by its member
of the harness of {module}`Binding.Effect.Harness`, which the test trusts beyond the rules.
-/

public section

namespace Translator.Effect

/-- Gives the test of {lit}`@effect/vitest` that a vector takes, given the context of its term, the
name and the documentation of the test, the term, and the value that the kernel of Lean computes for
it, every structure of which the test builds by the constructor of its module in the package, or
refuses where the rule of a primitive names an argument that an application does not give or the
term binds a name that the test binds or calls. -/
def vectorTestOf (context : TermContext) (name : String) (documentation : Core.Documentation)
    (term : Core.Term) (expected : Core.Expected) : Except Refusal TypeScript.Statement := do
  -- The statements of the term run in the block of the test, beside the names that the test binds
  -- and calls (`count` as well where prefixes map over counts).
  let reserved := match expected with
    | .prefixes _ | .resumptionPrefixes _ => "count" :: testNames
    | _ => testNames
  unless ownNames reserved term do throw .forbiddenBinder
  let body ← lowerBody context term
  let constructorOf := fun (declaration : Core.Reference) ↦
    TypeScript.Expression.symbol (packageOf context.theory declaration
      (constructorNameOf declaration))
  let pairOf := fun actual ↦ match expected with
    | .value value => (actual, initializerOf value constructorOf)
    | .prefix values =>
      (.call (.symbol (Harness.symbol .effectRunSync))
          [.call (.symbol (Harness.symbol .streamRunCollect))
            [.call (.symbol (Harness.symbol .streamTake)) [actual, .literal (.number 3)]]],
        .array (values.map (initializerOf · constructorOf)))
    | .result result =>
      (.call (.symbol (Harness.symbol .effectRunSync))
          [.call (.symbol (Harness.symbol .effectResult)) [actual]],
        match result with
        | .inl failure =>
          .call (.symbol (Harness.symbol .resultFail)) [initializerOf failure constructorOf]
        | .inr value =>
          .call (.symbol (Harness.symbol .resultSucceed)) [initializerOf value constructorOf])
    | .prefixes results =>
      -- The prefix of every count runs the stream anew, as a stream of Effect describes its
      -- effects rather than holds them.
      (.call (.member (.array ((List.range results.length).map fun count ↦
          .literal (.number count))) "map")
          [.arrow [] [.mk (.identifier "count") none] .inline none
            (.expression (.call (.symbol (Harness.symbol .effectRunSync))
              [.call (.symbol (Harness.symbol .effectResult))
                [.call (.symbol (Harness.symbol .streamRunCollect))
                  [.call (.symbol (Harness.symbol .streamTake))
                    [actual, .identifier "count"]]]]))],
        .array (results.map fun
          | .inl failure =>
            .call (.symbol (Harness.symbol .resultFail)) [initializerOf failure constructorOf]
          | .inr value =>
            .call (.symbol (Harness.symbol .resultSucceed)) [initializerOf value constructorOf]))
    | .resumptionPrefixes results =>
      -- The outputs and then the result are the elements of one stream, the outputs as successes
      -- and the result as a failure, so that the prefix of a count of steps is the prefix of the
      -- stream of the count.
      (.call (.member (.array ((List.range results.length).map fun count ↦
          .literal (.number count))) "map")
          [.arrow [] [.mk (.identifier "count") none] .inline none
            (.expression (.call (.symbol (Harness.symbol .effectRunSync))
              [.call (.symbol (Harness.symbol .effectResult))
                [.call (.symbol (Harness.symbol .streamRunCollect))
                  [.call (.symbol (Harness.symbol .streamTake))
                    [.call (.symbol (Harness.symbol .streamFromChannel))
                      [.call (.symbol (Harness.symbol .channelConcatWith))
                        [.call (.symbol (Harness.symbol .channelMap))
                          [actual, .call (.symbol (Harness.symbol .arrayMap))
                            [.symbol (Harness.symbol .resultSucceed)]],
                          .arrow [] [.mk (.identifier "done") none] .inline none
                            (.expression (.call (.symbol (Harness.symbol .channelSucceed))
                              [.call (.symbol (Harness.symbol .arrayOf))
                                [.call (.symbol (Harness.symbol .resultFail))
                                  [.identifier "done"]]]))]],
                      .identifier "count"]]]]))],
        .array (results.map fun
          | .inl failure =>
            .call (.symbol (Harness.symbol .resultFail)) [initializerOf failure constructorOf]
          | .inr (outputs, result) => .call (.symbol (Harness.symbol .resultSucceed))
            [.array (outputs.map (fun output ↦
                .call (.symbol (Harness.symbol .resultSucceed))
                  [initializerOf output constructorOf]) ++
              result.toList.map fun result ↦
                .call (.symbol (Harness.symbol .resultFail))
                  [initializerOf result constructorOf])]))
  return .expression (some (documentationOf documentation))
    (.call (.identifier "it")
      [.literal (.string name),
        .arrow [] [] .inline none (.block (andThen (fun actual ↦
          let (actual, expected) := pairOf actual
          [.constant none false "actual" none actual, .constant none false "expected" none expected,
            expectCall (.identifier "actual") "toEqual" (.identifier "expected")])
          (statementsOf body)))])

/-- Gives the test of {lit}`@effect/vitest` that a vector of a primitive takes, which checks the
rule of Effect for the primitive, with the statement that the rule assumes as its comment, or
refuses where the rule of a primitive names an argument that an application does not give. -/
def lowerVector (vector : Core.Vector) : Except Refusal TypeScript.Statement :=
  let statement := match rule vector.primitive with
    | .implemented _ (.assumption statement) => statement
    | _ => vector.primitive.word
  vectorTestOf { theory := .anonymous, readers := [] } vector.primitive.word
    { text := s!"Checks that {statement}.", addresses := [] } vector.term vector.expected

/-- Gives the test of {lit}`@effect/vitest` that a vector of a function of the theory takes, which
checks the function that the translator writes from its definition, given the namespace of the
theory, the functions that the modules of the package declare, by their modules and their names,
and the bundled structures of the theory, calling every function in a monad and building every kind
of system at the monad of Effect where the vector computes in the model of Effect, or refuses where
the rule of a primitive names an argument that an application does not give. -/
def lowerFunctionVector (theory : Lean.Name) (functions : List (Lean.Name × String))
    (bundles : List Core.Reference) (vector : Core.FunctionVector) :
    Except Refusal TypeScript.Statement :=
  vectorTestOf
    { theory, readers := [], functions, bundles
      monad := if vector.computation then some (.computation "E" "R") else none }
    vector.name vector.documentation vector.term vector.expected

/-- Gives the file of the tests of the vectors, with its header and a {lit}`describe` of
the translation. -/
def vectorModuleOf (header : String) (tests : List TypeScript.Statement) : TypeScript.Module :=
  let statements := [TypeScript.Statement.expression none
    (.call (.identifier "describe")
      [.literal (.string "Translation"), .arrow [] [] .inline none (.block tests)])]
  { header, imports := TypeScript.testImportsOf (fun _ ↦ 0) (statements.flatMap (·.symbols)),
    statements }

end Translator.Effect

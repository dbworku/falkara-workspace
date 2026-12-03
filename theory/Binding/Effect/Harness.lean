/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import TypeScript.Syntax

/-!
# Harness

The module defines the harness of a test of Effect: every function of Effect that a test of a
theorem, of a law, of a vector, or of a design names itself, rather than by a rule, to draw its
values, to read the data that it draws, to run and observe what it computes, and to compare its two
sides, each by the member of the module of Effect that it is.

## Implementation Notes

A test trusts its harness, as it measures with it and no rule states it, since the harness reads no
constant of Lean. The schemas draw the values: the three values {lit}`0`, {lit}`1`, and {lit}`2`
by {lit}`Schema.Literals`, the type of one value by {lit}`Schema.Void`, a rational number by
{lit}`Schema.Rational`, and an option, a tuple, a result, a record, and an array of the schemas of
their parts, and a table takes its schema as a {lit}`Schema.Constraint`. The data read as values: a
stream from its elements by {lit}`Stream.fromIterable`, and a computation from its result by
{lit}`Effect.fromResult`. A test runs a computation by {lit}`Effect.runSync`, observes its result
by {lit}`Effect.result`, a prefix of a stream by {lit}`Stream.take` and {lit}`Stream.runCollect`,
and the outputs and the result of a resumption as one stream by {lit}`Stream.fromChannel`,
{lit}`Channel.concatWith`, {lit}`Channel.map`, {lit}`Channel.succeed`, {lit}`Array.map`, and
{lit}`Array.of`, and states the result that it expects by {lit}`Result.succeed` and
{lit}`Result.fail`. A test compares two values by {lit}`Equal.equals`.

Some functions of the harness are functions that a rule states as well, such as
{lit}`Result.succeed`, which the rule of the right summand of a sum states, as a test names them to
state what it expects rather than to compute what a rule writes.

Every module that writes a test names a function of Effect by its member of the harness alone,
which {lit}`FalkaraTest/Binding/Effect/Harness` checks, so the harness is the whole of what a test
trusts beyond the rules. The list of the harness holds every function of the harness once, in the
order of its declaration, which the same check checks, so the register of the assumptions, which
the translator writes from the list, names the whole of the harness.
-/

public section

namespace Translator.Effect

/-- A function of Effect that a test names itself, rather than by a rule. -/
inductive Harness where
  /-- {lit}`Schema.Literals`, the schema of one of the literals of a list. -/
  | schemaLiterals
  /-- {lit}`Schema.Void`, the schema of the type of one value. -/
  | schemaVoid
  /-- {lit}`Schema.Rational`, the schema of a rational number. -/
  | schemaRational
  /-- {lit}`Schema.Option`, the schema of an option of a schema. -/
  | schemaOption
  /-- {lit}`Schema.Tuple`, the schema of a tuple of schemas. -/
  | schemaTuple
  /-- {lit}`Schema.Result`, the schema of a result of the schema of its success and of its
  failure. -/
  | schemaResult
  /-- {lit}`Schema.Struct`, the schema of a record of the schemas of its fields. -/
  | schemaStruct
  /-- {lit}`Schema.Array`, the schema of an array of a schema. -/
  | schemaArray
  /-- {lit}`Schema.NonEmptyArray`, the schema of an array of a schema that holds an element. -/
  | schemaNonEmptyArray
  /-- {lit}`Schema.Constraint`, the type of every schema. -/
  | schemaConstraint
  /-- {lit}`Stream.fromIterable`, the stream of the elements of an array. -/
  | streamFromIterable
  /-- {lit}`Effect.fromResult`, the computation that gives or fails with a result. -/
  | effectFromResult
  /-- {lit}`Effect.runSync`, the value that a computation without requirements gives. -/
  | effectRunSync
  /-- {lit}`Effect.result`, the computation that gives the result of a computation. -/
  | effectResult
  /-- {lit}`Stream.take`, the prefix of a stream of a number of elements. -/
  | streamTake
  /-- {lit}`Stream.runCollect`, the computation that gives the elements of a stream that ends. -/
  | streamRunCollect
  /-- {lit}`Stream.fromChannel`, the stream of the outputs of a channel. -/
  | streamFromChannel
  /-- {lit}`Channel.concatWith`, the channel that goes on after a channel with the channel of its
  end. -/
  | channelConcatWith
  /-- {lit}`Channel.map`, the channel of the outputs of a channel mapped by a function. -/
  | channelMap
  /-- {lit}`Channel.succeed`, the channel that emits one output and ends. -/
  | channelSucceed
  /-- {lit}`Array.map`, the array of the elements of an array mapped by a function. -/
  | arrayMap
  /-- {lit}`Array.of`, the array of one element. -/
  | arrayOf
  /-- {lit}`Result.succeed`, the result that succeeds with a value. -/
  | resultSucceed
  /-- {lit}`Result.fail`, the result that fails with a value. -/
  | resultFail
  /-- {lit}`Equal.equals`, the equality of two values by their structure. -/
  | equalEquals

/-- Every function of the harness, in the order of its declaration. -/
def Harness.all : List Harness :=
  [.schemaLiterals, .schemaVoid, .schemaRational, .schemaOption, .schemaTuple, .schemaResult,
    .schemaStruct, .schemaArray, .schemaNonEmptyArray, .schemaConstraint, .streamFromIterable,
    .effectFromResult, .effectRunSync, .effectResult, .streamTake, .streamRunCollect,
    .streamFromChannel, .channelConcatWith, .channelMap, .channelSucceed, .arrayMap, .arrayOf,
    .resultSucceed, .resultFail, .equalEquals]

/-- Gives the member of the module of Effect that a function of the harness is. -/
def Harness.symbol : Harness → TypeScript.Symbol
  | .schemaLiterals => .effect "Schema" "Literals"
  | .schemaVoid => .effect "Schema" "Void"
  | .schemaRational => .effect "Schema" "Rational"
  | .schemaOption => .effect "Schema" "Option"
  | .schemaTuple => .effect "Schema" "Tuple"
  | .schemaResult => .effect "Schema" "Result"
  | .schemaStruct => .effect "Schema" "Struct"
  | .schemaArray => .effect "Schema" "Array"
  | .schemaNonEmptyArray => .effect "Schema" "NonEmptyArray"
  | .schemaConstraint => .effect "Schema" "Constraint"
  | .streamFromIterable => .effect "Stream" "fromIterable"
  | .effectFromResult => .effect "Effect" "fromResult"
  | .effectRunSync => .effect "Effect" "runSync"
  | .effectResult => .effect "Effect" "result"
  | .streamTake => .effect "Stream" "take"
  | .streamRunCollect => .effect "Stream" "runCollect"
  | .streamFromChannel => .effect "Stream" "fromChannel"
  | .channelConcatWith => .effect "Channel" "concatWith"
  | .channelMap => .effect "Channel" "map"
  | .channelSucceed => .effect "Channel" "succeed"
  | .arrayMap => .effect "Array" "map"
  | .arrayOf => .effect "Array" "of"
  | .resultSucceed => .effect "Result" "succeed"
  | .resultFail => .effect "Result" "fail"
  | .equalEquals => .effect "Equal" "equals"

end Translator.Effect

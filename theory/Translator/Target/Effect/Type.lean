/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import TypeScript.Kernel.Signature

public import Core.Type
public import TypeScript.Syntax -- shake: keep

import Translator.Path
import TypeScript.Name

/-!
# Type

The module defines the type of TypeScript that a type of the core takes in Effect:
{lit}`Rational.Rational` for a rational number, {lit}`string` for a string and a character,
{lit}`boolean` for a boolean, {lit}`number` for a natural number, {lit}`void` for the type of one
value, {lit}`this['Target']` for the object of a type lambda, {lit}`Option.Option` for an option,
{lit}`ReadonlyArray` for an array, {lit}`Stream.Stream` for a stream and a sequence, a read-only
tuple for a product without a presentation and a record for one with it, {lit}`Result.Result` for a
sum, {lit}`Effect.Effect` for a computation, {lit}`HKT.Kind` for the object of a type constructor,
the name of a declaration with its arguments, and a function type for a function, of no parameters
where it takes the one value of the type of one value alone, and for a morphism of the category of
types, which takes the parameters of the function type that it gives
after its own, and the type lambda of Effect that a type constructor takes: its name, the type
lambda of the label of the identity functor, {lit}`Option.OptionTypeLambda` for the options, and
the name of a declaration with its arguments.

## Implementation Notes

A declaration takes its name in Pascal case, after the namespace of its module where another module
declares it, as a file imports every other module as a namespace, such as {lit}`Functor.Comp`.

A binary sum is a result of Effect, which succeeds with a value of the right summand, the one a
computation goes on with, and fails with a value of the left.

A stream of a function that takes a stream carries the failure {lit}`E` and the requirements
{lit}`R` of the streams the function takes, as {lit}`Stream.map` of Effect carries them, where the
context asks for the channels, and its elements carry none.
-/

public section

namespace Translator.Effect

/-- What a lowering of a type knows beyond the type: the theory of the package, after whose
namespace the modules take their paths, the module of the theory being written, whose declarations
take their names alone, and whether a stream carries the channels {lit}`E` and {lit}`R`. -/
structure Context where
  /-- The namespace of the theory of the package. -/
  theory : Lean.Name
  /-- The module of the theory being written. -/
  mainModule : Lean.Name
  /-- Whether a stream carries the channels {lit}`E` and {lit}`R`. -/
  channels : Bool

/-- Gives the name of TypeScript that a reference takes in a file of a module of the theory: its
words in Pascal case, as a symbol of its module where the module is another, which the file
imports as a namespace after the last word of the module. -/
def nameOf (context : Context) (reference : Core.Reference) : TypeScript.TypeName :=
  match reference.module with
  | .str _ last =>
    if reference.module == context.mainModule then
      .identifier (TypeScript.pascalCaseOf reference.words)
    else .symbol (.theory last (pathOf context.theory reference.module)
      (TypeScript.pascalCaseOf reference.words))
  | _ => .identifier (TypeScript.pascalCaseOf reference.words)

/-- Tells whether a parameter list consists solely of the one value of the type of one value. -/
@[expose] def isUnitParameters : List Core.NamedType → Bool
  | [.mk _ .unit] => true
  | _ => false

mutual

/-- Gives the type of TypeScript that a type of the core takes. -/
def lowerType (context : Context) : Core.TypeTerm → TypeScript.TypeExpression
  | .rational => .reference (.symbol (.effect "Rational" "Rational")) []
  | .string => .keyword .string
  | .boolean => .keyword .boolean
  | .unit => .keyword .void
  | .character => .keyword .string
  | .natural | .numeric .integer | .numeric .uint8 | .numeric .uint32 | .numeric .float | .numeric .float32
  | .numeric .int32 =>
    .keyword .number
  | .numeric .samples => TypeScript.sampleViewType
  | .numeric .float64Writer => .function [] (TypeScript.floatWriterParameters id) (.keyword .void)
  | .numeric .recordWriter => .function [] (TypeScript.recordWriterParameters id)
      (.tuple [.keyword .number, .keyword .number])
  | .numeric .int32Array => .reference (.identifier "Int32Array") []
  | .numeric .uint32Array => .reference (.identifier "Uint32Array") []
  | .numeric .float32Array => .reference (.identifier "Float32Array") []
  | .numeric .byteArray => .reference (.identifier "Uint8Array") []
  | .numeric .floatArray => .reference (.identifier "Float64Array") []
  | .numeric _ => .keyword .unknown
  | .parameter name => .reference (.identifier name) []
  | .target => .indexed .this (.literal (.string "Target"))
  | .option element => .reference (.symbol (.effect "Option" "Option")) [lowerType context element]
  | .array element => .reference (.identifier "ReadonlyArray") [lowerType context element]
  | .stream element | .sequence element =>
    .reference (.symbol (.effect "Stream" "Stream"))
      (lowerType { context with channels := false } element ::
        if context.channels then [.reference (.identifier "E") [], .reference (.identifier "R") []]
        else [])
  | .product none fields => .tuple ((fields.map (lowerNamedType context)).map (·.2))
  | .product (some _) fields =>
    .object ((fields.map (lowerNamedType context)).map fun (name, type) ↦ .property none name type)
  | .sum left right =>
    .reference (.symbol (.effect "Result" "Result"))
      [lowerType context right, lowerType context left]
  | .computation success failure requirements =>
    .reference (.symbol (.effect "Effect" "Effect"))
      [lowerType context success, lowerType context failure, lowerType context requirements]
  | .computationStream element failure requirements =>
    .reference (.symbol (.effect "Stream" "Stream"))
      [lowerType context element, lowerType context failure, lowerType context requirements]
  | .resumption element result =>
    .reference (.symbol (.effect "Channel" "Channel"))
      [.reference (.symbol (.effect "Array" "NonEmptyReadonlyArray")) [lowerType context element],
        .keyword .never, lowerType context result]
  | .computationResumption element result failure requirements =>
    .reference (.symbol (.effect "Channel" "Channel"))
      [.reference (.symbol (.effect "Array" "NonEmptyReadonlyArray")) [lowerType context element],
        lowerType context failure, lowerType context result, .keyword .unknown,
        .keyword .unknown, .keyword .unknown, lowerType context requirements]
  | .apply constructor argument =>
    .reference (.symbol (.effect "HKT" "Kind"))
      [lowerConstructor context constructor, .keyword .never, .keyword .never, .keyword .never,
        lowerType context argument]
  | .named reference arguments _ =>
    .reference (nameOf context reference) (arguments.map (lowerArgument context))
  -- A function of the one value of the type of one value alone is a function of no parameters, as
  -- a call writes it without arguments.
  | .function typeParameters parameters result =>
    .function (typeParameters.map fun name ↦ .mk .inferred name none none)
      (if isUnitParameters parameters then [] else
        (parameters.map (lowerNamedType context)).map fun (name, type) ↦
          .mk (.identifier name) (some type))
      (lowerType context result)
  | .morphism domain codomain =>
    let (name, type) := lowerNamedType context domain
    let parameter := TypeScript.Parameter.mk (.identifier name) (some type)
    -- A morphism to a function type takes the parameters of the function type after its own.
    match codomain, lowerType context codomain with
    | .function [] .., .function [] parameters result =>
      .function [] (parameter :: parameters) result
    | _, result => .function [] [parameter] result

/-- Gives the type lambda of Effect that a type constructor of the core takes. -/
def lowerConstructor (context : Context) : Core.Constructor → TypeScript.TypeExpression
  | .parameter name => .reference (.identifier name) []
  | .identity label => .reference (nameOf context label) []
  | .option => .reference (.symbol (.effect "Option" "OptionTypeLambda")) []
  | .named reference arguments _ =>
    .reference (nameOf context reference) (arguments.map (lowerArgument context))

/-- Gives the type argument of TypeScript that an argument of the core takes. -/
def lowerArgument (context : Context) : Core.Argument → TypeScript.TypeExpression
  | .type type => lowerType context type
  | .constructor constructor => lowerConstructor context constructor

/-- Gives the name and the type of TypeScript that a field or a parameter of the core takes. -/
def lowerNamedType (context : Context) : Core.NamedType → String × TypeScript.TypeExpression
  | .mk name type => (name, lowerType context type)

end

end Translator.Effect

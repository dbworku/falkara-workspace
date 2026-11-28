/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Translator.Target.Palette.Primitive
public import Translator.Target.TypeScript.Syntax

import Translator.Target.TypeScript.Imports

/-!
# Module

The module defines the module of TypeScript that the primitives of a module of the theory take, a
palette of the editor: the constant `primitives`, an array of the primitives as values of the type
`Primitive` of the module `Palette` of the editor, every type of a port or a parameter as an object
that names its case by `_tag`, as a tagged union of Effect does, and every text of a source as a
string of lines.

## Implementation Notes

The module states the primitives as values that the type of the editor checks, rather than as data
that the editor decodes, so that the build of the editor checks every primitive and the editor
meets no failure to decode one.
-/

public section

namespace Translator.Palette

mutual

/-- Gives the expression of TypeScript that a type of the palette takes, an object that names its
case by `_tag`. -/
def typeExpressionOf : TypeTerm → TypeScript.Expression
  | .variable name =>
    .object [.mk none "_tag" (.literal (.string "Variable")),
      .mk none "name" (.literal (.string name))]
  | .rational => .object [.mk none "_tag" (.literal (.string "Rational"))]
  | .boolean => .object [.mk none "_tag" (.literal (.string "Boolean"))]
  | .string => .object [.mk none "_tag" (.literal (.string "String"))]
  | .unit => .object [.mk none "_tag" (.literal (.string "Unit"))]
  | .product first second =>
    .object [.mk none "_tag" (.literal (.string "Product")),
      .mk none "first" (typeExpressionOf first), .mk none "second" (typeExpressionOf second)]
  | .record name fields =>
    .object [.mk none "_tag" (.literal (.string "Record")),
      .mk none "name" (.literal (.string name)),
      .mk none "fields" (.array (fieldExpressionsOf fields))]
  | .stream element =>
    .object [.mk none "_tag" (.literal (.string "Stream")),
      .mk none "element" (typeExpressionOf element)]
  | .sequence element =>
    .object [.mk none "_tag" (.literal (.string "Sequence")),
      .mk none "element" (typeExpressionOf element)]
  | .named name arguments =>
    .object [.mk none "_tag" (.literal (.string "Named")),
      .mk none "name" (.literal (.string name)),
      .mk none "arguments" (.array (typeExpressionsOf arguments))]
  | .function parameters result =>
    .object [.mk none "_tag" (.literal (.string "Function")),
      .mk none "parameters" (.array (typeExpressionsOf parameters)),
      .mk none "result" (typeExpressionOf result)]

/-- Gives the expressions of TypeScript that types of the palette take, in order. -/
def typeExpressionsOf : List TypeTerm → List TypeScript.Expression
  | [] => []
  | type :: rest => typeExpressionOf type :: typeExpressionsOf rest

/-- Gives the expressions of TypeScript that the fields of a record take, each an object of its name
and its type, in order. -/
def fieldExpressionsOf : List (String × TypeTerm) → List TypeScript.Expression
  | [] => []
  | (name, type) :: rest =>
    .object [.mk none "name" (.literal (.string name)), .mk none "type" (typeExpressionOf type)] ::
      fieldExpressionsOf rest

end

/-- Gives the expression of TypeScript that a port or a parameter takes, an object of its name and
its type. -/
def portExpressionOf (port : Port) : TypeScript.Expression :=
  .object [.mk none "name" (.literal (.string port.name)),
    .mk none "type" (typeExpressionOf port.type)]

/-- Gives the expression of TypeScript that a primitive takes, an object of the type `Primitive` of
the editor. -/
def primitiveExpressionOf (primitive : Primitive) : TypeScript.Expression :=
  .object [
    .mk none "name" (.literal (.string primitive.name)),
    .mk none "declaration" (.literal (.string primitive.declaration.toString)),
    .mk none "title" (.literal (.string primitive.title)),
    .mk none "description" (.literal (.string primitive.description)),
    .mk none "typeParameters"
      (.array (primitive.typeParameters.map fun parameter ↦ .literal (.string parameter))),
    .mk none "inputs" (.array (primitive.inputs.map portExpressionOf)),
    .mk none "outputs" (.array (primitive.outputs.map portExpressionOf)),
    .mk none "parameters" (.array (primitive.parameters.map portExpressionOf)),
    .mk none "source" (.object [
      .mk none "lean" (.literal (.template primitive.source.lean)),
      .mk none "effect" (.literal (.template primitive.source.effect))])]

/-- Gives the module of TypeScript that holds the primitives of a module of the theory, the constant
`primitives` of the type that the module `Palette` of the editor gives, which the module imports as
a type alone. -/
def moduleOf (module : Lean.Name) (primitives : List Primitive) : TypeScript.Module :=
  let statements : List TypeScript.Statement := [
    .constant
      (some { text := s!"The primitives of the theory that `{module}` declares, in the order of \
        their declarations.", addresses := [] })
      true "primitives"
      (some (.reference (.identifier "ReadonlyArray")
        [.reference (.symbol (.package "Palette" "Palette" "Primitive")) []]))
      (.array (primitives.map primitiveExpressionOf))]
  {
    header := s!"Written by the translator from `{module}`, so every change by hand is lost when \
      the translator runs."
    imports := TypeScript.importsOf (statements.flatMap TypeScript.Statement.symbols)
    statements }

end Translator.Palette

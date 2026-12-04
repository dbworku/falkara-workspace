/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Checker.Design.Derived
public import Palette.Primitive
public import TypeScript.Syntax

import TypeScript.Imports

/-!
# Module

The module defines the module of TypeScript that the primitives of the modules of the theory take,
a palette of the editor: the constant {lit}`primitives`, an array of the primitives as values of
the type {lit}`Primitive` of the module {lit}`Palette` of the editor, each telling whether it is a
leaf of the checker and whether it is the delay, with the ports and the parameters of its box in a
diagram of signals where they differ from its own, every type of a port or a parameter as an object
that names its case by {lit}`_tag`, as a tagged union of Effect does, and every text of a source as
a string of lines, the constant {lit}`plumbing`, the plumbing of a diagram of signals as primitives
of the same type, the constant {lit}`operations`, the operations of the type {lit}`Operation` of
the module {lit}`Palette`, each its primitive with the function that computes it, the constant
{lit}`derived`, the derived forms of the type {lit}`Derived` of the module {lit}`Palette`, each its
primitive with the boxes and the wires of its diagram, every value as the schema {lit}`Value` of the
editor encodes it, and the constant {lit}`image`, the identity of the image of the checker that the
palette goes with.

## Implementation Notes

The module states the primitives as values that the type of the editor checks, rather than as data
that the editor decodes, so that the build of the editor checks every primitive and the editor
meets no failure to decode one.
-/

public section

namespace Translator.Palette

mutual

/-- Gives the expression of TypeScript that a type of the palette takes, an object that names its
case by {lit}`_tag`. -/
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

/-- Gives the expression of TypeScript that a primitive takes, an object of the type
{lit}`Primitive` of the editor. -/
def primitiveExpressionOf (primitive : Primitive) : TypeScript.Expression :=
  .object <| [
    .mk none "name" (.literal (.string primitive.name)),
    -- The plumbing of a diagram of signals is no declaration of the theory, so its name is empty.
    .mk none "declaration" (.literal (.string
      (if primitive.declaration.isAnonymous then "" else primitive.declaration.toString))),
    .mk none "title" (.literal (.string primitive.title)),
    .mk none "description" (.literal (.string primitive.description)),
    .mk none "typeParameters"
      (.array (primitive.typeParameters.map fun parameter ↦ .literal (.string parameter))),
    .mk none "inputs" (.array (primitive.inputs.map portExpressionOf)),
    .mk none "outputs" (.array (primitive.outputs.map portExpressionOf)),
    .mk none "parameters" (.array (primitive.parameters.map portExpressionOf)),
    .mk none "leaf" (.literal (.boolean primitive.isLeaf)),
    .mk none "delay" (.literal (.boolean primitive.delay))] ++
  -- A primitive whose box takes in a diagram of signals what it takes elsewhere names no ports of
  -- signals.
  (primitive.signals?.toList.map fun signals ↦ .mk none "signals" (.object [
    .mk none "inputs" (.array (signals.inputs.map portExpressionOf)),
    .mk none "outputs" (.array (signals.outputs.map portExpressionOf)),
    .mk none "parameters" (.array (signals.parameters.map portExpressionOf))])) ++
  [.mk none "source" (.object [
      .mk none "lean" (.literal (.template primitive.source.lean)),
      .mk none "effect" (.literal (.template primitive.source.effect))])]

mutual

/-- Gives the expression of TypeScript that a value takes, as the schema {lit}`Value` of the editor
encodes it: a rational number by the decimal digits of its numerator and its denominator, a boolean,
a pair by its components, and a stream by its opening values and the value that goes on. -/
def valueExpressionOf : Value → TypeScript.Expression
  | .rational numerator denominator =>
    .object [.mk none "numerator" (.literal (.string (toString numerator))),
      .mk none "denominator" (.literal (.string (toString denominator)))]
  | .boolean value => .literal (.boolean value)
  | .pair first second =>
    .object [.mk none "first" (valueExpressionOf first),
      .mk none "second" (valueExpressionOf second)]
  | .stream opening rest =>
    .object [.mk none "opening" (.array (valueExpressionsOf opening)),
      .mk none "rest" (valueExpressionOf rest)]

/-- Gives the expressions of TypeScript that values take, in their order. -/
def valueExpressionsOf : List Value → List TypeScript.Expression
  | [] => []
  | value :: rest => valueExpressionOf value :: valueExpressionsOf rest

end

/-- Gives the expression of TypeScript that a port of a design takes, its box and its name. -/
def designPortExpressionOf (port : Design.Port) : TypeScript.Expression :=
  .object [.mk none "box" (.literal (.string port.box)),
    .mk none "port" (.literal (.string port.port))]

/-- Gives the expression of TypeScript that a derived form takes, an object of the type
{lit}`Derived` of the editor: its primitive, and the boxes and the wires of its diagram, every box
by its id, its primitive, and the values of its parameters. -/
def derivedExpressionOf (primitive : Primitive) (form : Design.Derived) : TypeScript.Expression :=
  .object [.mk none "primitive" (primitiveExpressionOf primitive),
    .mk none "boxes" (.array (form.design.boxes.map fun box ↦ .object [
      .mk none "id" (.literal (.string box.id)),
      .mk none "primitive" (.literal (.string box.primitive)),
      .mk none "values" (.object (box.values.map fun (name, value) ↦
        .mk none name (valueExpressionOf value)))])),
    .mk none "wires" (.array (form.design.wires.map fun wire ↦ .object [
      .mk none "from" (designPortExpressionOf wire.from),
      .mk none "to" (designPortExpressionOf wire.to)]))]

/-- Gives the module of TypeScript that holds the primitives of modules of the theory, the constant
{lit}`primitives` of the type that the module {lit}`Palette` of the editor gives, which the module
imports as a type alone, the plumbing of a diagram of signals of the same type, the operations,
each its primitive with the word of its category and the function of TypeScript that computes it,
and the identity of the image of the checker. -/
def moduleOf (modules : List Lean.Name) (image : String) (primitives : List Primitive)
    (operations : List (Primitive × String × TypeScript.Expression))
    (derived : List (Primitive × Design.Derived)) : TypeScript.Module :=
  let named := ", ".intercalate (modules.map (s!"`{·}`"))
  let primitiveArray := some (.reference (.identifier "ReadonlyArray")
    [.reference (.symbol (.package "Palette" "Palette" "Primitive")) []])
  let statements : List TypeScript.Statement := [
    .constant
      (some { text := s!"The primitives of the theory that {named} \
        {if modules.length == 1 then "declares" else "declare"}, in the order of their \
        declarations.", addresses := [] })
      true "primitives" primitiveArray (.array (primitives.map primitiveExpressionOf)),
    .constant
      (some { text := "The plumbing of a diagram of signals, each with the ports and the \
        parameters that the compiler of the checker gives its kind.", addresses := [] })
      true "plumbing" primitiveArray (.array (plumbing.map primitiveExpressionOf)),
    .constant
      (some { text := "The operations upon signals, each its primitive with the structure of \
        Mathlib that it belongs to and the function that computes it, as the target Effect writes \
        it.", addresses := [] })
      true "operations"
      (some (.reference (.identifier "ReadonlyArray")
        [.reference (.symbol (.package "Palette" "Palette" "Operation")) []]))
      (.array (operations.map fun (primitive, category, operate) ↦
        .object [.mk none "primitive" (primitiveExpressionOf primitive),
          .mk none "category" (.literal (.string category)),
          .mk none "operate" operate])),
    .constant
      (some { text := "The derived forms of a diagram of signals, each its primitive with the \
        diagram that its box stands for, which the checker unfolds before it compiles a \
        design.", addresses := [] })
      true "derived"
      (some (.reference (.identifier "ReadonlyArray")
        [.reference (.symbol (.package "Palette" "Palette" "Derived")) []]))
      (.array (derived.map fun (primitive, form) ↦ derivedExpressionOf primitive form)),
    .constant
      (some { text := "The identity of the image of the checker that the primitives go with, \
        which the checker gives on `/design/capabilities`.", addresses := [] })
      true "image" none (.literal (.string image))]
  {
    header := s!"Written by the palette program from {named}, so every change by hand is lost \
      when the palette program runs."
    imports := TypeScript.importsOf (statements.flatMap TypeScript.Statement.symbols)
    statements }

end Translator.Palette

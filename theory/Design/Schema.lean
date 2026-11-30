/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import TypeScript.Syntax

import TypeScript.Imports

/-!
# Schema

The module defines the forms of JSON that the editor and Lean exchange, each stated once: the design
file, `<Name>.design.json` or `<Name>.wiring.json`, which the editor writes and the reading of
`Checker/Design/Read` reads, and its diagnostics, `<Name>.design.diagnostics.json` or
`<Name>.wiring.diagnostics.json`, which `Checker/Design/Diagnostics` writes and the editor reads.
Every form is a list of definitions, each an object of fields or a union of objects that name their
case by `_tag`, and every field holds a string, a boolean, a finite number, a value of a parameter
as `Checker/Value` reads and writes it, a kind of a refusal of a design, an array, an object from
names to values, or a value of another definition. The module defines as well the module of
TypeScript that a form takes, `Design.theory.ts` and `Diagnostics.theory.ts` in the source of the
editor, the schema of Effect of every definition with its type, which the editor reads and writes
the files by.

## Implementation Notes

A form states what the editor and Lean read and write, and the checks of `TranslatorTest/Design`
hold the reading of a design and the diagnostics that Lean writes to it: every sample design file of
the editor takes the form, a design file without a field that the form requires refuses, one without
an optional field reads, and the diagnostics take the form, with no field that the form lacks. So a
field added to the reading, the diagnostics, or the form alone fails a check, and the editor never
states a form of its own.

A design file holds fields that Lean reads and keeps none of, the position of a box and the name
that the person gave it, as the editor writes them into the same file.

A value of a parameter is a rational number, which the editor holds as a rational number of Effect
rather than as the text of its numerator and its denominator, so its schema is the one of the module
`Value` of the editor, which the form names rather than states, and a kind of refusal is one of the
kinds that the palette lists, `refusalKinds` of `Palette.theory.ts`, which the program `palette`
writes from `DesignRefusal.kinds`.

A definition of a union names its type before its schema, as a schema of a recursive union infers no
type, and a field of a union that names a definition after it or the union itself takes the schema
of the definition by `Schema.suspend`, as the definition is not yet bound where the field is read.
-/

public section

namespace Translator.Schema

/-- The shape of the value of a field of a form of JSON. -/
inductive Shape where
  /-- A string. -/
  | string
  /-- A boolean. -/
  | boolean
  /-- A finite number. -/
  | number
  /-- A value of a parameter or of an output, a rational number, a pair, or a stream, as
  `Checker/Value` reads and writes it. -/
  | value
  /-- The name of a kind of a refusal of a design, one of `DesignRefusal.kinds`. -/
  | refusalKind
  /-- An array of values of a shape. -/
  | array (element : Shape)
  /-- An object from names to values of a shape. -/
  | record (value : Shape)
  /-- A value of a definition of the same form, by its name. -/
  | named (name : String)
  deriving Repr, BEq

/-- A field of a case of a union of a form of JSON. -/
structure Field where
  /-- The name of the field. -/
  name : String
  /-- What the field holds, in a sentence. -/
  documentation : String
  /-- The shape of the value of the field. -/
  shape : Shape
  deriving Repr, BEq

/-- A field of an object of a form of JSON, which the object may leave out where it is optional. -/
structure ObjectField extends Field where
  /-- Whether an object may leave the field out. -/
  optional : Bool := false
  deriving Repr, BEq

/-- A case of a union of a form of JSON, an object that names the case by `_tag`. -/
structure Case where
  /-- The name of the case, which the field `_tag` holds. -/
  tag : String
  /-- The fields of the case besides `_tag`, none of which a case leaves out. -/
  fields : List Field
  deriving Repr, BEq

/-- A definition of a form of JSON. -/
inductive Definition where
  /-- An object of fields, by its name and its documentation. -/
  | object (name documentation : String) (fields : List ObjectField)
  /-- A union of objects, each of which names its case by `_tag`, by its name and its
  documentation. -/
  | union (name documentation : String) (cases : List Case)
  deriving Repr, BEq

/-- Gives the name of a definition. -/
def Definition.name : Definition → String
  | .object name .. | .union name .. => name

/-- A form of JSON, the definitions of a file of the editor, each after the definitions that it
names but itself and those of a union. -/
structure Form where
  /-- The name of the module of the editor that the form takes, such as `Design` for
  `Design.theory.ts`. -/
  name : String
  /-- The definitions of the form, the last the definition of the whole file. -/
  definitions : List Definition
  deriving Repr, BEq

/-- The form of a design file, `<Name>.design.json` or `<Name>.wiring.json`, which the editor writes
and Lean reads. -/
def design : Form where
  name := "Design"
  definitions := [
    .object "Position" "A place on the canvas, from its origin, which has no edge, so that a place \
        left of or above the origin is negative, measured in CSS pixels. Lean takes a position of \
        every box and keeps none."
      [{ name := "x", documentation := "The distance right of the origin, negative to its left.",
          shape := .number },
        { name := "y", documentation := "The distance below the origin, negative above it.",
          shape := .number }],
    .object "Port" "A port of a box: the box by its id, and the port by the name that the \
        primitive of the box gives it."
      [{ name := "box", documentation := "The id of the box that the port is on.",
          shape := .string },
        { name := "port", documentation := "The name of the port among the inputs or the outputs \
            of the primitive of the box.", shape := .string }],
    .object "Box" "A box: a primitive of the theory placed in a design."
      [{ name := "id", documentation := "The name that the box goes by in the design, which no \
            other box of the design shares.", shape := .string },
        { name := "primitive", documentation := "The name of the primitive that the box is, as the \
            palette lists it.", shape := .string },
        { name := "name", documentation := "The name that the person gave the box, which the \
            canvas and the inspector show in place of the title of its primitive and its number, \
            none while the person gave it none. Lean reads no name, as it names a box by its id.",
          shape := .string, optional := true },
        { name := "position", documentation := "Where the top left corner of the box lies on the \
            canvas.", shape := .named "Position" },
        { name := "parameters", documentation := "The text of every parameter of the box as it is \
            written in Lean, by the name of the parameter. A text that is not blank is what Lean \
            elaborates in place of the value of the parameter, which only the program `design` \
            does.", shape := .record .string },
        { name := "values", documentation := "The value of every parameter of the box that takes \
            one in place of a text, written in the fields of its type rather than in Lean, by the \
            name of the parameter, none while no parameter of the box was given a value.",
          shape := .record .value, optional := true }],
    .object "Wire" "A wire, from an output port of a box to an input port of another."
      [{ name := "from", documentation := "The output port that the wire leaves.",
          shape := .named "Port" },
        { name := "to", documentation := "The input port that the wire enters.",
          shape := .named "Port" }],
    .object "Design" "A design: the boxes of an application and the wires between them, which the \
        name of its file names."
      [{ name := "boxes", documentation := "The boxes, in the order that the design places them.",
          shape := .array (.named "Box") },
        { name := "wires", documentation := "The wires, in the order that the design draws them.",
          shape := .array (.named "Wire") }]]

/-- The form of the diagnostics of a design, `<Name>.design.diagnostics.json` or
`<Name>.wiring.diagnostics.json`, which Lean writes and the editor reads. -/
def diagnostics : Form where
  name := "Diagnostics"
  definitions := [
    .object "Refusal" "A refusal of a design: the way that Lean refuses it, the box, the port, and \
        the parameter that it names where it names them, and its message."
      [{ name := "kind", documentation := "The way that Lean refuses the design.",
          shape := .refusalKind },
        { name := "box", documentation := "The id of the box that the refusal names, where it \
            names one.", shape := .string, optional := true },
        { name := "port", documentation := "The name of the port of the box that the refusal \
            names, the input port where it names a wire into it, where it names one.",
          shape := .string, optional := true },
        { name := "parameter", documentation := "The name of the parameter of the box that the \
            refusal names, where it names one.", shape := .string, optional := true },
        { name := "message", documentation := "What Lean says of the refusal, for a person to \
            read.", shape := .string }],
    .object "Term" "What the diagnostics say of a box that the kernel of Lean checks and the \
        program `design` translates."
      [{ name := "lean", documentation := "The term of the box in Lean, which the kernel checks.",
          shape := .string },
        { name := "effect", documentation := "The expression of the box in Effect.",
          shape := .string },
        { name := "binding", documentation := "The name that the program of the design binds the \
            expression to and exports.", shape := .string }],
    .union "Selection" "A function of the plumbing of a diagram of signals, which gives a value \
        from its argument by its components: the argument itself, the first or the second \
        component of what a selection gives, or the pair of what two selections give."
      [{ tag := "Whole", fields := [] },
        { tag := "First", fields := [
          { name := "of", documentation := "The selection of whose value the first component is \
              taken.", shape := .named "Selection" }] },
        { tag := "Second", fields := [
          { name := "of", documentation := "The selection of whose value the second component is \
              taken.", shape := .named "Selection" }] },
        { tag := "Pair", fields := [
          { name := "first", documentation := "The selection of the first component of the pair.",
            shape := .named "Selection" },
          { name := "second", documentation := "The selection of the second component of the \
              pair.", shape := .named "Selection" }] }],
    .union "Wiring" "A term of the grammar of the wiring of machines without its types, which the \
        checker compiles a diagram of signals into: the machine of a leaf box by its id, the \
        identity machine, the machine of a function of the plumbing, two machines in series or \
        side by side, and the feedback of a machine."
      [{ tag := "Box", fields := [
          { name := "id", documentation := "The id of the leaf box whose machine the term is.",
            shape := .string }] },
        { tag := "Identity", fields := [] },
        { tag := "OfFunction", fields := [
          { name := "selection", documentation := "The function of the plumbing that the machine \
              applies to every input.", shape := .named "Selection" }] },
        { tag := "Series", fields := [
          { name := "first", documentation := "The machine whose outputs the second takes as its \
              inputs.", shape := .named "Wiring" },
          { name := "second", documentation := "The machine that takes the outputs of the first.",
            shape := .named "Wiring" }] },
        { tag := "Parallel", fields := [
          { name := "first", documentation := "The machine of the first components of the inputs \
              and the outputs.", shape := .named "Wiring" },
          { name := "second", documentation := "The machine of the second components of the \
              inputs and the outputs.", shape := .named "Wiring" }] },
        { tag := "Feedback", fields := [
          { name := "body", documentation := "The machine whose second part of every output is \
              fed back as the second part of its next input.", shape := .named "Wiring" }] }],
    .union "State" "The state that a term of the wiring starts from: the one state of a machine of \
        a function or of an identity machine, the state of a leaf box or the initial value of a \
        delay box by its id, or the pair of two states."
      [{ tag := "Unit", fields := [] },
        { tag := "Box", fields := [
          { name := "id", documentation := "The id of the leaf box whose state it is.",
            shape := .string }] },
        { tag := "Delay", fields := [
          { name := "id", documentation := "The id of the delay box whose initial value it is.",
            shape := .string }] },
        { tag := "Pair", fields := [
          { name := "first", documentation := "The first state of the pair.",
            shape := .named "State" },
          { name := "second", documentation := "The second state of the pair.",
            shape := .named "State" }] }],
    .object "Run" "The run of a diagram of signals that Lean accepts: the term that the checker \
        compiles it into, the state that the term starts from, the input boxes in the order of the \
        product of the inputs, and the first values of its outputs, which the kernel of Lean \
        computes, against which a run of the term is checked."
      [{ name := "term", documentation := "The term of the wiring that the diagram compiles into.",
          shape := .named "Wiring" },
        { name := "state", documentation := "The state that the term starts from.",
          shape := .named "State" },
        { name := "inputs", documentation := "The ids of the input boxes, in the order of the \
            product of the inputs.", shape := .array .string },
        { name := "outputs", documentation := "The first values of the outputs of the diagram, as \
            the kernel of Lean computes them.", shape := .array .value }],
    .object "Diagnostics" "The diagnostics of a design, which the program `design` writes and the \
        checker answers alike: whether Lean accepts the design, every refusal, the type and the \
        term of every box that Lean checks, by the id of the box, and the run of a diagram of \
        signals that Lean accepts."
      [{ name := "design", documentation := "The name of the design, which the name of its file \
            gives.", shape := .string },
        { name := "accepted", documentation := "Whether Lean accepts the design, which it does \
            where it refuses no part of it.", shape := .boolean },
        { name := "refusals", documentation := "The refusals of the design, in the order that \
            Lean meets them.", shape := .array (.named "Refusal") },
        { name := "types", documentation := "The type in Lean of the term of every box that the \
            kernel of Lean checks, by the id of the box.", shape := .record .string },
        { name := "terms", documentation := "What the diagnostics say of every box that the \
            kernel of Lean checks and the program `design` translates, by the id of the box.",
          shape := .record (.named "Term") },
        { name := "run", documentation := "The run of a diagram of signals that Lean accepts, none \
            for a design and for a refused diagram.", shape := .named "Run",
          optional := true }]]

/-- Gives the expression of TypeScript of a member of the module `Schema` of Effect. -/
def schemaMember (member : String) : TypeScript.Expression :=
  .symbol (.effect "Schema" member)

/-- Gives the type of TypeScript of the schema of a definition, `Schema.Codec<Name>`. -/
def codecOf (name : String) : TypeScript.TypeExpression :=
  .reference (.symbol (.effect "Schema" "Codec")) [.reference (.identifier name) []]

/-- Gives the expression of the schema of a shape, given whether a definition that it names takes
its schema by `Schema.suspend`. -/
def Shape.schemaOf (suspended : String → Bool) : Shape → TypeScript.Expression
  | .string => schemaMember "String"
  | .boolean => schemaMember "Boolean"
  | .number => schemaMember "Finite"
  | .value => .symbol (.package "Value" "Value" "Value")
  | .refusalKind =>
    .call (schemaMember "Literals") [.symbol (.package "Palette" "Palette.theory" "refusalKinds")]
  | .array element => .call (schemaMember "Array") [element.schemaOf suspended]
  | .record entry => .call (schemaMember "Record") [schemaMember "String", entry.schemaOf suspended]
  | .named name =>
    if suspended name then
      .call (schemaMember "suspend") [.arrow [] [] .inline (some (codecOf name))
        (.expression (.identifier name))]
    else .identifier name

/-- Gives the type of TypeScript of the values of a shape. -/
def Shape.typeOf : Shape → TypeScript.TypeExpression
  | .string => .keyword .string
  | .boolean => .keyword .boolean
  | .number => .keyword .number
  | .value => .reference (.symbol (.package "Value" "Value" "Value")) []
  | .refusalKind =>
    .indexed (.query (.symbol (.package "Palette" "Palette.theory" "refusalKinds")))
      (.keyword .number)
  | .array element => .reference (.identifier "ReadonlyArray") [element.typeOf]
  | .record entry =>
    .reference (.identifier "Readonly") [.reference (.identifier "Record") [.keyword .string,
      entry.typeOf]]
  | .named name => .reference (.identifier name) []

/-- Gives the documentation comment of a text, which cites no address. -/
def documentationOf (text : String) : Option TypeScript.Documentation :=
  some { text, addresses := [] }

/-- Gives the statements of a definition, given the names of the definitions before it: the schema
of an object, every field by its documentation and every optional one by `Schema.optionalKey`, and
its type, `typeof <Name>.Type`, or the type of a union, every case an object type that names it by
`_tag` with the documentation of every field, and its schema, `Schema.Union` of a
`Schema.TaggedStruct` for every case. A field that names a definition after it or the definition
itself takes its schema by `Schema.suspend`. -/
def Definition.statementsOf (before : List String) : Definition → List TypeScript.Statement
  | .object name documentation fields => [
      .constant (documentationOf documentation) true name none
        (.call (schemaMember "Struct") [.object (fields.map fun field ↦
          let schema := field.shape.schemaOf (!before.contains ·)
          .mk (documentationOf field.documentation) field.name
            (if field.optional then .call (schemaMember "optionalKey") [schema] else schema))]),
      .typeAlias (documentationOf documentation) true name [] (.query (.qualified name "Type"))]
  | .union name documentation cases => [
      .typeAlias (documentationOf documentation) true name []
        (.union (cases.map fun case ↦ .object
          (.property none "_tag" (.literal (.string case.tag)) :: case.fields.map fun field ↦
            .property (documentationOf field.documentation) field.name field.shape.typeOf))),
      .constant (documentationOf documentation) true name (some (codecOf name))
        (.call (schemaMember "Union") [.array (cases.map fun case ↦
          .call (schemaMember "TaggedStruct") [.literal (.string case.tag),
            .object (case.fields.map fun field ↦
              .mk none field.name (field.shape.schemaOf (!before.contains ·)))])])]

/-- Gives the module of TypeScript of a form, the statements of its definitions in their order,
named after the declaration that states the form. -/
def Form.moduleOf (form : Form) (declaration : Lean.Name) : TypeScript.Module :=
  let statements := form.definitions.zipIdx.flatMap fun (definition, index) ↦
    definition.statementsOf ((form.definitions.take index).map (·.name))
  {
    header := s!"Written by the translator from `{declaration}`, so every change by hand is lost \
      when the translator runs."
    imports := TypeScript.importsOf (statements.flatMap TypeScript.Statement.symbols)
    statements }

end Translator.Schema

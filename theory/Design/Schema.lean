/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Checker.Design.Read
public import TypeScript.Syntax

import TypeScript.Imports

/-!
# Schema

The module defines the forms of JSON that the editor and Lean exchange, each stated once: the design
file, {lit}`<Name>.design.json` or {lit}`<Name>.wiring.json`, which the editor writes and the
reading of {lit}`Checker/Design/Read` reads, its diagnostics, {lit}`<Name>.design.diagnostics.json`
or {lit}`<Name>.wiring.diagnostics.json`, which {lit}`Checker/Design/Diagnostics` writes and the
editor reads, and a value of a parameter or of an output, which {lit}`Checker/Value` reads and
writes. Every form is a list of definitions, each an object of fields with the invariants that it
holds, a union of objects that name their case by {lit}`_tag`, a union of a rational number and of
objects that the fields they hold tell apart, or a list of names, and every field holds a string, a
boolean, a finite number, a value of a parameter, one of the names of a list, an array, an object
from names to values, or a value of another definition. The module defines as well the module of
TypeScript that a form takes, {lit}`Design.theory.ts`, {lit}`Diagnostics.theory.ts`, and
{lit}`Value.theory.ts` in the source of the editor, the schema of Effect of every definition with
its type, which the editor reads and writes the files by.

## Implementation Notes

A form states what the editor and Lean read and write, and the checks of
{lit}`TranslatorTest/Design` hold the reading of a design, the diagnostics that Lean writes to it,
and the reading and the writing of a value to it: every sample design file of the editor takes the
form, a design file without a field that the form requires refuses, one without an optional field
reads, the diagnostics take the form, with no field that the form lacks, and so do the values that
Lean writes, and a value without a field refuses. So a field added to the reading, the diagnostics,
the value, or the form alone fails a check, and the editor never states a form of its own.

A design file holds fields that Lean reads and keeps none of, the position of a box, the name
that the person gave it, and the package that the program of the design ships as, as the editor
writes them into the same file. The design holds the
invariants of {name}`Translator.Design.invariants`, which the reading of a design holds a file to,
and which the schema of a design checks with the message of the refusal of each, so the editor and
Lean refuse the same files alike.

A value of a parameter is a rational number, which the editor holds as a rational number of Effect,
in lowest terms, rather than as the text of its numerator and its denominator, so the schema of a
rational number decodes its JSON into one, after it checks that the denominator is positive, and a
field of another form names the schema of a value of the module {lit}`Value` of the editor, which
gives the one that the program writes. A kind of refusal is one of the names of
{name}`Translator.DesignRefusal.kinds`, which the form of the diagnostics lists.

A definition of a union names its type before its schema, as a schema of a recursive union infers no
type, and a field of a union that names a definition after it or the union itself takes the schema
of the definition by {lit}`Schema.suspend`, as the definition is not yet bound where the field is
read. A union that holds a rational number names the type of its JSON as well, as its JSON is not
the value that the editor holds.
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
  {lit}`Checker/Value` reads and writes it and the form {lit}`value` states it. -/
  | value
  /-- One of the names that a list of names of the same form holds, by the name of the list. -/
  | literal (name : String)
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

/-- A case of a union of a form of JSON, an object that names the case by {lit}`_tag`. -/
structure Case where
  /-- The name of the case, which the field {lit}`_tag` holds. -/
  tag : String
  /-- The fields of the case besides {lit}`_tag`, none of which a case leaves out. -/
  fields : List Field
  deriving Repr, BEq

/-- A case of a union of a form of JSON that names no case, which the fields that it holds tell
apart from the other cases. -/
inductive Variant where
  /-- A rational number, an object of its numerator, an integer, and its denominator, a positive
  integer, each a string of decimal digits after its sign, as a number of JavaScript holds an
  integer exactly only up to {lit}`2 ^ 53`, which the editor holds as a rational number of
  Effect. -/
  | rational
  /-- A boolean, {lit}`true` or {lit}`false` of JSON, which the editor holds as a boolean. -/
  | boolean
  /-- An object of fields, none of which it leaves out. -/
  | object (fields : List Field)
  deriving Repr, BEq

/-- A definition of a form of JSON. -/
inductive Definition where
  /-- An object of fields, by its name and its documentation, with the invariants of a design that
  it holds beside its fields. -/
  | object (name documentation : String) (fields : List ObjectField)
    (invariants : List Design.Invariant := [])
  /-- A union of objects, each of which names its case by {lit}`_tag`, by its name and its
  documentation. -/
  | union (name documentation : String) (cases : List Case)
  /-- A union of cases that name no case, each told apart from the others by the fields that it
  holds, by its name and its documentation. -/
  | variants (name documentation : String) (cases : List Variant)
  /-- A list of names, by its name and its documentation, which a field of a shape
  {name}`Shape.literal` holds one of. -/
  | literals (name documentation : String) (values : List String)
  deriving Repr, BEq

/-- Gives the name of a definition. -/
def Definition.name : Definition → String
  | .object name .. | .union name .. | .variants name .. | .literals name .. => name

/-- A form of JSON, the definitions of a file of the editor, each after the definitions that it
names but itself and those of a union. -/
structure Form where
  /-- The name of the module of the editor that the form takes, such as {lit}`Design` for
  {lit}`Design.theory.ts`. -/
  name : String
  /-- The definitions of the form, the last the definition of the whole file. -/
  definitions : List Definition
  deriving Repr, BEq

/-- The form of a design file, {lit}`<Name>.design.json` or {lit}`<Name>.wiring.json`, which the
editor writes and Lean reads. -/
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
    .literals "packageKinds" "The ways that the package of a design ships: as a library that \
        other packages import, as an application that npm installs as a command, or as a private \
        package that is never published." Design.packageKinds,
    .object "Package" "The package of npm that the program of a design ships as. Lean takes the \
        package of a design and keeps none."
      [{ name := "name", documentation := "The name of the package on npm, with its scope where it \
            has one.", shape := .string },
        { name := "kind", documentation := "How the package ships.",
          shape := .literal "packageKinds" }],
    .object "Design" "A design: the boxes of an application and the wires between them, which the \
        name of its file names."
      [{ name := "boxes", documentation := "The boxes, in the order that the design places them.",
          shape := .array (.named "Box") },
        { name := "wires", documentation := "The wires, in the order that the design draws them.",
          shape := .array (.named "Wire") },
        { name := "package", documentation := "The package of npm that the program of the design \
            ships as, none while the person chose none.", shape := .named "Package",
          optional := true }]
      Design.invariants]

/-- The form of the diagnostics of a design, {lit}`<Name>.design.diagnostics.json` or
{lit}`<Name>.wiring.diagnostics.json`, which Lean writes and the editor reads. -/
def diagnostics : Form where
  name := "Diagnostics"
  definitions := [
    .literals "refusalKinds" "The names of every way that Lean refuses a design."
      DesignRefusal.kinds,
    .object "Refusal" "A refusal of a design: the way that Lean refuses it, the box, the port, and \
        the parameter that it names where it names them, and its message."
      [{ name := "kind", documentation := "The way that Lean refuses the design.",
          shape := .literal "refusalKinds" },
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
        component of what a selection gives, the pair of what two selections give, or the value of \
        a constant box, whatever the argument."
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
              pair.", shape := .named "Selection" }] },
        { tag := "Constant", fields := [
          { name := "id", documentation := "The id of the constant box whose value the selection \
              gives.", shape := .string }] }],
    .union "ValueType" "A type of the values of a signal, as a target writes it apart from Lean: \
        a rational number, a boolean, the one value, or the pair of the values of two types."
      [{ tag := "Rational", fields := [] },
        { tag := "Boolean", fields := [] },
        { tag := "Unit", fields := [] },
        { tag := "Pair", fields := [
          { name := "first", documentation := "The type of the first component of the pair.",
            shape := .named "ValueType" },
          { name := "second", documentation := "The type of the second component of the pair.",
            shape := .named "ValueType" }] }],
    .union "Wiring" "A term of the grammar of the wiring of machines, which the checker compiles a \
        diagram of signals into: the machine of a leaf box by its id, the identity machine, the \
        machine of a function of the plumbing, two machines in series or side by side, and the \
        feedback of a machine, with the type of the values that the plumbing carries, which a \
        target writes the plumbing by."
      [{ tag := "Box", fields := [
          { name := "id", documentation := "The id of the leaf box whose machine the term is.",
            shape := .string }] },
        { tag := "Identity", fields := [
          { name := "type", documentation := "The type of the values that the machine gives as it \
              takes them.", shape := .named "ValueType" }] },
        { tag := "OfFunction", fields := [
          { name := "domain", documentation := "The type of the inputs that the function of the \
              plumbing takes.", shape := .named "ValueType" },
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

/-- The form of a value of a parameter of a box or of an output of a diagram of signals, which the
editor writes into a design file and reads from the diagnostics, and {lit}`Checker/Value` reads and
writes. -/
def value : Form where
  name := "Value"
  definitions := [
    .variants "Value" "A value of a parameter of a box or of an output of a diagram of signals: a \
        rational number, a boolean, a pair of two values, or a stream, which opens with values and \
        goes on with one value forever."
      [.rational, .boolean,
        .object [
          { name := "first", documentation := "The first component of the pair.",
            shape := .named "Value" },
          { name := "second", documentation := "The second component of the pair.",
            shape := .named "Value" }],
        .object [
          { name := "opening", documentation := "The values that the stream opens with, in their \
              order.", shape := .array (.named "Value") },
          { name := "rest", documentation := "The value that the stream goes on with forever after \
              its opening.", shape := .named "Value" }]]]

/-- Gives the expression of TypeScript of a member of the module {lit}`Schema` of Effect. -/
def schemaMember (member : String) : TypeScript.Expression :=
  .symbol (.effect "Schema" member)

/-- Tells whether a definition of a form is a union of variants, whose JSON is not the value that
the editor holds. -/
def Form.isVariants (form : Form) (name : String) : Bool :=
  form.definitions.any fun
    | .variants other .. => other == name
    | _ => false

/-- Gives the type of TypeScript of the schema of a definition of a form, {lit}`Schema.Codec<Name>`,
or {lit}`Schema.Codec<Name, NameEncoded>` for a union of variants. -/
def Form.codecOf (form : Form) (name : String) : TypeScript.TypeExpression :=
  .reference (.symbol (.effect "Schema" "Codec")) (.reference (.identifier name) [] ::
    if form.isVariants name then [.reference (.identifier s!"{name}Encoded") []] else [])

/-- Gives the expression of the schema of a shape, given the type of the schema of a definition and
whether a definition that it names takes its schema by {lit}`Schema.suspend`. -/
def Shape.schemaOf (codecOf : String → TypeScript.TypeExpression) (suspended : String → Bool) :
    Shape → TypeScript.Expression
  | .string => schemaMember "String"
  | .boolean => schemaMember "Boolean"
  | .number => schemaMember "Finite"
  | .value => .symbol (.package "Value" "Value" "Value")
  | .literal name => .call (schemaMember "Literals") [.identifier name]
  | .array element => .call (schemaMember "Array") [element.schemaOf codecOf suspended]
  | .record entry =>
    .call (schemaMember "Record") [schemaMember "String", entry.schemaOf codecOf suspended]
  | .named name =>
    if suspended name then
      .call (schemaMember "suspend") [.arrow [] [] .inline (some (codecOf name))
        (.expression (.identifier name))]
    else .identifier name

/-- Gives the type of TypeScript of the values of a shape, or of their JSON, given whether a
definition is a union of variants, whose JSON is a type of its own. The JSON of a value of a
parameter is of no type that the form states, as another form states it. -/
def Shape.typeOf (encoded : Bool) (isVariants : String → Bool) :
    Shape → TypeScript.TypeExpression
  | .string => .keyword .string
  | .boolean => .keyword .boolean
  | .number => .keyword .number
  | .value => if encoded then .keyword .unknown
    else .reference (.symbol (.package "Value" "Value" "Value")) []
  | .literal name => .indexed (.query (.identifier name)) (.keyword .number)
  | .array element => .reference (.identifier "ReadonlyArray") [element.typeOf encoded isVariants]
  | .record entry =>
    .reference (.identifier "Readonly") [.reference (.identifier "Record") [.keyword .string,
      entry.typeOf encoded isVariants]]
  | .named name =>
    .reference (.identifier (if encoded && isVariants name then s!"{name}Encoded" else name)) []

/-- Gives the documentation comment of a text, which cites no address. -/
def documentationOf (text : String) : Option TypeScript.Documentation :=
  some { text, addresses := [] }

/-- Gives the check of Effect that an invariant of a design takes, a filter of the value of the
definition that holds it, {lit}`value`, which refuses at the field of the invariant with the message
of the invariant, its first letter capitalized: the filter tells whether every element of the array
at the field is the first that agrees with it at every path of the key, or whether every path of
every element of the array at the field gives the value that the key of an element of the array at
the target field gives, every value compared by {lit}`===`, as the values of the invariants are
strings. -/
def invariantFilterOf (invariant : Design.Invariant) : TypeScript.Expression :=
  let pathOf := fun (root : String) (path : List String) ↦
    path.foldl TypeScript.Expression.member (.identifier root)
  let allOf := fun (conditions : List TypeScript.Expression) ↦ match conditions with
    | [] => .literal (.boolean true)
    | first :: rest => rest.foldl (.binary .and) first
  -- A method of the array at a field of the value with an arrow function of parameters.
  let methodOf := fun (field method : String) (parameters : List String)
      (body : TypeScript.Expression) ↦
    TypeScript.Expression.call (.member (.member (.identifier "value") field) method)
      [.arrow [] (parameters.map fun parameter ↦ .mk (.identifier parameter) none) .inline none
        (.expression body)]
  let (field, holds) := match invariant with
    | .distinct field key _ => (field, methodOf field "every" ["element", "index"]
      (.binary .strictEquals (methodOf field "findIndex" ["other"] (allOf (key.map fun path ↦
        .binary .strictEquals (pathOf "other" path) (pathOf "element" path))))
        (.identifier "index")))
    | .joins field paths target key _ => (field, methodOf field "every" ["element"]
      (allOf (paths.map fun path ↦ methodOf target "some" ["other"]
        (.binary .strictEquals (pathOf "other" key) (pathOf "element" path)))))
  .call (schemaMember "makeFilter") [.arrow [] [.mk (.identifier "value") none] .inline none
    (.expression (.conditional holds (.literal (.boolean true)) (.object [
      .mk none "path" (.array [.literal (.string field)]),
      .mk none "issue" (.literal (.string invariant.message.capitalize))])))]

/-- Gives the schema of a rational number, the object of its numerator and its denominator, each a
string of decimal digits after its sign, the denominator positive, decoded into a rational number of
Effect in lowest terms and encoded back from its numerator and its denominator. The decoding takes
the rational number of a positive denominator alone, which the schema checks before, so
{lit}`Rational.makeUnsafe` meets no denominator of zero. -/
def rationalSchema : TypeScript.Expression :=
  let digits := schemaMember "BigIntFromString"
  let rational := TypeScript.Expression.identifier "rational"
  .call (.member (.call (schemaMember "Struct") [.object [
      .mk (documentationOf "The numerator, an integer.") "numerator" digits,
      .mk (documentationOf "The denominator, a positive integer.") "denominator"
        (.call (.member digits "check") [.call (schemaMember "isGreaterThanBigInt")
          [.literal (.bigInt 0)]])]]) "pipe")
    [.call (schemaMember "decodeTo") [schemaMember "Rational",
      .call (.symbol (.effect "SchemaTransformation" "transform")) [.object [
        .mk none "decode" (.arrow [] [.mk (.object [("numerator", .identifier "numerator"),
            ("denominator", .identifier "denominator")]) none] .inline none
          (.expression (.call (.symbol (.effect "Rational" "makeUnsafe"))
            [.identifier "numerator", .identifier "denominator"]))),
        .mk none "encode" (.arrow [] [.mk (.identifier "rational") none] .inline none
          (.expression (.parenthesized (.object [
            .mk none "numerator" (.member rational "numerator"),
            .mk none "denominator" (.member rational "denominator")]))))]]]]

/-- Gives the statements of a definition of a form, given the names of the definitions before it:
the schema of an object, every field by its documentation and every optional one by
{lit}`Schema.optionalKey`, checked by the filter of every invariant that it holds, and its type,
{lit}`typeof <Name>.Type`; the type of a union, every case an object type that names it by
{lit}`_tag` with the documentation of every field, and its schema, {lit}`Schema.Union` of a
{lit}`Schema.TaggedStruct` for every case; the type of a union of variants, every case a rational
number of Effect or an object type with the documentation of every field, the type of its JSON, and
its schema, {lit}`Schema.Union` of the schema of a rational number and of a {lit}`Schema.Struct` for
every other case; or the list of names as a constant array. A field that names a definition after it
or the definition itself takes its schema by {lit}`Schema.suspend`. -/
def Definition.statementsOf (form : Form) (before : List String) :
    Definition → List TypeScript.Statement
  | .object name documentation fields invariants =>
    let schema := TypeScript.Expression.call (schemaMember "Struct")
      [.object (fields.map fun field ↦
        let schema := field.shape.schemaOf form.codecOf (!before.contains ·)
        .mk (documentationOf field.documentation) field.name
          (if field.optional then .call (schemaMember "optionalKey") [schema] else schema))]
    [ .constant (documentationOf documentation) true name none
        (if invariants.isEmpty then schema else .call (.member schema "pipe")
          [.call (schemaMember "check") (invariants.map invariantFilterOf)]),
      .typeAlias (documentationOf documentation) true name [] (.query (.qualified name "Type"))]
  | .union name documentation cases => [
      .typeAlias (documentationOf documentation) true name []
        (.union (cases.map fun case ↦ .object
          (.property none "_tag" (.literal (.string case.tag)) :: case.fields.map fun field ↦
            .property (documentationOf field.documentation) field.name
              (field.shape.typeOf false form.isVariants)))),
      .constant (documentationOf documentation) true name (some (form.codecOf name))
        (.call (schemaMember "Union") [.array (cases.map fun case ↦
          .call (schemaMember "TaggedStruct") [.literal (.string case.tag),
            .object (case.fields.map fun field ↦
              .mk none field.name (field.shape.schemaOf form.codecOf (!before.contains ·)))])])]
  | .variants name documentation cases =>
    let typeOf := fun (encoded : Bool) ↦ TypeScript.TypeExpression.union (cases.map fun
      | .rational =>
        if encoded then .object [
          .property (documentationOf "The numerator, an integer, in decimal digits after its \
            sign.") "numerator" (.keyword .string),
          .property (documentationOf "The denominator, a positive integer, in decimal digits.")
            "denominator" (.keyword .string)]
        else .reference (.symbol (.effect "Rational" "Rational")) []
      | .boolean => .keyword .boolean
      | .object fields => .object (fields.map fun field ↦
        .property (documentationOf field.documentation) field.name
          (field.shape.typeOf encoded form.isVariants)))
    [ .typeAlias (documentationOf documentation) true name [] (typeOf false),
      .typeAlias (documentationOf s!"The JSON of a value of `{name}`, which its schema decodes.")
        true s!"{name}Encoded" [] (typeOf true),
      .constant (documentationOf documentation) true name (some (form.codecOf name))
        (.call (schemaMember "Union") [.array (cases.map fun
          | .rational => rationalSchema
          | .boolean => schemaMember "Boolean"
          | .object fields => .call (schemaMember "Struct") [.object (fields.map fun field ↦
            .mk none field.name (field.shape.schemaOf form.codecOf (!before.contains ·)))])])]
  | .literals name documentation values => [
      .constant (documentationOf documentation) true name none
        (.asConst (.array (values.map (.literal <| .string ·))))]

/-- Gives the module of TypeScript of a form, the statements of its definitions in their order,
named after the declaration that states the form. -/
def Form.moduleOf (form : Form) (declaration : Lean.Name) : TypeScript.Module :=
  let statements := form.definitions.zipIdx.flatMap fun (definition, index) ↦
    definition.statementsOf form ((form.definitions.take index).map (·.name))
  {
    header := s!"Written by the design program from `{declaration}`, so every change by hand is \
      lost when the design program runs."
    imports := TypeScript.importsOf (statements.flatMap TypeScript.Statement.symbols)
    statements }

end Translator.Schema

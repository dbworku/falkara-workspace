module

meta import Checker.Design.Diagnostics
meta import Design.Schema
meta import Lean.Data.Json.Parser
meta import Lean.Data.Json.Printer
meta import TypeScript.Print

/-!
# Schema

The module defines the checks of the forms of JSON that the editor and Lean exchange against the
reading of a design, the diagnostics that Lean writes, and the reading and the writing of a value.
Every sample design file of the editor in {lit}`applications/editor/designs` takes the form of a
design file and reads, the samples hold an object of every definition of the form, and every field
of every object of a sample, left out of it, makes the reading refuse where the form requires the
field and read where the form takes it as optional. Diagnostics with a refusal that names a box and
a port, a box and a parameter, a box alone, or none, a type, a term, and a run whose term, state,
and selections take every case of their unions take the form of the diagnostics, as do diagnostics
without a run, and every object that they hold has the fields of the form alone. A rational number,
a pair, and a stream that Lean writes take the form of a value, and every field of each, left out
of it, makes the reading of a value refuse. The module of a form names the schema of a value of the
editor, lists names before the schema that takes one of them, prints the type of a union before its
schema, suspends a field that names the union itself, checks the invariants of an object by
filters, and decodes a rational number of a union of variants, whose type and JSON it names apart.

## Implementation Notes

The check of a value against a form reads the value as {name}`Lean.Json`, whose objects keep no
order of their fields, so it checks which fields an object holds and not their order, which the
diagnostics state in the order of the form by hand. A value of a parameter is checked by the
reading of {lit}`Checker/Value`, and one of a list of names by the list that the form holds.

The checks compare the results with their expected values by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of
Mathlib refuses.
-/

open Translator Translator.Schema

/-- info: [] -/
#guard_msgs in
#eval show IO (List String) from do
  -- Every reason why a value of JSON does not take a shape of a form, reading as many levels as the
  -- fuel: a value of another shape, an object without a field that its definition requires, with a
  -- field that its definition lacks, of a case that its union lacks, or of no case of its variants,
  -- and a name that its list lacks.
  let rec violationsOf (form : Form) : Nat → Shape → Lean.Json → List String
    | 0, _, _ => ["a value is nested too deep"]
    | fuel + 1, shape, json =>
      let fieldsOf := fun (fields : List ObjectField) (keys : List String) ↦
        (keys.filter fun key ↦ !fields.any (·.name == key)).map (s!"`{·}` is no field") ++
          fields.flatMap fun field ↦ match json.getObjVal? field.name with
            | .ok value => violationsOf form fuel field.shape value
            | .error _ => if field.optional then [] else [s!"`{field.name}` is missing"]
      match shape, json with
      | .string, .str _ | .boolean, .bool _ | .number, .num _ => []
      | .value, _ => match Value.ofJson Value.depth json with
        | .ok _ => []
        | .error reason => [reason]
      | .literal name, .str value => match form.definitions.find? (·.name == name) with
        | some (.literals _ _ values) =>
          if values.contains value then [] else [s!"`{value}` is no name of `{name}`"]
        | _ => [s!"`{name}` is no list of names"]
      | .array element, .arr values => values.toList.flatMap (violationsOf form fuel element)
      | .record entry, .obj entries =>
        entries.toList.flatMap fun (_, value) ↦ violationsOf form fuel entry value
      | .named name, .obj entries => match form.definitions.find? (·.name == name) with
        | some (.object _ _ fields _) => fieldsOf fields (entries.toList.map (·.1))
        | some (.variants _ _ cases) =>
          let keys := entries.toList.map (·.1)
          -- A rational number holds its numerator, an integer, and its denominator, a positive
          -- integer, each a string of decimal digits, and nothing else.
          let numerator := (json.getObjVal? "numerator" >>= Lean.Json.getStr?).toOption
          let denominator := (json.getObjVal? "denominator" >>= Lean.Json.getStr?).toOption
          let isRational := keys.all (["numerator", "denominator"].contains ·) &&
            (numerator.bind String.toInt?).isSome && (denominator.bind String.toNat?).any (0 < ·)
          let isObject := cases.any fun case ↦ match case with
            | .object fields => (fieldsOf (fields.map ({ toField := · })) keys).isEmpty
            | .rational | .boolean => false
          if cases.contains .rational && isRational || isObject then []
          else [s!"`{json.compress}` is no case of `{name}`"]
        | some (.union _ _ cases) => match json.getObjVal? "_tag" with
          | .ok (.str tag) => match cases.find? (·.tag == tag) with
            | some case => fieldsOf (case.fields.map ({ toField := · }))
                ((entries.toList.map (·.1)).filter (· != "_tag"))
            | none => [s!"`{tag}` is no case of `{name}`"]
          | _ => [s!"a value of `{name}` names no case"]
        | some (.literals ..) | none => [s!"`{name}` is no definition of a value"]
      -- A boolean is a case of variants that hold the booleans.
      | .named name, .bool _ => match form.definitions.find? (·.name == name) with
        | some (.variants _ _ cases) =>
          if cases.contains .boolean then [] else [s!"`{json.compress}` is no case of `{name}`"]
        | _ => [s!"`{json.compress}` is no value of its shape"]
      | _, _ => [s!"`{json.compress}` is no value of its shape"]
  -- Every object that a value of JSON of a shape holds, each by the path to it, a field or an index
  -- of an array for every step, the definition that it takes, and the fields of the definition that
  -- it holds, reading as many levels as the fuel.
  let rec objectsOf (form : Form) : Nat → Shape → Lean.Json →
      List (List (String ⊕ Nat) × String × List ObjectField)
    | 0, _, _ => []
    | fuel + 1, shape, json => match shape, json with
      | .array element, .arr values => values.toList.zipIdx.flatMap fun (value, index) ↦
        (objectsOf form fuel element value).map fun (path, rest) ↦ (.inr index :: path, rest)
      | .record entry, .obj entries => entries.toList.flatMap fun (key, value) ↦
        (objectsOf form fuel entry value).map fun (path, rest) ↦ (.inl key :: path, rest)
      | .named name, _ => match form.definitions.find? (·.name == name) with
        | some (.object _ _ fields _) =>
          let held := fields.filter fun field ↦ (json.getObjVal? field.name).toOption.isSome
          ([], name, held) :: held.flatMap fun field ↦ match json.getObjVal? field.name with
            | .ok value => (objectsOf form fuel field.shape value).map fun (path, rest) ↦
              (.inl field.name :: path, rest)
            | .error _ => []
        | _ => []
      | _, _ => []
  -- A value of JSON without a field of the object at a path.
  let rec withoutField (field : String) : List (String ⊕ Nat) → Lean.Json → Lean.Json
    | [], .obj entries => Lean.Json.mkObj (entries.toList.filter (·.1 != field))
    | .inl key :: rest, json => match json.getObjVal? key with
      | .ok value => json.setObjVal! key (withoutField field rest value)
      | .error _ => json
    | .inr index :: rest, .arr values => .arr (values.modify index (withoutField field rest))
    | _, json => json
  let samples := [
    ("Twice.design", include_str "../../../applications/editor/designs/Twice.design.json"),
    ("missingInput.design",
      include_str "../../../applications/editor/designs/missingInput.design.json"),
    ("parameterType.design",
      include_str "../../../applications/editor/designs/parameterType.design.json"),
    ("wireMismatch.design",
      include_str "../../../applications/editor/designs/wireMismatch.design.json"),
    ("Accumulator.wiring",
      include_str "../../../applications/editor/designs/Accumulator.wiring.json"),
    ("Twice.wiring", include_str "../../../applications/editor/designs/Twice.wiring.json")]
  let parsed := samples.filterMap fun (name, text) ↦
    (Lean.Json.parse text).toOption.map (name, text, ·)
  -- Diagnostics with a refusal that names a box and a port, a box and a parameter, a box alone, and
  -- none, a type, a term, and a run whose term, state, and selections take every case of their
  -- unions, and diagnostics without a run.
  let type := Lean.mkConst ``Nat
  let diagnostics : List Design.Diagnostics := [{
      design := "Sample"
      refusals := [.wireMismatch "box-1" "first" "Nat" "Rat",
        .parameterType "box-2" "f" "Rat" "No.", .kernelRefusal "box-3" "No.", .noInput]
      types := [("box-1", "Nat")]
      terms := [("box-1", { lean := "box", effect := "box", binding := "box1" })]
      run := some {
        term := .feedback (.series (.parallel (.box "leaf") (.identity type))
          (.ofFunction (Lean.mkConst ``Unit) (.pair (.first .whole) (.second .whole))))
        -- Types of the values of every case of their union.
        valueTypes := [(type, .pair .rational .boolean), (Lean.mkConst ``Unit, .unit)]
        state := .pair (.pair .unit (.box "leaf")) (.delay "delay")
        inputs := ["input"]
        outputs := [.rational 1 2, .pair (.rational 0 1) (.rational (-3) 1)] } },
    { design := "Sample", refusals := [], types := [], terms := [] }]
  -- Every sample design file parses, takes the form, and reads.
  let unread := (samples.filter fun (name, _) ↦ !parsed.any (·.1 == name)).map (·.1) ++
    parsed.flatMap fun (name, text, json) ↦
      (violationsOf design 64 (.named "Design") json).map (s!"{name}: " ++ ·) ++
        match Design.read name text with
        | .ok _ => []
        | .error refusal => [s!"{name}: {refusal.render}"]
  -- A sample without a field that the form requires refuses to read, and one without an optional
  -- field reads.
  let objects := parsed.flatMap fun (name, _, json) ↦
    (objectsOf design 64 (.named "Design") json).map (name, json, ·)
  let misread := objects.flatMap fun (name, json, path, _, fields) ↦ fields.filterMap fun field ↦
    let reads := (Design.read name (withoutField field.name path json).compress).toOption.isSome
    if reads == field.optional then none
    else some s!"{name}: without `{field.name}` at {path}, the reading reads {reads}"
  -- The samples hold an object of every definition of the form, and a field of every list of names.
  let unheld := design.definitions.filterMap fun
    | .literals name .. =>
      if objects.any fun (_, _, _, _, fields) ↦ fields.any (·.shape == .literal name) then none
      else some name
    | definition =>
      if objects.any fun (_, _, _, held, _) ↦ held == definition.name then none
      else some definition.name
  -- The diagnostics take the form, with no field that the form lacks.
  let unwritten := diagnostics.flatMap fun diagnostics ↦
    match Lean.Json.parse diagnostics.render with
    | .error reason => [reason]
    | .ok json => violationsOf Schema.diagnostics 64 (.named "Diagnostics") json
  -- A rational number, a pair, and a stream that Lean writes take the form of a value, and each
  -- without one of its fields refuses to read.
  let values : List Value := [.rational (-3) 2,
    .pair (.rational 1 1) (.pair (.rational 0 1) (.rational 5 7)),
    .stream [.rational 1 1, .rational 2 3] (.rational 0 1)]
  let unvalued := values.flatMap fun value ↦
    violationsOf Schema.value 64 (.named "Value") value.toJson
  let unrefused := values.flatMap fun value ↦ match value.toJson with
    | .obj entries => entries.toList.filterMap fun (field, _) ↦
      let without := Lean.Json.mkObj (entries.toList.filter (·.1 != field))
      if (Value.ofJson Value.depth without).toOption.isSome then
        some s!"`{value.toJson.compress}` without `{field}` reads"
      else none
    | _ => []
  return unread ++ misread ++ unheld.map (s!"no sample holds a `{·}`") ++ unwritten ++ unvalued ++
    unrefused

/--
info: // Written by the design program from `Sample`, so every change by hand is lost when the design program runs.
import { Rational, Schema, SchemaTransformation } from 'effect';

import * as Value from '#src/Value';

/** The kinds. */
export const kinds = ['oak', 'ash'] as const;

/** A leaf. */
export const Leaf = Schema.Struct({
/** The kind. */
kind: Schema.Literals(kinds),
/** The values. */
values: Schema.optionalKey(Schema.Array(Value.Value)),
});

/** A leaf. */
export type Leaf = typeof Leaf.Type;

/** A tree. */
export type Tree = {
readonly _tag: 'Leaf';
/** The leaf. */
readonly leaf: Leaf;
} | {
readonly _tag: 'Node';
/** The children. */
readonly children: ReadonlyArray<Tree>;
};

/** A tree. */
export const Tree: Schema.Codec<Tree> = Schema.Union([Schema.TaggedStruct('Leaf', { leaf: Leaf }), Schema.TaggedStruct('Node', { children: Schema.Array(Schema.suspend((): Schema.Codec<Tree> => Tree)) })]);

/** A grove. */
export const Grove = Schema.Struct({
/** The leaves. */
leaves: Schema.Array(Leaf),
/** The names. */
names: Schema.Array(Schema.String),
}).pipe(Schema.check(Schema.makeFilter((value) => value.leaves.every((element, index) => value.leaves.findIndex((other) => other.kind === element.kind && other.values === element.values) === index) ? true : { path: ['leaves'], issue: 'Two leaves are alike' }), Schema.makeFilter((value) => value.leaves.every((element) => value.names.some((other) => other === element.kind)) ? true : { path: ['leaves'], issue: 'A leaf has no name' })));

/** A grove. */
export type Grove = typeof Grove.Type;

/** A count. */
export type Count = Rational.Rational | {
/** The count twice. */
readonly twice: Count;
};

/** The JSON of a value of `Count`, which its schema decodes. */
export type CountEncoded = {
/** The numerator, an integer, in decimal digits after its sign. */
readonly numerator: string;
/** The denominator, a positive integer, in decimal digits. */
readonly denominator: string;
} | {
/** The count twice. */
readonly twice: CountEncoded;
};

/** A count. */
export const Count: Schema.Codec<Count, CountEncoded> = Schema.Union([Schema.Struct({
/** The numerator, an integer. */
numerator: Schema.BigIntFromString,
/** The denominator, a positive integer. */
denominator: Schema.BigIntFromString.check(Schema.isGreaterThanBigInt(0n)),
}).pipe(Schema.decodeTo(Schema.Rational, SchemaTransformation.transform({ decode: ({ numerator, denominator }) => Rational.makeUnsafe(numerator, denominator), encode: (rational) => ({ numerator: rational.numerator, denominator: rational.denominator }) }))), Schema.Struct({ twice: Schema.suspend((): Schema.Codec<Count, CountEncoded> => Count) })]);
-/
#guard_msgs in
#eval IO.print (Form.moduleOf {
    name := "Sample"
    definitions := [
      .literals "kinds" "The kinds." ["oak", "ash"],
      .object "Leaf" "A leaf."
        [{ name := "kind", documentation := "The kind.", shape := .literal "kinds" },
          { name := "values", documentation := "The values.", shape := .array .value,
            optional := true }],
      .union "Tree" "A tree."
        [{ tag := "Leaf", fields := [
            { name := "leaf", documentation := "The leaf.", shape := .named "Leaf" }] },
          { tag := "Node", fields := [
            { name := "children", documentation := "The children.",
              shape := .array (.named "Tree") }] }],
      .object "Grove" "A grove."
        [{ name := "leaves", documentation := "The leaves.", shape := .array (.named "Leaf") },
          { name := "names", documentation := "The names.", shape := .array .string }]
        [.distinct "leaves" [["kind"], ["values"]] "two leaves are alike",
          .joins "leaves" [["kind"]] "names" [] "a leaf has no name"],
      .variants "Count" "A count."
        [.rational,
          .object [
            { name := "twice", documentation := "The count twice.", shape := .named "Count" }]]]
  } `Sample).print

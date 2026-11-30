module

meta import Checker.Design.Diagnostics
meta import Design.Schema
meta import Lean.Data.Json.Parser
meta import TypeScript.Print

/-!
# Schema

The module defines the checks of the forms of JSON that the editor and Lean exchange against the
reading of a design and the diagnostics that Lean writes. Every sample design file of the editor in
`applications/editor/designs` takes the form of a design file and reads, the samples hold an object
of every definition of the form, and every field of every object of a sample, left out of it, makes
the reading refuse where the form requires the field and read where the form takes it as optional.
Diagnostics with a refusal that names a box and a port, a box and a parameter, a box alone, or
none, a type, a term, and a run whose term, state, and selections take every case of their unions
take the form of the diagnostics, as do diagnostics without a run, and every object that they hold
has the fields of the form alone. The module of a form names the schema of a value of the editor
and the kinds of the palette, prints the type of a union before its schema, and suspends a field
that names the union itself.

## Implementation Notes

The check of a value against a form reads the value as `Lean.Json`, whose objects keep no order of
their fields, so it checks which fields an object holds and not their order, which the diagnostics
state in the order of the form by hand. A value of a parameter is checked by the reading of
`Checker/Value`, and a kind of a refusal by `DesignRefusal.kinds`.

The checks compare the results with their expected values by `#guard_msgs` on `#eval`, as `#guard`
emits no message on success, which the linter `linter.hashCommand` of Mathlib refuses.
-/

open Translator Translator.Schema

/-- info: [] -/
#guard_msgs in
#eval show IO (List String) from do
  -- Every reason why a value of JSON does not take a shape of a form, reading as many levels as the
  -- fuel: a value of another shape, an object without a field that its definition requires, with a
  -- field that its definition lacks, or of a case that its union lacks.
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
      | .refusalKind, .str kind =>
        if DesignRefusal.kinds.contains kind then [] else [s!"`{kind}` is no kind of a refusal"]
      | .array element, .arr values => values.toList.flatMap (violationsOf form fuel element)
      | .record entry, .obj entries =>
        entries.toList.flatMap fun (_, value) ↦ violationsOf form fuel entry value
      | .named name, .obj entries => match form.definitions.find? (·.name == name) with
        | some (.object _ _ fields) => fieldsOf fields (entries.toList.map (·.1))
        | some (.union _ _ cases) => match json.getObjVal? "_tag" with
          | .ok (.str tag) => match cases.find? (·.tag == tag) with
            | some case => fieldsOf (case.fields.map ({ toField := · }))
                ((entries.toList.map (·.1)).filter (· != "_tag"))
            | none => [s!"`{tag}` is no case of `{name}`"]
          | _ => [s!"a value of `{name}` names no case"]
        | none => [s!"`{name}` is no definition"]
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
        | some (.object _ _ fields) =>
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
          (.ofFunction type (.pair (.first .whole) (.second .whole))))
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
  -- The samples hold an object of every definition of the form.
  let unheld := (design.definitions.map (·.name)).filter fun name ↦
    !objects.any fun (_, _, _, definition, _) ↦ definition == name
  -- The diagnostics take the form, with no field that the form lacks.
  let unwritten := diagnostics.flatMap fun diagnostics ↦
    match Lean.Json.parse diagnostics.render with
    | .error reason => [reason]
    | .ok json => violationsOf Schema.diagnostics 64 (.named "Diagnostics") json
  return unread ++ misread ++ unheld.map (s!"no sample holds a `{·}`") ++ unwritten

/--
info: // Written by the translator from `Sample`, so every change by hand is lost when the translator runs.
import { Schema } from 'effect';

import * as Palette from '#src/Palette.theory';
import * as Value from '#src/Value';

/** A leaf. */
export const Leaf = Schema.Struct({
/** The kind. */
kind: Schema.Literals(Palette.refusalKinds),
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
-/
#guard_msgs in
#eval IO.print (Form.moduleOf {
    name := "Sample"
    definitions := [
      .object "Leaf" "A leaf."
        [{ name := "kind", documentation := "The kind.", shape := .refusalKind },
          { name := "values", documentation := "The values.", shape := .array .value,
            optional := true }],
      .union "Tree" "A tree."
        [{ tag := "Leaf", fields := [
            { name := "leaf", documentation := "The leaf.", shape := .named "Leaf" }] },
          { tag := "Node", fields := [
            { name := "children", documentation := "The children.",
              shape := .array (.named "Tree") }] }]] } `Sample).print

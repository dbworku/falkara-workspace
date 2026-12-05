/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Core.Declaration
public import Palette.Type

import Checker.Design.Wiring
import Translator.Target.Effect.Declaration
import Translator.Target.Effect.Shape
import TypeScript.Print

/-!
# Primitive

The module defines the primitives of the palette of the editor, each a kind of box that a design
places, and the primitives that a module of the core takes in the order of its declarations: the
constructor of every bundled structure, whose fields are its parameters, and every function, whose
explicit parameters of a bundled structure of the module are its input ports and whose other
explicit parameters are its parameters, each with one output port. A primitive takes the name of
its declaration after the namespace of the package, the words of the last component of that name as
its title, the documentation of its counterpart as its description, and as its source the
definition in Lean as the file of its module writes it and the declaration of TypeScript that the
target Effect writes for it, printed without its documentation comment.

## Implementation Notes

A primitive keeps the state space of every bundled structure among its type parameters, as the
counterpart in TypeScript does, so that a wire checks the state space as well.

The constructor of a bundled structure takes the documentation of the structure as its description,
as a description says what a primitive makes, and the type parameters of the structure without a
default value, as the palette states every primitive at the default value of the monad of a kind of
system, the identity.

An output port that gives a bundled structure takes the last word of the name of the structure,
such as {lit}`machine` for a Mealy machine, as the theory names the binders of such structures,
and any other output port the name of its function.

A primitive refuses where one of its type parameters occurs in the type of no port and no parameter
that it takes, as no wire then determines the parameter. A function without parameters that takes
type parameters, such as the identity machine, takes no box at all, as a box determines the type
parameters of its declaration by its input ports and its parameters alone, and such a function has
neither, while a function without parameters and without type parameters, such as the machine of
the sum, takes a box of no input and no parameter.

A primitive is a leaf of the checker where it takes no type parameter and no input port, gives a
machine, and takes a value for every parameter, a rational number or a pair of such, as the
checker reads values alone and no text of Lean. The palette offers as well the plumbing of a
diagram of signals, the inputs, the constants, the outputs, the delays, and the pairs and their
components, each
with the ports and the parameters that the compiler of {module}`Checker.Design.Wiring` gives its
kind, the
delay marked as such, and gives every primitive that takes no input and gives a machine alone the
ports and the parameters of its box in a diagram of signals, those of a leaf of the compiler, so the
editor names no port of the compiler and tells no delay by its shape.
-/

public section

namespace Translator.Palette

/-- A port or a parameter of a primitive by its name and its type. -/
structure Port where
  /-- The name of the port or the parameter. -/
  name : String
  /-- The type of what the port or the parameter takes or gives. -/
  type : TypeTerm
  deriving Repr, BEq

/-- The texts that declare a primitive. -/
structure Source where
  /-- The text of the definition in Lean. -/
  lean : String
  /-- The text of the declaration of the counterpart in TypeScript. -/
  effect : String
  deriving Repr, BEq

/-- A primitive of the palette, a kind of box that a design places. -/
structure Primitive where
  /-- The name of the primitive after the namespace of the package, which a box names it by. -/
  name : String
  /-- The declaration of the theory. -/
  declaration : Lean.Name
  /-- The title that the palette and a box show. -/
  title : String
  /-- What the primitive makes, in a sentence. -/
  description : String
  /-- The type parameters that the types of the ports and of the parameters name. -/
  typeParameters : List String
  /-- The input ports, each of which takes one wire. -/
  inputs : List Port
  /-- The output ports. -/
  outputs : List Port
  /-- The parameters, which a design writes by hand. -/
  parameters : List Port
  /-- The texts that declare the primitive. -/
  source : Source
  /-- Whether the primitive is the delay of a diagram of signals, which gives at every step what
  its input took at the step before, so that a loop of wires through it closes over a step. -/
  delay : Bool := false
  deriving Repr, BEq

/-- The ports and the parameters that a box of a primitive takes in a diagram of signals. -/
structure Signals where
  /-- The input ports, each of which takes the wire of one signal. -/
  inputs : List Port
  /-- The output ports, each of which gives one signal. -/
  outputs : List Port
  /-- The parameters, the parameters of the primitive and those that the checker reads besides. -/
  parameters : List Port
  deriving Repr, BEq

/-- Gives the words of a name in camel case or in Pascal case, each opening at a capital letter but
the first. -/
def wordsOf (name : String) : List String :=
  let (current, words) := name.toList.foldr
    (fun character (current, words) ↦
      if character.isUpper then ([], String.ofList (character :: current) :: words)
      else (character :: current, words))
    ([], [])
  if current.isEmpty then words else String.ofList current :: words

/-- Gives the title of a name in camel case or in Pascal case, its words apart, the first
capitalized and every other in lowercase, such as {lit}`Map output` for {lit}`mapOutput`. -/
def titleOf (name : String) : String :=
  match wordsOf name with
  | [] => ""
  | first :: rest => " ".intercalate (first.capitalize :: rest.map String.toLower)

/-- Tells whether a type of the palette is a type of the values that the checker reads, a rational
number or a pair of such. -/
def TypeTerm.isValue : TypeTerm → Bool
  | .rational => true
  | .product first second => first.isValue && second.isValue
  | _ => false

/-- Tells whether a primitive is a leaf that the checker takes: no type parameter, no input port,
one output port that gives a machine, and a value for every parameter. -/
def Primitive.isLeaf (primitive : Primitive) : Bool :=
  primitive.typeParameters.isEmpty && primitive.inputs.isEmpty &&
    primitive.outputs.map (·.name) == ["machine"] && primitive.parameters.all (·.type.isValue)

/-- Gives the ports and the parameters of a box of a primitive in a diagram of signals, where the
primitive takes no input and gives a machine alone, at its one output {lit}`machine`, as the
compiler of
the checker takes it as a leaf: the inputs of the machine at the input of a leaf, its outputs at the
output of a leaf, and beside the parameters of the primitive the state that the machine starts
from, where the state holds more than the one value of the type of one value; or none for every
other primitive, whose box takes and gives what the primitive does. -/
def Primitive.signals? (primitive : Primitive) : Option Signals :=
  match primitive.inputs, primitive.outputs with
  | [], [{ name := "machine", type := .named _ [input, output, state] }] =>
    -- The ports of a leaf are those of its kind, whatever the types of its machine.
    let kind := Wiring.Kind.leaf default
    let portsOf := fun (names : List String) (type : TypeTerm) ↦
      names.map fun name ↦ ({ name, type } : Port)
    some {
      inputs := portsOf kind.inputs input
      outputs := portsOf kind.outputs output
      parameters := primitive.parameters ++ if state == .unit then [] else
        portsOf kind.parameters state }
  | _, _ => none

/-- The plumbing of a diagram of signals, each with the ports and the parameters that the compiler
gives its kind, the type of every port and every value of it a type parameter or a pair of type
parameters: the input with the stream of its values, the constant with its value, the output, the
delay with its initial value, which is marked as the delay; and the product of the core, the pair
and its first and its second component, each the declaration of Mathlib that the compiler applies
at every step, {name}`Prod.mk`, {name}`Prod.fst` and {name}`Prod.snd`, with its text in Lean and
the text that the target Effect writes for it. -/
def plumbing : List Primitive :=
  let value := TypeTerm.variable "Value"
  let first := TypeTerm.variable "First"
  let second := TypeTerm.variable "Second"
  let pair := TypeTerm.product first second
  -- The kinds that no declaration states, which have no text.
  let unstated : Lean.Name × Source := (.anonymous, { lean := "", effect := "" })
  let primitiveOf := fun (name description : String) (kind : Wiring.Kind)
      (typeParameters : List String) (inputs outputs parameters : List TypeTerm)
      ((declaration, source) : Lean.Name × Source) ↦
    ({ name := s!"Wiring.{name}", declaration, title := titleOf name, description
       typeParameters, source, delay := kind == .delay
       inputs := (kind.inputs.zip inputs).map fun (name, type) ↦ { name, type }
       outputs := (kind.outputs.zip outputs).map fun (name, type) ↦ { name, type }
       parameters := (kind.parameters.zip parameters).map fun (name, type) ↦ { name, type } } :
      Primitive)
  [primitiveOf "input" "An input of the diagram, the signal of a stream of values." .input
      ["Value"] [] [value] [.stream value] unstated,
    primitiveOf "constant" "A constant, which gives one value at every step." .constant ["Value"]
      [] [value] [value] unstated,
    primitiveOf "output" "An output of the diagram, the signal that it gives." .output ["Value"]
      [value] [] [] unstated,
    primitiveOf "delay"
      "A delay, which gives at every step the value that its input took at the step before." .delay
      ["Value"] [value] [value] [value] unstated,
    primitiveOf "pair" "The pair of two signals, their product." .pair ["First", "Second"]
      [first, second] [pair] []
      (``Prod.mk, { lean := "(first, second)", effect := "[first, second] as const" }),
    primitiveOf "first" "The first component of a signal that is a pair, its first projection."
      .first ["First", "Second"] [pair] [first] []
      (``Prod.fst, { lean := "pair.1", effect := "pair[0]" }),
    primitiveOf "second" "The second component of a signal that is a pair, its second projection."
      .second ["First", "Second"] [pair] [second] []
      (``Prod.snd, { lean := "pair.2", effect := "pair[1]" })]

/-- Gives the primitives of a module of the core in the order of its declarations, given the
namespaces of the theory and of the package and the definition of every declaration as the file of
its module writes it, or refuses with the first declaration that has no primitive. -/
def primitivesOf (theory packageNamespace : Lean.Name) (definitions : List (Lean.Name × String))
    (module : Core.Module Core.TypeTerm Core.Argument Core.Schema) :
    Except PaletteRefusal (List Primitive) :=
  let context : Effect.Context := { theory, mainModule := module.module, channels := false }
  let bundles := module.declarations.filterMap fun
    | .bundle reference .. => some reference.declaration
    | _ => none
  let lastOf := fun (reference : Core.Reference) ↦ match reference.declaration with
    | .str _ last => last
    | _ => ""
  let outputNameOf := fun (reference : Core.Reference) ↦
    ((wordsOf (lastOf reference)).getLastD "").toLower
  let definitionOf := fun (name : Lean.Name) ↦ match definitions.lookup name with
    | some definition => pure definition
    | none => throw (PaletteRefusal.noDefinition name)
  -- The source of TypeScript is the declaration that the target Effect writes, without its
  -- documentation comment, which the description of the primitive gives.
  let effectOf := fun (statements : List TypeScript.Statement) ↦
    (TypeScript.Statement.printBlock (statements.map fun
      | .constant _ exported name type value => .constant none exported name type value
      | .typeAlias _ exported name typeParameters type =>
        .typeAlias none exported name typeParameters type
      | .interface _ exported name typeParameters extended members =>
        .interface none exported name typeParameters extended members
      | statement => statement)).dropEndWhile (· == '\n') |>.copy
  let determine := fun (name : Lean.Name) (typeParameters : List String)
      (types : List Core.TypeTerm) ↦
    match typeParameters.find? fun parameter ↦ !types.any (Effect.TypeTerm.mentions parameter) with
    | some parameter => throw (PaletteRefusal.undeterminedImplicit name parameter)
    | none => pure ()
  module.declarations.filterMapM fun declaration ↦ match declaration with
    | .bundle reference documentation _ _ typeParameters _ fields => do
      let name := reference.declaration
      let identities := typeParameters.filterMap fun parameter ↦ match parameter.default with
        | some (.constructor (.identity _)) => some parameter.name
        | _ => none
      let constructed := (typeParameters.filter (·.default.isNone)).map (·.name)
      determine name constructed (fields.map (·.type))
      return some {
        name :=
          s!"{name.replacePrefix packageNamespace .anonymous}.{Effect.constructorNameOf reference}"
        declaration := name
        title := titleOf (lastOf reference)
        description := documentation.text
        typeParameters := constructed
        inputs := []
        outputs := [{
          name := outputNameOf reference
          type := .named (TypeScript.pascalCaseOf reference.words) (constructed.map .variable) }]
        parameters := ← fields.mapM fun field ↦
          return { name := field.name, type := ← typeOf name identities field.type }
        source := {
          lean := ← definitionOf name
          effect := effectOf
            ((Effect.lowerDeclaration context module.functorClass declaration).filter fun
              | .constant _ _ constant .. => constant == Effect.constructorNameOf reference
              | _ => false) } }
    -- A function at the monad of Effect takes no box, as a design builds its systems in the
    -- identity monad.
    | .function _ _ _ _ (some (.computation ..)) _ _ => pure none
    | .function reference documentation typeParameters bundledParameters _ signature _ => do
      let name := reference.declaration
      let (explicit, result) := signature.parametersAndResult
      let all := typeParameters ++ bundledParameters
      -- A function without parameters takes no box where it takes type parameters, as no port and
      -- no parameter fixes them.
      if explicit.isEmpty && !all.isEmpty then return none
      determine name all (explicit.map fun | .mk _ type => type)
      let isPort := fun (parameter : Core.NamedType) ↦ match parameter with
        | .mk _ (.named parameterReference ..) => bundles.contains parameterReference.declaration
        | _ => false
      let portsOf := fun (parameters : List Core.NamedType) ↦ parameters.mapM fun
        | .mk parameterName type => return { name := parameterName, type := ← typeOf name [] type }
      return some {
        name := (name.replacePrefix packageNamespace .anonymous).toString
        declaration := name
        title := titleOf (lastOf reference)
        description := documentation.text
        typeParameters := all
        inputs := ← portsOf (explicit.filter isPort)
        outputs := [{
          name := match result with
            | .named resultReference .. =>
              if bundles.contains resultReference.declaration then outputNameOf resultReference
              else Effect.valueNameOf reference
            | _ => Effect.valueNameOf reference
          type := ← typeOf name [] result }]
        parameters := ← portsOf (explicit.filter (!isPort ·))
        source := {
          lean := ← definitionOf name
          effect := effectOf (Effect.lowerDeclaration context module.functorClass declaration) } }
    | _ => pure none

end Translator.Palette

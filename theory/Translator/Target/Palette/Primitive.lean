/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Translator.Core.Declaration
public import Translator.Target.Palette.Type

import Translator.Target.Effect.Declaration
import Translator.Target.Effect.Shape
import Translator.Target.TypeScript.Print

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
such as `machine` for a Mealy machine, as the theory names the binders of such structures, and any
other output port the name of its function.

A primitive refuses where one of its type parameters occurs in the type of no port and no parameter
that it takes, as no wire then determines the parameter.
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
capitalized and every other in lowercase, such as `Map output` for `mapOutput`. -/
def titleOf (name : String) : String :=
  match wordsOf name with
  | [] => ""
  | first :: rest => " ".intercalate (first.capitalize :: rest.map String.toLower)

/-- Gives the primitives of a module of the core in the order of its declarations, given the
namespaces of the theory and of the package and the definition of every declaration as the file of
its module writes it, or refuses with the first declaration that has no primitive. -/
def primitivesOf (theory packageNamespace : Lean.Name) (definitions : List (Lean.Name × String))
    (module : Core.Module Core.TypeTerm Core.Argument Core.Schema) :
    Except Refusal (List Primitive) :=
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
    | none => throw (Refusal.noDefinition name)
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
    | some parameter => throw (Refusal.undeterminedImplicit name parameter)
    | none => pure ()
  module.declarations.filterMapM fun declaration ↦ match declaration with
    | .bundle reference documentation _ typeParameters _ fields => do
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
    | .function _ _ _ _ (some (.effect ..)) _ _ => pure none
    | .function reference documentation typeParameters bundledParameters _ signature _ => do
      let name := reference.declaration
      let (explicit, result) := match signature with
        | .function [] parameters result => (parameters, result)
        | signature => ([], signature)
      let all := typeParameters ++ bundledParameters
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

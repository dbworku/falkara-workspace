/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Core.Type
public import Palette.Refusal
public import TypeScript.Name

/-!
# Type

The module defines the types of the palette of the editor, which type every port and every
parameter of a primitive, and the type of the palette that a type of the core takes, one to one: a
type parameter as a variable, the rational numbers, the booleans, the strings, the type of one
value, a product without a presentation as a pair, a product with a presentation as a record named
after the declaration that presents it, an infinite stream, a sequence, a declaration of the theory
with its arguments, and a function, for a function and for a morphism of the category of types,
while every other type of the core refuses with the kind of the type.

## Implementation Notes

The object of a type constructor at a type is the type itself where the constructor is the identity
or a type parameter at the identity, as the palette states every primitive at the identity monad,
the default value of the monad of every kind of system, and every other object refuses.
-/

public section

namespace Translator.Palette

/-- A type of the palette, the type of a port or a parameter of a primitive. -/
inductive TypeTerm where
  /-- A type parameter of a primitive by its name. -/
  | variable (name : String)
  /-- The rational numbers. -/
  | rational
  /-- The booleans. -/
  | boolean
  /-- The strings. -/
  | string
  /-- The type of one value. -/
  | unit
  /-- A pair by the types of its two components. -/
  | product (first second : TypeTerm)
  /-- A product by the name of the declaration that presents it and its fields, each by its name
  and its type. -/
  | record (name : String) (fields : List (String × TypeTerm))
  /-- The infinite streams of a type. -/
  | stream (element : TypeTerm)
  /-- The sequences of a type, streams that may end. -/
  | sequence (element : TypeTerm)
  /-- A declaration of the theory by its name with the types it is applied to. -/
  | named (name : String) (arguments : List TypeTerm)
  /-- A function by the types of its parameters and of its result. -/
  | function (parameters : List TypeTerm) (result : TypeTerm)
  deriving Repr, BEq

mutual

/-- Gives the type of the palette that a type of the core takes, given the type parameters that a
primitive takes at the identity, or refuses with the declaration of the primitive and the kind of
the type where the palette has no type for it. -/
def typeOf (name : Lean.Name) (identities : List String) :
    Core.TypeTerm → Except PaletteRefusal TypeTerm
  | .parameter parameter => pure (.variable parameter)
  | .rational => pure .rational
  | .boolean => pure .boolean
  | .string => pure .string
  | .unit => pure .unit
  | .product none [.mk _ first, .mk _ second] =>
    return .product (← typeOf name identities first) (← typeOf name identities second)
  | .product none _ => throw (.paletteType name "a product of other than two components")
  | .product (some presentation) fields =>
    return .record (TypeScript.pascalCaseOf presentation.words)
      (← fieldsOf name identities fields)
  | .stream element => return .stream (← typeOf name identities element)
  | .sequence element => return .sequence (← typeOf name identities element)
  | .named reference arguments _ =>
    return .named (TypeScript.pascalCaseOf reference.words)
      (← argumentsOf name identities arguments)
  | .function [] parameters result =>
    return .function ((← fieldsOf name identities parameters).map Prod.snd)
      (← typeOf name identities result)
  | .function .. => throw (.paletteType name "a function with type parameters of its own")
  | .morphism (.mk _ domain) codomain => do
    let parameter ← typeOf name identities domain
    -- A morphism to a function type takes the parameters of the function type after its own.
    match codomain, ← typeOf name identities codomain with
    | .function [] .., .function parameters result =>
      return .function (parameter :: parameters) result
    | _, result => return .function [parameter] result
  | .apply (.identity _) argument => typeOf name identities argument
  | .apply (.parameter constructor) argument =>
    if identities.contains constructor then typeOf name identities argument
    else throw (.paletteType name "the object of a type constructor")
  | .apply .. => throw (.paletteType name "the object of a type constructor")
  | .target => throw (.paletteType name "the object of a type lambda")
  | .character => throw (.paletteType name "a character")
  | .natural => throw (.paletteType name "a natural number")
  | .numeric _ => throw (.paletteType name "a number of fixed size or an array of numbers")
  | .option _ => throw (.paletteType name "an option")
  | .array _ => throw (.paletteType name "an array")
  | .sum .. => throw (.paletteType name "a sum")
  | .computation .. => throw (.paletteType name "an effect")
  | .computationStream .. => throw (.paletteType name "a stream of effects")
  | .resumption .. => throw (.paletteType name "a resumption")
  | .computationResumption .. => throw (.paletteType name "a resumption of effects")

/-- Gives the names and the types of the palette that fields or parameters of the core take, in
order. -/
def fieldsOf (name : Lean.Name) (identities : List String) :
    List Core.NamedType → Except PaletteRefusal (List (String × TypeTerm))
  | [] => pure []
  | .mk field type :: rest =>
    return (field, ← typeOf name identities type) :: (← fieldsOf name identities rest)

/-- Gives the types of the palette that arguments of a declaration of the core take, in order, or
refuses where an argument is a type constructor. -/
def argumentsOf (name : Lean.Name) (identities : List String) :
    List Core.Argument → Except PaletteRefusal (List TypeTerm)
  | [] => pure []
  | .type type :: rest =>
    return (← typeOf name identities type) :: (← argumentsOf name identities rest)
  | .constructor _ :: _ => throw (.paletteType name "a type constructor as an argument")

end

end Translator.Palette

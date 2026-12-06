/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Type

/-!
# Term

The module defines the terms of the core of the translator, which neither the theory nor a target
dictates: a variable, the data that a test draws for a variable, a natural number as the integer of
a rational literal and as a value of its own, a number of another type of numbers, a character, a
string, the one value of the type of one value, a list, an element of a tuple, a field of a record
or a structure, a pair, the application of a function or of a morphism of the category of types, a
function of parameters taken at once by the patterns that take their arguments apart, a value bound
to a name in a term, the construction of a structure of the theory from its fields, the call of a
function of the theory, and the application of a primitive of a target.

## Implementation Notes

A pair holds the names of its fields where it is the object of a functor whose declaration names
them, as a pair that a functor gives and any other pair are one value in Lean but take two forms in
a target. A pattern of a pair holds them for the same reason.

A parameter and the carrier of a structure hold a type only where a target cannot infer it, as a
target infers both from the term in every other place.

The application of a morphism stays apart from the application of a function, as every target
applies a morphism as a function while Lean applies it by its function,
{lit}`ConcreteCategory.hom`, so that a target that is Lean, the round trip of the translator,
applies a morphism that a {lit}`let` binds, whose type Lean reads as the object of a functor rather
than as a morphism. The morphism that a function gives stays apart from the function for the same
reason, as Lean makes it by {lit}`TypeCat.ofHom` and every other target takes the function.

A character stays apart from a string of one character, as Lean tells {lean}`'a'` from
{lean}`"a"`, so that a target that is Lean writes each back as it was read, while every other
target writes a character as a string.

A variable that a test draws reads its value from the data of the test, while the data itself is a
term of its own, as the first element of a stream that a test draws is the first element of the
prefix that it draws.

The terms derive {name}`BEq` in place of {name}`DecidableEq`, as Lean derives no decidable
equality for an inductive type nested in a list.
-/

public section

namespace Translator.Core

/-- A pattern that a function or a binding takes its argument apart by. -/
inductive Pattern where
  /-- The whole argument by a name. -/
  | name (name : String)
  /-- A pair by a pattern of each component, with the names of its two fields where it has them. -/
  | pair (fields : Option (String × String)) (first second : Pattern)
  /-- The one value of the type of one value, which the function binds to no name. -/
  | unit
  deriving Repr, BEq

/-- The binder of a function: the pattern that takes its argument apart and the type of the
argument, where a target cannot infer it. -/
structure Binder where
  /-- The pattern that takes the argument apart. -/
  pattern : Pattern
  /-- The type of the argument, where a target cannot infer it. -/
  type : Option TypeTerm
  deriving Repr, BEq

/-- A term of the core. -/
inductive Term where
  /-- A variable that a theorem or a function binds, by its name. -/
  | bound (name : String)
  /-- The data that a test draws for a variable, by the name of the variable. -/
  | sample (name : String)
  /-- An integer of arbitrary size, the natural number of a rational literal, which a term holds as
  the argument of the primitive {name}`Primitive.rationalLiteral` alone and which means nothing
  elsewhere. -/
  | natural (value : Nat)
  /-- A natural number of the type of the natural numbers. -/
  | number (value : Nat)
  /-- A number of another type of numbers by its former, its digits, and the power of ten that
  scales them. -/
  | numeral (former : Former) (mantissa : Nat) (exponent : Int)
  /-- A character. -/
  | character (value : Char)
  /-- A string. -/
  | text (value : String)
  /-- The one value of the type of one value. -/
  | unit
  /-- A list by its elements. -/
  | array (elements : List Term)
  /-- An element of a tuple by its index. -/
  | element (term : Term) (index : Nat)
  /-- A field of a record or a structure by its name. -/
  | field (term : Term) (name : String)
  /-- A pair, a record with the names of its two fields where it has them and a tuple otherwise. -/
  | pair (fields : Option (String × String)) (first second : Term)
  /-- The call of a function with its arguments at once, or of a function of the theory without
  parameters, which a target calls with none. -/
  | call (function : Term) (arguments : List Term)
  /-- The morphism of the category of types that a function gives. -/
  | morphism (function : Term)
  /-- The application of a morphism of the category of types to an argument. -/
  | applyMorphism (morphism argument : Term)
  /-- A function of parameters taken at once by their binders, and the type of its value, where a
  target cannot infer it, as TypeScript infers the type of a literal itself, rather than of its
  type, in a tuple of constants. -/
  | lambda (binders : List Binder) (body : Term) (result : Option TypeTerm := none)
  /-- A value bound to a name in a body. -/
  | bind (name : String) (value body : Term)
  /-- A structure of the theory by its carrier, where a target cannot infer it, and the value of
  every other field. -/
  | construct (reference : Reference) (carrier : Option TypeTerm) (fields : List (String × Term))
  /-- The call of a function of the theory. -/
  | global (reference : Reference) (arguments : List Term)
  /-- The application of a primitive of a target. -/
  | primitive (primitive : Primitive) (arguments : List Term)
  /-- The action on a morphism of a functor that is a type parameter, by the name of the
  functor. -/
  | functorMap (functor : String) (morphism : Term)
  deriving Repr, BEq

mutual

/-- Tells whether a term of the core names a variable by a name anywhere, bound inside the term or
not. -/
@[expose] def Term.mentions (name : String) : Term → Bool
  | .bound given | .sample given => given == name
  | .natural _ | .number _ | .numeral .. | .character _ | .text _ | .unit => false
  | .array terms | .global _ terms | .primitive _ terms => Term.mentionsAll name terms
  | .element inner _ | .field inner _ | .morphism inner | .functorMap _ inner
  | .lambda _ inner _ => inner.mentions name
  | .pair _ first second | .applyMorphism first second =>
    first.mentions name || second.mentions name
  | .call function arguments => function.mentions name || Term.mentionsAll name arguments
  | .bind given value body => given == name || value.mentions name || body.mentions name
  | .construct _ _ fields => Term.mentionsFields name fields

/-- Tells whether any term of a list names a variable by a name. -/
@[expose] def Term.mentionsAll (name : String) : List Term → Bool
  | [] => false
  | term :: rest => term.mentions name || Term.mentionsAll name rest

/-- Tells whether the value of any field names a variable by a name. -/
@[expose] def Term.mentionsFields (name : String) : List (String × Term) → Bool
  | [] => false
  | (_, term) :: rest => term.mentions name || Term.mentionsFields name rest

end

end Translator.Core

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

meta import Mathlib.Init -- shake: keep

/-!
# Type

The module defines the syntax of the types of the TypeScript that the translator writes, with the
documentation comments, the names that a file takes from a module of Effect, the literals, and the
patterns of parameters, which its expressions share, and the substitution of a type for a type
parameter.

## Implementation Notes

A name of Effect is a symbol of its own rather than a name in the text, so the imports of a file
follow from its syntax, and a symbol in a type names the module as a type alone, while a symbol in
an expression names it as a value.

A list of parameters takes the layout that its node gives, on one line or on a line for every
parameter, as nothing else in the syntax tells the two apart.

The patterns and the types, which hold lists of themselves, derive {name}`BEq` in place of
{name}`DecidableEq`, as Lean derives no decidable equality for an inductive type nested in a list,
and the checks compare them by {lit}`==` alone.
-/

public section

namespace Translator.TypeScript

/-- A documentation comment, a paragraph followed by a tag {lit}`@see` for every address it
cites. -/
structure Documentation where
  /-- The paragraph of the comment. -/
  text : String
  /-- The addresses that the tags {lit}`@see` cite, each once. -/
  addresses : List String
  deriving Repr, DecidableEq

/-- A name that a file takes from a module it imports, or that it declares itself. -/
inductive Symbol where
  /-- A member of a module of Effect, such as {lit}`fromBigInt` of {lit}`Rational`, which the
  package {lit}`effect` exports by the name of the module. -/
  | effect (module member : String)
  /-- A member of a module of the theory, such as {lit}`Comp` of {lit}`Functor`, which the file
  imports as a namespace from the module of its path. -/
  | theory (qualifier path member : String)
  /-- A member of a module of the package, such as {lit}`make` of {lit}`Point` or
  {lit}`Primitive` of {lit}`Palette`, which the file imports as a namespace from the module of its
  path. -/
  | package (qualifier path member : String)
  /-- A declaration that a file of tests makes itself, such as {lit}`tableOf`, which it imports
  from no module. -/
  | declared (member : String)
  /-- A property of the global object, such as {lit}`Math`, which the file reads by its bare name,
  and as a property of {lit}`globalThis` where an import or a declaration of the file takes the
  name, as the module {lit}`Array` of Effect does. -/
  | global (member : String)
  deriving Repr, DecidableEq

/-- A literal of a value, which a type names as well. -/
inductive Literal where
  /-- A string, written between single quotes. -/
  | string (value : String)
  /-- A string of lines, written between backticks with its line breaks as they stand. -/
  | template (value : String)
  /-- A natural number. -/
  | number (value : Nat)
  /-- An integer of arbitrary size, written with the suffix {lit}`n`. -/
  | bigInt (value : Int)
  /-- A boolean, {lit}`true` or {lit}`false`. -/
  | boolean (value : Bool)
  /-- The value {lit}`undefined`. -/
  | undefined
  deriving Repr, DecidableEq

/-- A type that a keyword names. -/
inductive Keyword where
  /-- The type of strings. -/
  | string
  /-- The type of booleans. -/
  | boolean
  /-- The type of numbers. -/
  | number
  /-- The type of no value of interest. -/
  | void
  /-- The type of no value at all. -/
  | never
  /-- The type of every value, which a value must be narrowed from before use. -/
  | unknown
  deriving Repr, DecidableEq

/-- The variance that a type parameter declares with the modifiers {lit}`in` and {lit}`out`. -/
inductive Variance where
  /-- No modifier, so TypeScript infers the variance. -/
  | inferred
  /-- The modifier {lit}`in`. -/
  | contravariant
  /-- The modifier {lit}`out`. -/
  | covariant
  /-- The modifiers {lit}`in out`. -/
  | invariant
  deriving Repr, DecidableEq

/-- The layout of a list of parameters. -/
inductive Layout where
  /-- Every parameter on the line of the list. -/
  | inline
  /-- Every parameter on a line of its own, followed by a comma. -/
  | lines
  deriving Repr, DecidableEq

/-- A name that a type refers to. -/
inductive TypeName where
  /-- A name alone, such as {lit}`State` or {lit}`ReadonlyArray`. -/
  | identifier (name : String)
  /-- A name after the namespace or the value that holds it, such as {lit}`Functor.Comp`. -/
  | qualified (qualifier name : String)
  /-- A name that a file takes from a module it imports. -/
  | symbol (symbol : Symbol)
  deriving Repr, DecidableEq

/-- A pattern that a parameter binds its value to. -/
inductive Binding where
  /-- A name for the whole value. -/
  | identifier (name : String)
  /-- A pattern for every property of the value by its name, such as
  {lit}`{ first, second: next }`. -/
  | object (properties : List (String × Binding))
  /-- A pattern for every element of the value in order, such as {lit}`[first, second]`. -/
  | array (elements : List Binding)
  /-- A rest parameter binding all remaining arguments as an array, such as {lit}`...args`. -/
  | rest (name : String)
  deriving Repr, BEq

mutual

/-- A type. -/
inductive TypeExpression where
  /-- A type that a keyword names. -/
  | keyword (keyword : Keyword)
  /-- The type of one literal. -/
  | literal (literal : Literal)
  /-- A named type with its type arguments, such as {lit}`Option.Option<X>`. -/
  | reference (name : TypeName) (arguments : List TypeExpression)
  /-- The type of the object that a member of an interface belongs to. -/
  | this
  /-- The type of a property of a type, such as {lit}`this['Target']`. -/
  | indexed (object index : TypeExpression)
  /-- A read-only tuple, such as {lit}`readonly [X, Y]`. -/
  | tuple (elements : List TypeExpression)
  /-- A type of objects by its members, such as {lit}`{ readonly output: Output }`. -/
  | object (members : List Member)
  /-- A function type, with its type parameters. -/
  | function (typeParameters : List TypeParameter) (parameters : List Parameter)
      (result : TypeExpression)
  /-- A union of types, such as {lit}`0 | 1 | 2`. -/
  | union (members : List TypeExpression)
  /-- An intersection of types, such as {lit}`Fields & typeof Prototype`. -/
  | intersection (members : List TypeExpression)
  /-- The type of a value, such as {lit}`typeof Point.Type`. -/
  | query (name : TypeName)
  /-- The result of a function that tells whether its parameter of a name is of a type, such as
  {lit}`u is Coalgebra<HKT.TypeLambda, unknown>`. -/
  | predicate (parameter : String) (type : TypeExpression)

/-- A member of an interface or of a type of objects. -/
inductive Member where
  /-- A read-only property with its documentation comment. -/
  | property (documentation : Option Documentation) (name : String) (type : TypeExpression)
  /-- A read-only property whose key is the value of a constant of a name, such as
  {lit}`readonly [TypeId]: typeof TypeId`. -/
  | computed (key : String) (type : TypeExpression)
  /-- A call signature, with its type parameters. -/
  | call (typeParameters : List TypeParameter) (parameters : List Parameter)
      (result : TypeExpression)

/-- A parameter of a function or of a function type. -/
inductive Parameter where
  /-- A parameter by the pattern it binds and the type it annotates, where it annotates one. -/
  | mk (binding : Binding) (type : Option TypeExpression)

/-- A type parameter. -/
inductive TypeParameter where
  /-- A type parameter by its variance, its name, the type it extends, where it is constrained, and
  its default type, where it takes one. -/
  | mk (variance : Variance) (name : String) (constraint default : Option TypeExpression)

end

deriving instance Repr, BEq for TypeExpression, Member, Parameter, TypeParameter

/-- Gives the names that a pattern of a parameter binds, within the depth that the fuel allows. -/
def Binding.names : Nat → Binding → List String
  | 0, _ => []
  | fuel + 1, binding =>
    match binding with
    | .identifier name | .rest name => [name]
    | .object properties => properties.flatMap fun (_, binding) ↦ binding.names fuel
    | .array elements => elements.flatMap (Binding.names fuel)

/-- Gives a type of TypeScript with every reference to a type parameter of a name replaced, within
the depth that the fuel allows. -/
def TypeExpression.substitute (type : TypeExpression) (name : String)
    (replacement : TypeExpression) : Nat → TypeExpression
  | 0 => type
  | fuel + 1 =>
    let replace := fun inner ↦ TypeExpression.substitute inner name replacement fuel
    match type with
    | .reference (.identifier identifier) [] => if identifier == name then replacement else type
    | .reference typeName arguments => .reference typeName (arguments.map replace)
    | .indexed target index => .indexed (replace target) (replace index)
    | .tuple elements => .tuple (elements.map replace)
    | .object members =>
      .object (members.map fun member ↦ match member with
        | .property documentation memberName memberType =>
          .property documentation memberName (replace memberType)
        | .computed key memberType => .computed key (replace memberType)
        | .call typeParameters parameters result =>
          .call typeParameters (parameters.map fun parameter ↦ match parameter with
            | .mk binding parameterType => .mk binding (parameterType.map replace))
            (replace result))
    | .function typeParameters parameters result =>
      .function typeParameters (parameters.map fun parameter ↦ match parameter with
        | .mk binding parameterType => .mk binding (parameterType.map replace)) (replace result)
    | .union members => .union (members.map replace)
    | .intersection members => .intersection (members.map replace)
    | .predicate parameter predicated => .predicate parameter (replace predicated)
    | .keyword _ | .literal _ | .this | .query _ => type

/-- Tells whether a type of TypeScript names a type parameter of a name, within the depth that the
fuel allows. -/
def TypeExpression.mentions (type : TypeExpression) (name : String) (fuel : Nat) : Bool :=
  type.substitute name (.keyword .never) fuel != type

end Translator.TypeScript

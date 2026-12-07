/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

meta import Mathlib.Init -- shake: keep

/-!
# Syntax

The module defines the syntax of the TypeScript that the translator writes: the documentation
comments, the names that a file takes from a module of Effect, the types, the expressions, the
statements, the imports, and the modules, as data that {lit}`Print` writes as text,
{lit}`Imports` folds into the modules that a file imports, and {lit}`Template` builds from the
expressions of the arguments of an application.

## Implementation Notes

The syntax holds the TypeScript that the translator writes rather than the whole of TypeScript, so
every property and every tuple is read-only, an interface extends at most one interface, a
statement returns early only with nothing, as a test skips the values that break a hypothesis, and
a block returns a value only by its last statement, as a block binds constants before its value.

A name of Effect is a symbol of its own rather than a name in the text, so the imports of a file
follow from its syntax, and a symbol in a type names the module as a type alone, while a symbol in
an expression names it as a value.

Parentheses are a node of their own, as the syntax tree of TypeScript keeps them, so the text holds
parentheses where the syntax does. An operator, a negation, and a condition are the exception, as
the rules of a target nest them as templates without parentheses, so the text takes parentheses
around an operand that binds looser than its place, by the precedence of the operators of
JavaScript.

A list of parameters takes the layout that its node gives, on one line or on a line for every
parameter, as nothing else in the syntax tells the two apart.

The patterns, types, expressions, and statements, which hold lists of themselves, derive {name}`BEq`
in place of {name}`DecidableEq`, as Lean derives no decidable equality for an inductive type
nested in a list, and the checks compare them by {lit}`==` alone.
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
  /-- A property of the global object, such as {lit}`Array`, which the file reads as a property of
  {lit}`globalThis`, as a module of Effect that the file imports may take the same name. -/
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

/-- An operator of two operands. -/
inductive BinaryOperator where
  /-- The conjunction of two booleans, {lit}`&&`. -/
  | and
  /-- The disjunction of two booleans, {lit}`||`. -/
  | or
  /-- The order of two values, {lit}`<=`. -/
  | lessEqual
  /-- The strict order of two values, {lit}`<`. -/
  | lessThan
  /-- The sum of two numbers, {lit}`+`. -/
  | add
  /-- The difference of two numbers, {lit}`-`. -/
  | subtract
  /-- The product of two numbers, {lit}`*`. -/
  | multiply
  /-- The strict equality of two values, {lit}`===`. -/
  | strictEquals
  /-- The strict inequality of two values, {lit}`!==`. -/
  | strictNotEquals
  /-- The quotient of two numbers, {lit}`/`. -/
  | divide
  /-- The remainder of two numbers, with the sign of the dividend, {lit}`%`. -/
  | remainder
  /-- The conjunction of two integers of 32 bits, bit by bit, {lit}`&`. -/
  | bitwiseAnd
  /-- The disjunction of two integers of 32 bits, bit by bit, {lit}`|`. -/
  | bitwiseOr
  /-- The exclusive or of two integers of 32 bits, bit by bit, {lit}`^`. -/
  | bitwiseExclusiveOr
  /-- An integer of 32 bits shifted to the left, {lit}`<<`. -/
  | shiftLeft
  /-- An integer of 32 bits without sign shifted to the right, {lit}`>>>`. -/
  | unsignedShiftRight
  /-- The left operand, or the right where the left is {lit}`undefined` or {lit}`null`,
  {lit}`??`. -/
  | coalesce
  deriving Repr, DecidableEq

/-- An operator of one operand on numbers. -/
inductive UnaryOperator where
  /-- The negation of a number, {lit}`-`. -/
  | negate
  /-- The complement of an integer of 32 bits, bit by bit, {lit}`~`. -/
  | complement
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

mutual

/-- An expression. -/
inductive Expression where
  /-- A name alone. -/
  | identifier (name : String)
  /-- A name that a file takes from a module it imports. -/
  | symbol (symbol : Symbol)
  /-- A literal. -/
  | literal (literal : Literal)
  /-- A property of a value, such as {lit}`instance.map`. -/
  | member (object : Expression) (name : String)
  /-- An element of a value by its index, such as {lit}`table[state]`. -/
  | element (object index : Expression)
  /-- A call of a function. -/
  | call (callee : Expression) (arguments : List Expression)
  /-- A generic function at type arguments, such as {lit}`Function.identity<X>`. -/
  | instantiation (expression : Expression) (typeArguments : List TypeExpression)
  /-- An arrow function, with its type parameters, its parameters in their layout, and the type of
  its result, where it annotates one. -/
  | arrow (typeParameters : List TypeParameter) (parameters : List Parameter) (layout : Layout)
      (result : Option TypeExpression) (body : Body)
  /-- An object by its properties. -/
  | object (properties : List Property)
  /-- An array by its elements. -/
  | array (elements : List Expression)
  /-- The negation of a boolean. -/
  | not (operand : Expression)
  /-- An operator on numbers applied to one operand, such as {lit}`-x`. -/
  | unary (operator : UnaryOperator) (operand : Expression)
  /-- A number by its decimal digits and the power of ten that scales them, such as {lit}`2.5`. -/
  | numeral (mantissa : Nat) (exponent : Int)
  /-- A new object of a constructor, such as {lit}`new Uint8Array(n)`. -/
  | construct (constructor : Expression) (arguments : List Expression)
  /-- An expression between parentheses. -/
  | parenthesized (expression : Expression)
  /-- An expression whose arrays TypeScript reads as read-only tuples, such as
  {lit}`[x, y] as const`. -/
  | asConst (expression : Expression)
  /-- An operator applied to two operands, such as {lit}`inputs === undefined`. -/
  | binary (operator : BinaryOperator) (left right : Expression)
  /-- The value of one of two expressions by a condition,
  {lit}`condition ? whenTrue : whenFalse`. -/
  | conditional (condition whenTrue whenFalse : Expression)

/-- A property of an object. -/
inductive Property where
  /-- A property by its documentation comment, its name, and its value. -/
  | mk (documentation : Option Documentation) (name : String) (value : Expression)
  /-- A property whose key is the value of an expression, such as {lit}`[TypeId]: TypeId`. -/
  | computed (key value : Expression)
  /-- Every own property of the value of an expression, such as {lit}`...fields`. -/
  | spread (expression : Expression)

/-- The body of an arrow function. -/
inductive Body where
  /-- An expression, which the function gives. -/
  | expression (expression : Expression)
  /-- A block of statements. -/
  | block (statements : List Statement)

/-- A statement. -/
inductive Statement where
  /-- A constant, exported or not, with its documentation comment and the type it annotates,
  where it annotates one. -/
  | constant (documentation : Option Documentation) (exported : Bool) (name : String)
      (type : Option TypeExpression) (value : Expression)
  /-- A type alias, exported or not, with its documentation comment and its type parameters. -/
  | typeAlias (documentation : Option Documentation) (exported : Bool) (name : String)
      (typeParameters : List TypeParameter) (type : TypeExpression)
  /-- An interface, exported or not, with its documentation comment, its type parameters, the
  interface it extends, where it extends one, and its members. -/
  | interface (documentation : Option Documentation) (exported : Bool) (name : String)
      (typeParameters : List TypeParameter) (extended : Option TypeExpression)
      (members : List Member)
  /-- An expression, with its documentation comment. -/
  | expression (documentation : Option Documentation) (expression : Expression)
  /-- A return with nothing where a condition holds, {lit}`if (condition) { return; }`. -/
  | returnIf (condition : Expression)
  /-- A return of a value where a condition holds, {lit}`if (condition) return value;`. -/
  | returnWhen (condition value : Expression)
  /-- A return of a value, {lit}`return value;`. -/
  | «return» (value : Expression)
  /-- A choice of two blocks by a condition, {lit}`if (condition) { … } else { … }`. -/
  | ifElse (condition : Expression) (whenTrue whenFalse : List Statement)
  /-- A function, exported or not, with its documentation comment, which its first overload takes,
  its overloads, and its implementation by its type parameters, its parameters, the last of them
  optional where the overloads leave it out, its result, and the statements of its body. -/
  | function (documentation : Option Documentation) (exported : Bool) (name : String)
      (overloads : List Member) (typeParameters : List TypeParameter)
      (parameters : List Parameter) (optional : Bool) (result : TypeExpression)
      (statements : List Statement)
  /-- The export of a binding under another name, {lit}`export { binding as name };`, as a binding
  whose name JavaScript reserves takes the name with {lit}`_` after it. -/
  | exportAs (binding name : String)
  /-- The export of every export of a module as a namespace,
  {lit}`export * as name from 'path';`. -/
  | exportNamespace (name path : String)

end

deriving instance Repr, BEq for Expression, Property, Body, Statement

/-- A name that an import takes from a module, as a type alone or not. -/
structure ImportName where
  /-- Whether the import takes the name as a type alone. -/
  typeOnly : Bool
  /-- The name. -/
  name : String
  deriving Repr, DecidableEq

/-- An import of a module. -/
inductive Import where
  /-- An import of names that a module exports, as types alone or not, such as
  {lit}`import { Brand, type Option } from 'effect';`. -/
  | named (typeOnly : Bool) (names : List ImportName) (specifier : String)
  /-- An import of a whole module under a namespace, as a type alone or not, such as
  {lit}`import type * as Functor from '#src/Functor';`. -/
  | namespaced (typeOnly : Bool) (name specifier : String)
  deriving Repr, DecidableEq

/-- A module, a file of TypeScript. -/
structure Module where
  /-- The text of the comment that opens the file. -/
  header : String
  /-- The imports of the file in groups, each group apart from the next. -/
  imports : List (List Import)
  /-- The statements of the file. -/
  statements : List Statement
  deriving Repr, BEq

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

mutual

/-- Tells whether an expression names no variable but those that it binds itself or that are bound
around it, within the depth that the fuel allows. -/
def Expression.isClosed (bound : List String) : Nat → Expression → Bool
  | 0, _ => false
  | fuel + 1, expression =>
    match expression with
    | .identifier name => bound.contains name
    | .symbol _ | .literal _ | .numeral .. => true
    | .member whole _ | .not whole | .unary _ whole | .parenthesized whole | .asConst whole =>
      Expression.isClosed bound fuel whole
    | .element whole index | .binary _ whole index =>
      Expression.isClosed bound fuel whole && Expression.isClosed bound fuel index
    | .conditional condition whenTrue whenFalse =>
      Expression.isClosed bound fuel condition && Expression.isClosed bound fuel whenTrue &&
        Expression.isClosed bound fuel whenFalse
    | .call callee arguments | .construct callee arguments =>
      Expression.isClosed bound fuel callee && arguments.all (Expression.isClosed bound fuel)
    | .instantiation generic _ => Expression.isClosed bound fuel generic
    | .arrow _ parameters _ _ body =>
      let inner := bound ++ parameters.flatMap fun | .mk binding _ => binding.names fuel
      match body with
      | .expression body => Expression.isClosed inner fuel body
      | .block statements => statementsClosed inner fuel statements
    | .object properties => properties.all fun
      | .mk _ _ value | .spread value => Expression.isClosed bound fuel value
      | .computed key value =>
        Expression.isClosed bound fuel key && Expression.isClosed bound fuel value
    | .array elements => elements.all (Expression.isClosed bound fuel)

/-- Tells whether statements name no variable but those that they bind themselves or that are bound
around them, within the depth that the fuel allows. -/
def statementsClosed (bound : List String) : Nat → List Statement → Bool
  | 0, _ => false
  | fuel + 1, statements =>
    -- A constant of a block binds its name in the statements after it.
    (statements.foldl (init := (bound, true)) fun (names, closed) ↦ fun
      | .constant _ false name _ value =>
        (name :: names, closed && Expression.isClosed names fuel value)
      | .expression _ value | .return value | .returnIf value =>
        (names, closed && Expression.isClosed names fuel value)
      | .returnWhen condition value =>
        (names, closed && Expression.isClosed names fuel condition &&
          Expression.isClosed names fuel value)
      | .ifElse condition whenTrue whenFalse =>
        (names, closed && Expression.isClosed names fuel condition &&
          statementsClosed names fuel whenTrue && statementsClosed names fuel whenFalse)
      | _ => (names, false)).2

end

/-- Tells whether the body of an arrow function names no variable but those that it binds itself or
that are bound around it, within the depth that the fuel allows. -/
def Body.isClosed (bound : List String) (fuel : Nat) : Body → Bool
  | .expression value => value.isClosed bound fuel
  | .block statements => statementsClosed bound fuel statements

end Translator.TypeScript

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import TypeScript.Syntax.Type -- shake: keep

/-!
# Syntax

The module defines the syntax of the TypeScript that the translator writes beyond its types: the
operators, the expressions, the statements, the imports, and the modules, as data that
{lit}`Print` writes as text, {lit}`Imports` folds into the modules that a file imports, and
{lit}`Template` builds from the expressions of the arguments of an application, and whether an
expression names no variable but those bound around it.

## Implementation Notes

The syntax holds the TypeScript that the translator writes rather than the whole of TypeScript, so
every property and every tuple is read-only, an interface extends at most one interface, a
statement returns early only with nothing, as a test skips the values that break a hypothesis, and
a block returns a value only by its last statement, as a block binds constants before its value.

Parentheses are a node of their own, as the syntax tree of TypeScript keeps them, so the text holds
parentheses where the syntax does. An operator, a negation, and a condition are the exception, as
the rules of a target nest them as templates without parentheses, so the text takes parentheses
around an operand that binds looser than its place, by the precedence of the operators of
JavaScript.

The expressions and the statements, which hold lists of themselves, derive {name}`BEq` in place of
{name}`DecidableEq`, as Lean derives no decidable equality for an inductive type nested in a list,
and the checks compare them by {lit}`==` alone.
-/

public section

namespace Translator.TypeScript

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
  /-- An indexed read whose caller has established presence. The postfix assertion erases in JS. -/
  | elementNonNull (object index : Expression)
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
  /-- A block-local variable initialized by an expression, with an optional type annotation. -/
  | mutable (name : String) (value : Expression) (type : Option TypeExpression := none)
  /-- A lexical scope for the declarations of an inlined loop. -/
  | scope (body : List Statement)
  /-- Replace the value of a mutable local. -/
  | assign (name : String) (value : Expression)
  /-- Write one element of a buffer. -/
  | assignIndex (array index value : Expression)
  /-- Iterate upward from an inclusive start to an exclusive stop. -/
  | forRange (index : String) (start stop stride : Expression) (body : List Statement)
  /-- Repeat a block while its condition holds. -/
  | whileLoop (condition : Expression) (body : List Statement)
  /-- Throw an exception with the given value. -/
  | throwError (value : Expression)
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
    | .element whole index | .elementNonNull whole index | .binary _ whole index =>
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
      | .constant _ false name _ value | .mutable name value _ =>
        (name :: names, closed && Expression.isClosed names fuel value)
      | .assign name value =>
        (names, closed && names.contains name && Expression.isClosed names fuel value)
      | .assignIndex array index value =>
        (names, closed && Expression.isClosed names fuel array &&
          Expression.isClosed names fuel index && Expression.isClosed names fuel value)
      | .forRange index start stop stride body =>
        let inner := index :: names
        (names, closed && Expression.isClosed (names.filter (· != index)) fuel start &&
          Expression.isClosed inner fuel stop && Expression.isClosed inner fuel stride &&
          statementsClosed inner fuel body)
      | .scope body => (names, closed && statementsClosed names fuel body)
      | .whileLoop condition body =>
        (names, closed && Expression.isClosed names fuel condition && statementsClosed names fuel body)
      | .throwError value | .expression _ value | .return value | .returnIf value =>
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

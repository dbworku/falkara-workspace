/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import TypeScript.Syntax

/-!
# Template

The module defines the template of an expression of TypeScript with a hole for every argument of an
application, the expression that a template takes at the expressions of the arguments or the
failure where they do not fill its holes, the expressions that a template holds as they stand, and
the check that an expression names no variable but those that it binds itself or that are bound
around it.

## Implementation Notes

A template is data rather than a function, so a check reads it as it stands.

A template may name an argument more than once, as a condition does, which TypeScript evaluates
anew each time, as every argument is a value without effects.

A template binds no name of its own around an argument, so no argument meets a name that the
template binds. A function of two parameters that a template takes where Lean takes a function that
gives a function is the argument with its two arrows merged, which binds the names that the
argument binds, and an expression that a template holds as it stands is closed, which the check of
an expression tells.

A failure tells what the arguments lack and names no application, as a template knows nothing of
what it is the template of, so its caller names the application in a failure of its own.
-/

public section

namespace Translator.TypeScript

/-- The template of an expression of TypeScript, with a hole for every argument of an
application. -/
inductive Template where
  /-- The argument at an index. -/
  | argument (index : Nat)
  /-- A name that a file takes from a module it imports. -/
  | symbol (symbol : Symbol)
  /-- A literal. -/
  | literal (literal : Literal)
  /-- A call of a function. -/
  | call (callee : Template) (arguments : List Template)
  /-- An array by its elements. -/
  | array (elements : List Template)
  /-- The argument at an index, a function that gives a function, as one function of both
  parameters. -/
  | uncurried (index : Nat)
  /-- An expression that names no argument and no variable but its own. -/
  | closed (expression : Expression)
  /-- An operator applied to two operands. -/
  | binary (operator : BinaryOperator) (left right : Template)
  /-- The value of one of two templates by a condition. -/
  | conditional (condition whenTrue whenFalse : Template)
  /-- The negation of a boolean. -/
  | not (operand : Template)
  /-- A call of a method of an object by its name. -/
  | method (object : Template) (name : String) (arguments : List Template)
  deriving Repr, BEq

/-- The failure of a template to take an expression at the expressions of the arguments. -/
inductive Template.Failure where
  /-- The template names an argument that the arguments do not give. -/
  | missingArgument
  /-- The template takes the argument at an index for a function that gives a function, and the
  argument is another expression. -/
  | uncurriedArgument (index : Nat)
  deriving Repr, DecidableEq

/-- Gives the expression that a template takes at the expressions of the arguments of an
application, or fails where it names an argument that the arguments do not give or takes for a
function that gives a function an argument that is no such function. -/
def Template.instantiate (arguments : List Expression) :
    Template → Except Template.Failure Expression
  | .argument index => match arguments[index]? with
    | some expression => pure expression
    | none => throw .missingArgument
  | .symbol name => pure (.symbol name)
  | .literal value => pure (.literal value)
  | .call callee templates => do
    return .call (← Template.instantiate arguments callee) (← instantiateAll templates)
  | .array templates => .array <$> instantiateAll templates
  | .uncurried index => match arguments[index]? with
    | some (.arrow [] [first] _ none (.expression (.arrow [] [second] _ none body))) =>
      pure (.arrow [] [first, second] .inline none body)
    | some _ => throw (.uncurriedArgument index)
    | none => throw .missingArgument
  | .closed expression => pure expression
  | .binary operator left right => do
    return .binary operator (← Template.instantiate arguments left)
      (← Template.instantiate arguments right)
  | .conditional condition whenTrue whenFalse => do
    return .conditional (← Template.instantiate arguments condition)
      (← Template.instantiate arguments whenTrue)
      (← Template.instantiate arguments whenFalse)
  | .not operand => .not <$> Template.instantiate arguments operand
  | .method object name templates => do
    return .call (.member (← Template.instantiate arguments object) name)
      (← instantiateAll templates)
where
  /-- Gives the expressions that the templates take, in order. -/
  instantiateAll : List Template → Except Template.Failure (List Expression)
    | [] => pure []
    | template :: rest => do
      return (← Template.instantiate arguments template) :: (← instantiateAll rest)

/-- Gives the names that a pattern of a parameter binds, within the depth that the fuel allows. -/
def bindingNamesOf : Nat → Binding → List String
  | 0, _ => []
  | fuel + 1, binding =>
    match binding with
    | .identifier name => [name]
    | .object properties => properties.flatMap fun (_, binding) ↦ bindingNamesOf fuel binding
    | .array elements => elements.flatMap (bindingNamesOf fuel)

/-- Tells whether an expression names no variable but those that it binds itself or that are bound
around it, and tells so of no expression whose depth exceeds the fuel or whose arrow function takes
a block, which the check does not read. -/
def isClosed (bound : List String) : Nat → Expression → Bool
  | 0, _ => false
  | fuel + 1, expression =>
    match expression with
    | .identifier name => bound.contains name
    | .symbol _ | .literal _ => true
    | .member whole _ | .not whole | .parenthesized whole | .asConst whole =>
      isClosed bound fuel whole
    | .element whole index | .binary _ whole index =>
      isClosed bound fuel whole && isClosed bound fuel index
    | .conditional condition whenTrue whenFalse =>
      isClosed bound fuel condition && isClosed bound fuel whenTrue &&
        isClosed bound fuel whenFalse
    | .call callee arguments =>
      isClosed bound fuel callee && arguments.all (isClosed bound fuel)
    | .instantiation generic _ => isClosed bound fuel generic
    | .arrow _ parameters _ _ (.expression body) =>
      isClosed (bound ++ parameters.flatMap fun | .mk binding _ => bindingNamesOf fuel binding)
        fuel body
    | .arrow _ _ _ _ (.block _) => false
    | .object properties => properties.all fun
      | .mk _ _ value | .spread value => isClosed bound fuel value
      | .computed key value => bound.contains key && isClosed bound fuel value
    | .array elements => elements.all (isClosed bound fuel)

/-- Gives the expressions that a template holds as they stand, the expressions that name no
argument. -/
def Template.closedOf : Template → List Expression
  | .closed expression => [expression]
  | .call callee templates => Template.closedOf callee ++ templates.attach.flatMap
      fun ⟨template, _⟩ ↦ Template.closedOf template
  | .array templates => templates.attach.flatMap fun ⟨template, _⟩ ↦ Template.closedOf template
  | .binary _ left right => Template.closedOf left ++ Template.closedOf right
  | .conditional condition whenTrue whenFalse =>
    Template.closedOf condition ++ Template.closedOf whenTrue ++ Template.closedOf whenFalse
  | .not operand => Template.closedOf operand
  | .method object _ templates => Template.closedOf object ++ templates.attach.flatMap
      fun ⟨template, _⟩ ↦ Template.closedOf template
  | .argument _ | .symbol _ | .literal _ | .uncurried _ => []

end Translator.TypeScript

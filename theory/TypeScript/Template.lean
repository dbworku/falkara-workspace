/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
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
template binds, and an expression that a template holds as it stands is closed, which the check of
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
  /-- An expression that names no argument and no variable but its own. -/
  | closed (expression : Expression)
  /-- An operator applied to two operands. -/
  | binary (operator : BinaryOperator) (left right : Template)
  /-- The value of one of two templates by a condition. -/
  | conditional (condition whenTrue whenFalse : Template)
  /-- The negation of a boolean. -/
  | not (operand : Template)
  /-- An operator on numbers applied to one operand. -/
  | unary (operator : UnaryOperator) (operand : Template)
  /-- An element of a value by its index. -/
  | element (object index : Template)
  /-- A property read on an object by its name. -/
  | member (object : Template) (name : String)
  /-- A call of a method of an object by its name. -/
  | method (object : Template) (name : String) (arguments : List Template)
  /-- A zero-parameter arrow function returning a template body without binding any name. -/
  | thunk (body : Template)
  deriving Repr, BEq

/-- The failure of a template to take an expression at the expressions of the arguments. -/
inductive Template.Failure where
  /-- The template names an argument that the arguments do not give. -/
  | missingArgument
  deriving Repr, DecidableEq

/-- Gives the expression that a template takes at the expressions of the arguments of an
application, or fails where it names an argument that the arguments do not give. -/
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
  | .closed expression => pure expression
  | .binary operator left right => do
    return .binary operator (← Template.instantiate arguments left)
      (← Template.instantiate arguments right)
  | .conditional condition whenTrue whenFalse => do
    return .conditional (← Template.instantiate arguments condition)
      (← Template.instantiate arguments whenTrue)
      (← Template.instantiate arguments whenFalse)
  | .not operand => .not <$> Template.instantiate arguments operand
  | .unary operator operand => .unary operator <$> Template.instantiate arguments operand
  | .element object index => do
    return .element (← Template.instantiate arguments object)
      (← Template.instantiate arguments index)
  | .member object name => (.member · name) <$> Template.instantiate arguments object
  | .method object name templates => do
    return .call (.member (← Template.instantiate arguments object) name)
      (← instantiateAll templates)
  | .thunk body =>
    (.arrow [] [] .inline none ∘ .expression) <$> Template.instantiate arguments body
where
  /-- Gives the expressions that the templates take, in order. -/
  instantiateAll : List Template → Except Template.Failure (List Expression)
    | [] => pure []
    | template :: rest => do
      return (← Template.instantiate arguments template) :: (← instantiateAll rest)

/-- Tells whether a template defers a part of it to an arrow function without parameters, which
evaluates the part only where it is called. -/
def Template.defers : Template → Bool
  | .thunk _ => true
  | .call callee templates | .method callee _ templates =>
    callee.defers || templates.attach.any fun ⟨template, _⟩ ↦ template.defers
  | .array templates => templates.attach.any fun ⟨template, _⟩ ↦ template.defers
  | .binary _ left right | .element left right => left.defers || right.defers
  | .conditional condition whenTrue whenFalse =>
    condition.defers || whenTrue.defers || whenFalse.defers
  | .member object _ | .not object | .unary _ object => object.defers
  | .argument _ | .symbol _ | .literal _ | .closed _ => false

/-- Gives the names that a pattern of a parameter binds, within the depth that the fuel allows. -/
def bindingNamesOf : Nat → Binding → List String
  | 0, _ => []
  | fuel + 1, binding =>
    match binding with
    | .identifier name | .rest name => [name]
    | .object properties => properties.flatMap fun (_, binding) ↦ bindingNamesOf fuel binding
    | .array elements => elements.flatMap (bindingNamesOf fuel)

/-- Tells whether an expression names no variable but those that it binds itself or that are bound
around it, and tells so of no expression whose depth exceeds the fuel or whose arrow function takes
a block of other statements than constants, expressions, and returns, which the check does not
read. -/
def isClosed (bound : List String) : Nat → Expression → Bool
  | 0, _ => false
  | fuel + 1, expression =>
    match expression with
    | .identifier name => bound.contains name
    | .symbol _ | .literal _ | .numeral .. => true
    | .member whole _ | .not whole | .unary _ whole | .parenthesized whole | .asConst whole =>
      isClosed bound fuel whole
    | .element whole index | .binary _ whole index =>
      isClosed bound fuel whole && isClosed bound fuel index
    | .conditional condition whenTrue whenFalse =>
      isClosed bound fuel condition && isClosed bound fuel whenTrue &&
        isClosed bound fuel whenFalse
    | .call callee arguments | .construct callee arguments =>
      isClosed bound fuel callee && arguments.all (isClosed bound fuel)
    | .instantiation generic _ => isClosed bound fuel generic
    | .arrow _ parameters _ _ body =>
      let inner := bound ++ parameters.flatMap fun | .mk binding _ => bindingNamesOf fuel binding
      match body with
      | .expression body => isClosed inner fuel body
      -- A constant of a block binds its name in the statements after it.
      | .block statements => (statements.foldl (init := (inner, true)) fun (names, closed) ↦ fun
          | .constant _ false name _ value => (name :: names, closed && isClosed names fuel value)
          | .expression _ value | .return value => (names, closed && isClosed names fuel value)
          | _ => (names, false)).2
    | .object properties => properties.all fun
      | .mk _ _ value | .spread value => isClosed bound fuel value
      | .computed key value => isClosed bound fuel key && isClosed bound fuel value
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
  | .member object _ | .not object | .unary _ object | .thunk object => Template.closedOf object
  | .element object index => Template.closedOf object ++ Template.closedOf index
  | .method object _ templates => Template.closedOf object ++ templates.attach.flatMap
      fun ⟨template, _⟩ ↦ Template.closedOf template
  | .argument _ | .symbol _ | .literal _ => []

end Translator.TypeScript

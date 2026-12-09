/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import TypeScript.Kernel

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
  /-- An expression whose arrays TypeScript reads as read-only tuples. -/
  | asConst (operand : Template)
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
  /-- A bounded loop with locally owned state. -/
  | kernel (loop : Kernel)
  /-- A zero-parameter arrow function returning a template body without binding any name. -/
  | thunk (body : Template)
  /-- Applies a closed template of one argument to the result of an arrow, or writes the
  composition given by the binding when the function has another form. -/
  | mapReturn (function transform fallback : Template)
  /-- Rewrites the callback of a two-argument map, retaining the source of that map. The
  binding supplies the mapped callback and the fallback for other expressions. -/
  | mapCallback (operator : Symbol) (operand callback fallback : Template)
  /-- Opens a pair of simple reads in a template with two local holes. -/
  | openPair (pair body fallback : Template)
  deriving Repr, BEq

/-- The failure of a template to take an expression at the expressions of the arguments. -/
inductive Template.Failure where
  /-- The template names an argument that the arguments do not give. -/
  | missingArgument
  /-- A loop callback or accumulator cannot be lowered in this fragment. -/
  | unsupportedLoop
  deriving Repr, DecidableEq

/-- Changes the result of an arrow whose block consists of constants and a final return. -/
private def mapResult? (transform : Expression → Option Expression) : Body → Option Body
  | .expression value => .expression <$> transform value
  | .block statements => .block <$> walk statements
where
  walk : List Statement → Option (List Statement)
    | [.return value] => return [.return (← transform value)]
    | head@(.constant ..) :: rest => (head :: ·) <$> walk rest
    | _ => none

/-- A variable or a projection of one, used when a binding rearranges a literal pair. -/
private def simpleRead : Expression → Bool
  | .identifier _ => true
  | .member value _ => simpleRead value
  | _ => false

/-- Gives the expression that a template takes at the expressions of the arguments of an
application, or fails where it names an argument that the arguments do not give. -/
def Template.instantiate (arguments : List Expression) :
    Template → Except Template.Failure Expression
  | .kernel loop => do
    let some body := loop.block? arguments | throw .unsupportedLoop
    match body with
    | [.return e] => return e
    | _ => return .call (.parenthesized (.arrow [] [] .inline none (.block body))) []
  | .argument index => match arguments[index]? with
    | some expression => pure expression
    | none => throw .missingArgument
  | .symbol name => pure (.symbol name)
  | .literal value => pure (.literal value)
  | .call callee templates => do
    return .call (← Template.instantiate arguments callee) (← instantiateAll templates)
  | .array templates => .array <$> instantiateAll templates
  | .asConst operand => .asConst <$> Template.instantiate arguments operand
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
  | .mapReturn function transform fallback => do
    if let .arrow types parameters layout none body ← Template.instantiate arguments function then
      if let some mapped := mapResult? (fun value ↦
          (Template.instantiate [value] transform).toOption) body then
        return .arrow types parameters layout none mapped
    Template.instantiate arguments fallback
  | .mapCallback operator operand callback fallback => do
    if let .call (.symbol given) [source, f] ← Template.instantiate arguments operand then
      if given == operator then
        return .call (.symbol operator) [source, ← Template.instantiate [f] callback]
    Template.instantiate arguments fallback
  | .openPair pair body fallback => do
    if let .asConst (.array [first, second]) ← Template.instantiate arguments pair then
      if simpleRead first && simpleRead second then
        return ← Template.instantiate [first, second] body
    Template.instantiate arguments fallback
  | .thunk body =>
    (.arrow [] [] .inline none ∘ .expression) <$> Template.instantiate arguments body
where
  /-- Gives the expressions that the templates take, in order. -/
  instantiateAll : List Template → Except Template.Failure (List Expression)
    | [] => pure []
    | template :: rest => do
      return (← Template.instantiate arguments template) :: (← instantiateAll rest)

/-- Gives the indices of the arguments that a template names, all of them or only those deferred
inside a thunk. -/
def Template.argumentIndices (deferredOnly : Bool := false) : Template → List Nat
  | .mapReturn function _ fallback | .openPair function _ fallback
  | .mapCallback _ function _ fallback =>
    function.argumentIndices deferredOnly ++ fallback.argumentIndices deferredOnly
  | .kernel loop => if deferredOnly then [] else List.range loop.arity
  | .argument index => if deferredOnly then [] else [index]
  | .thunk body => body.argumentIndices false
  | .call callee templates | .method callee _ templates =>
    callee.argumentIndices deferredOnly ++
      templates.attach.flatMap fun ⟨template, _⟩ ↦ template.argumentIndices deferredOnly
  | .array templates =>
    templates.attach.flatMap fun ⟨template, _⟩ ↦ template.argumentIndices deferredOnly
  | .binary _ left right | .element left right =>
    left.argumentIndices deferredOnly ++ right.argumentIndices deferredOnly
  | .conditional condition whenTrue whenFalse =>
    condition.argumentIndices deferredOnly ++ whenTrue.argumentIndices deferredOnly ++
      whenFalse.argumentIndices deferredOnly
  | .member object _ | .not object | .unary _ object | .asConst object =>
    object.argumentIndices deferredOnly
  | .symbol _ | .literal _ | .closed _ => []

/-- Gives the least count of arguments that fills every argument hole of a template. -/
def Template.arity (template : Template) : Nat :=
  template.argumentIndices.foldl (fun bound index ↦ max bound (index + 1)) 0

/-- Gives the expression that a template writes with every argument as a hole named after its
index, such as {lit}`$0`. -/
def Template.holes (template : Template) : Expression :=
  let placeholders := (List.range template.arity).map fun index ↦ Expression.identifier s!"${index}"
  match template.instantiate placeholders with
  | .ok expression => expression
  | .error _ => .literal .undefined

/-- Gives the expressions that a template holds as they stand, the expressions that name no
argument. -/
def Template.closedOf : Template → List Expression
  | .mapReturn function transform fallback | .openPair function transform fallback
  | .mapCallback _ function transform fallback =>
    function.closedOf ++ transform.closedOf ++ fallback.closedOf
  | .closed expression => [expression]
  | .call callee templates => Template.closedOf callee ++ templates.attach.flatMap
      fun ⟨template, _⟩ ↦ Template.closedOf template
  | .array templates => templates.attach.flatMap fun ⟨template, _⟩ ↦ Template.closedOf template
  | .binary _ left right => Template.closedOf left ++ Template.closedOf right
  | .conditional condition whenTrue whenFalse =>
    Template.closedOf condition ++ Template.closedOf whenTrue ++ Template.closedOf whenFalse
  | .member object _ | .not object | .unary _ object | .thunk object | .asConst object =>
    Template.closedOf object
  | .element object index => Template.closedOf object ++ Template.closedOf index
  | .method object _ templates => Template.closedOf object ++ templates.attach.flatMap
      fun ⟨template, _⟩ ↦ Template.closedOf template
  | .argument _ | .symbol _ | .literal _ | .kernel _ => []

end Translator.TypeScript

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Translator.Target.Effect.Declaration
public import Translator.Target.Effect.Rules

import Translator.Path

/-!
# Term

The module defines the expressions of TypeScript that the terms of the core take in a test of
Effect: a variable by its name, or by the expression that reads it from the data of the test where
the test draws it, the data by their name, a natural number as an integer of arbitrary size, an
element of a tuple by its index, a field by its name, a pair as a tuple or a record, the application
of a function as a call, a function of one parameter as an arrow function, whose parameter takes a
pair apart as an array or an object and annotates its type where the core gives one, a value bound
to a name as a constant of a block that returns the body, a structure by the constructor of its
module, or as the object of its fields where it is bundled and the term is the body of a function of
its module, a function of the theory by its name in its module, and a primitive by the rule of
Effect.

## Implementation Notes

A test imports every module of the package that it names as a namespace after the last word of the
module of the theory, such as `Point.make`, as a value, as a test calls the module rather than the
generated module, so that the test bounds the implementation.

A parameter of a function shadows a variable of the same name, so it reads as itself in the body,
and so does every name that a pattern or a constant binds.

A function whose body binds a value takes the block of the constants and the return of the body as
its body, and a binding anywhere else is the call of a function of no parameters with that block,
as an expression of TypeScript binds no constant. A function that gives an object takes it between
parentheses, which TypeScript would read as a block otherwise.

The type of a parameter names every declaration of the theory after the namespace of its module,
as a term with the type of a parameter is written outside every module of the theory.

A pair without names of fields is a read-only tuple, `[x, y] as const`, as every product of the
theory is one, and TypeScript reads an array that nothing types as an array of the union of its
elements, as where a function that gives a pair is the step of `Stream.unfold`.

The body of a function lies in a generated module, which takes no value of a module of the package,
as the module of the package imports the generated module. A bundled structure is the object of its
fields there, as its constructor gives that object at the identity monad alone, while the object
takes the type that its place expects at every monad, and every other structure takes the
constructor of the generated module of its declaration. A function of the theory is
called in the generated module of its declaration, where that module implements it, and refuses
otherwise, and a body at the monad of Effect calls a function in a monad at the monad of Effect,
where the generated module implements it there, as the function at the same monad is the one that
its definition applies.

The one value of the type of one value is no parameter of a function, and a pattern refuses it as
a component of a pair, which no reading of the theory gives.
-/

public section

namespace Translator.Effect

/-- What a lowering of a term knows beyond the term: the namespace of the theory, after which the
modules of the package take their paths, and the expression that reads every variable that the
test draws from its data, where the two differ. -/
structure TermContext where
  /-- The namespace of the theory. -/
  theory : Lean.Name
  /-- The expression that reads a variable from the data of the test, by the name of the
  variable. -/
  readers : List (String × TypeScript.Expression)
  /-- The module of the theory whose generated module the term is the body of a function of, where
  it is one, as such a term takes no value of a module of the package. -/
  module : Option Lean.Name := none
  /-- The bundled structures of the theory, which the term builds as an object, as their
  constructor gives the object of its fields itself. -/
  bundles : List Core.Reference := []
  /-- The functions whose generated module implements them, by their module and their name, which
  the body of a function calls there. -/
  generated : List (Lean.Name × String) := []
  /-- The monad that the function whose body the term is is written at, where it is written at
  one, at which the body calls every function in a monad. -/
  monad : Option Core.FunctionMonad := none

/-- Gives the symbol of a member of the module of the package that holds a declaration, which a
test imports as a namespace after the last word of the module of the theory. -/
def packageOf (theory : Lean.Name) (reference : Core.Reference) (member : String) :
    TypeScript.Symbol :=
  .package (match reference.module with
      | .str _ last => last
      | _ => "")
    (pathOf theory reference.module) member

/-- Gives the expression of a member of the generated module that holds a declaration, in the body
of a function of a module: the name alone where the module is the same, and the symbol of the
generated module of the declaration otherwise, which the file imports as a namespace after the last
word of the module of the theory. -/
def theoryMemberOf (theory module : Lean.Name) (reference : Core.Reference) (member : String) :
    TypeScript.Expression :=
  if reference.module == module then .identifier member
  else .symbol (.theory (match reference.module with
      | .str _ last => last
      | _ => "")
    (pathOf theory reference.module) member)

/-- Gives the pattern of TypeScript that a pattern of the core binds a parameter to, or refuses
where the one value of the type of one value is a component of a pair. -/
def bindingOf : Core.Pattern → Except Refusal TypeScript.Binding
  | .name name => pure (.identifier name)
  | .pair none first second => return .array [← bindingOf first, ← bindingOf second]
  | .pair (some (firstName, secondName)) first second =>
    return .object [(firstName, ← bindingOf first), (secondName, ← bindingOf second)]
  | .unit => throw .unitComponent

/-- Gives the names that a pattern of the core binds, in order. -/
def boundOf : Core.Pattern → List String
  | .name name => [name]
  | .pair _ first second => boundOf first ++ boundOf second
  | .unit => []

/-- Gives the expression that the body of an arrow function gives: the expression itself, or the
call of a function of no parameters with the block. -/
def expressionOf : TypeScript.Body → TypeScript.Expression
  | .expression expression => expression
  | .block statements => .call (.parenthesized (.arrow [] [] .inline none (.block statements))) []

/-- Gives the statements of a block that gives what the body of an arrow function gives: the
statements of the block itself, or the return of the expression. -/
def statementsOf : TypeScript.Body → List TypeScript.Statement
  | .expression expression => [.«return» expression]
  | .block statements => statements

mutual

/-- Gives the body of an arrow function that a term takes, a block where the term binds a value and
an expression otherwise, or refuses where the rule of a primitive names an argument that the
application does not give or a pattern takes the one value of the type of one value as a
component. -/
def lowerBody (context : TermContext) : Core.Term → Except Refusal TypeScript.Body
  | .bound name => pure (.expression ((context.readers.lookup name).getD (.identifier name)))
  | .sample name => pure (.expression (.identifier name))
  | .natural value => pure (.expression (.literal (.bigInt value)))
  | .element term index =>
    return .expression (.element (expressionOf (← lowerBody context term))
      (.literal (.number index)))
  | .field term name => return .expression (.member (expressionOf (← lowerBody context term)) name)
  | .pair none first second =>
    return .expression (.asConst (.array
      [expressionOf (← lowerBody context first), expressionOf (← lowerBody context second)]))
  | .pair (some (firstName, secondName)) first second =>
    return .expression (.object [.mk none firstName (expressionOf (← lowerBody context first)),
      .mk none secondName (expressionOf (← lowerBody context second))])
  | .morphism function => lowerBody context function
  | .functorMap functor morphism =>
    return .expression (.call (.member (.identifier functor.decapitalize) "map")
      [expressionOf (← lowerBody context morphism)])
  | .apply function argument | .applyMorphism function argument =>
    return .expression (.call (expressionOf (← lowerBody context function))
      [expressionOf (← lowerBody context argument)])
  | .lambda binder body => do
    let parameters ← match binder.pattern with
      | .unit => pure []
      | pattern => do
        pure [TypeScript.Parameter.mk (← bindingOf pattern) (binder.type.map
          (lowerType { theory := context.theory, mainModule := .anonymous, channels := false }))]
    -- Every name that the pattern binds shadows a variable of the same name.
    let bound := boundOf binder.pattern
    let body ← match ← lowerBody
        { context with readers := context.readers.filter (!bound.contains ·.1) } body with
      | .expression (.object properties) => pure (.expression (.parenthesized (.object properties)))
      | body => pure body
    return .expression (.arrow [] parameters .inline none body)
  | .bind name value body => do
    -- The name shadows a variable of the same name.
    let rest ← lowerBody { context with readers := context.readers.filter (·.1 != name) } body
    return .block (.constant none false name none (expressionOf (← lowerBody context value)) ::
      statementsOf rest)
  | .construct reference _ fields => do
    let object := TypeScript.Expression.object (← lowerFields context fields)
    match context.module with
    | none => return .expression (.call
        (.symbol (packageOf context.theory reference (constructorNameOf reference))) [object])
    | some module =>
      if context.bundles.contains reference then return .expression object
      else return .expression (.call
        (theoryMemberOf context.theory module reference (constructorNameOf reference)) [object])
  | .global reference arguments => do
    let arguments ← lowerTerms context arguments
    match context.module with
    | none => return .expression (.call
        (.symbol (packageOf context.theory reference (valueNameOf reference))) arguments)
    | some module =>
      -- A body at the monad of Effect calls a function in a monad at the monad of Effect, where
      -- the function is written there, and the function itself otherwise.
      let name := if context.monad matches some (.effect ..) &&
          context.generated.contains (reference.module, valueNameOf reference.atEffect) then
          valueNameOf reference.atEffect
        else valueNameOf reference
      -- A function whose generated module does not implement it lies in the module of the
      -- package alone, which the generated module never takes a value of.
      unless context.generated.contains (reference.module, name) do
        throw (.bodyReference reference.declaration)
      return .expression (.call (theoryMemberOf context.theory module reference name) arguments)
  | .primitive primitive arguments => do
    let arguments ← lowerTerms context arguments
    match rule primitive with
    | .implemented template _ =>
      return .expression (← template.instantiate primitive.word arguments)
    | .unavailable _ => throw (.templateArity primitive.word)

/-- Gives the expressions of TypeScript that terms take, in order. -/
def lowerTerms (context : TermContext) :
    List Core.Term → Except Refusal (List TypeScript.Expression)
  | [] => pure []
  | term :: rest => return expressionOf (← lowerBody context term) :: (← lowerTerms context rest)

/-- Gives the properties of the object of a structure that the values of its fields take. -/
def lowerFields (context : TermContext) :
    List (String × Core.Term) → Except Refusal (List TypeScript.Property)
  | [] => pure []
  | (name, term) :: rest =>
    return .mk none name (expressionOf (← lowerBody context term)) :: (← lowerFields context rest)

end

/-- Gives the expression of TypeScript that a term takes, or refuses where the rule of a primitive
names an argument that the application does not give or a pattern takes the one value of the type
of one value as a component. -/
def lowerTerm (context : TermContext) (term : Core.Term) :
    Except Refusal TypeScript.Expression :=
  return expressionOf (← lowerBody context term)

end Translator.Effect

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Binding.Effect.Rules
public import Core.Term
public import Translator.Refusal -- shake: keep

/-!
# Block

The module defines the blocks of TypeScript that the lowering of a term of the core into Effect
builds: the names that the bindings of a term bind outside every function, whether its binders bind
names of their own, the expression and the statements of a body, the statements that run bodies in
order before a continuation, the choice between two blocks, and the body that the rule of Effect
writes for a primitive at the bodies of its arguments.

## Implementation Notes

A function whose body binds a value takes the block of the constants and the return of the body as
its body. As an expression of TypeScript binds no constant, a term in the place of an expression of
which a part binds a value writes the statements of the part first in the block around it and its
expression after them, rather than the call of a function of no parameters with a block. Where those
statements end in a choice between two blocks, each block takes the statements that follow, as the
model of JavaScript of the certificate assigns no variable after its declaration. A choice, a
conjunction, and a disjunction of which a branch is a block are the choice between the blocks of
their branches, {lit}`if (condition) { … } else { … }`, so that the statements of a branch run only
where the condition chooses it. A rule that defers an argument to a function without parameters,
such as the default of an option, takes a block as the call of a function of no parameters with the
block, so that its statements run only where the rule calls the function. A function that gives an
object takes it between parentheses, which TypeScript would read as a block otherwise.
-/

@[expose] public section

namespace Translator.Effect

mutual

/-- Gives every name that a binding of a term binds outside every function of the term, which the
block around the term declares as a constant where the term lies in the place of an expression. -/
def hoistedNames : Core.Term → List String
  | .array terms | .global _ terms | .primitive _ terms => hoistedNamesAll terms
  | .element term _ | .field term _ | .morphism term | .functorMap _ term => hoistedNames term
  | .pair _ first second | .applyMorphism first second => hoistedNames first ++ hoistedNames second
  | .call function arguments => hoistedNames function ++ hoistedNamesAll arguments
  | .bind name value body => name :: (hoistedNames value ++ hoistedNames body)
  | .construct _ _ fields => hoistedNamesFields fields
  | .lambda .. | .bound _ | .sample _ | .natural _ | .number _ | .numeral .. | .character _
  | .text _ | .unit => []

/-- Gives every name that a binding of terms binds outside every function of the terms. -/
def hoistedNamesAll : List Core.Term → List String
  | [] => []
  | term :: rest => hoistedNames term ++ hoistedNamesAll rest

/-- Gives every name that a binding of the values of fields binds outside every function of the
values. -/
def hoistedNamesFields : List (String × Core.Term) → List String
  | [] => []
  | (_, term) :: rest => hoistedNames term ++ hoistedNamesFields rest

end

mutual

/-- Tells whether the binders of a term bind names of their own: whether no binding binds a name of
a scope, a parameter, a name that a binder around it binds, or a name that a binding of a term
before it in the same block binds, and no function binds a name twice, so that no block declares a
constant twice and no term reads a constant before its block declares it. A parameter of a function
may take the name of a variable around it, which it shadows, and so may a constant of a branch of a
choice, as each branch is a block of its own. -/
def ownNames (scope : List String) : Core.Term → Bool
  | .array terms | .global _ terms => ownNamesAll scope terms
  | .primitive primitive terms =>
    if primitive = .booleanCond then ownNamesEach scope terms else ownNamesAll scope terms
  | .element term _ | .field term _ | .morphism term | .functorMap _ term => ownNames scope term
  | .pair _ first second | .applyMorphism first second =>
    ownNames scope first && ownNames (hoistedNames first ++ scope) second
  | .call function arguments =>
    ownNames scope function && ownNamesAll (hoistedNames function ++ scope) arguments
  | .lambda binders body _ =>
    let bound := binders.flatMap fun binder ↦ binder.pattern.names
    decide bound.Nodup && ownNames (bound ++ scope) body
  | .bind name value body =>
    let after := hoistedNames value ++ scope
    !after.contains name && ownNames scope value && ownNames (name :: after) body
  | .construct _ _ fields => ownNamesFields scope fields
  | .bound _ | .sample _ | .natural _ | .number _ | .numeral .. | .character _ | .text _ | .unit =>
    true

/-- Tells whether the binders of terms bind names of their own, each apart from the names that the
terms before it bind. -/
def ownNamesAll (scope : List String) : List Core.Term → Bool
  | [] => true
  | term :: rest => ownNames scope term && ownNamesAll (hoistedNames term ++ scope) rest

/-- Tells whether the binders of terms bind names of their own, each in a block of its own. -/
def ownNamesEach (scope : List String) : List Core.Term → Bool
  | [] => true
  | term :: rest => ownNames scope term && ownNamesEach scope rest

/-- Tells whether the binders of the values of fields bind names of their own, each apart from the
names that the values before it bind. -/
def ownNamesFields (scope : List String) : List (String × Core.Term) → Bool
  | [] => true
  | (_, term) :: rest => ownNames scope term && ownNamesFields (hoistedNames term ++ scope) rest

end

/-- Gives the expression that gives what the body of an arrow function gives: the expression itself,
or the call of an arrow function without parameters whose body is the block. -/
def expressionOf : TypeScript.Body → TypeScript.Expression
  | .expression expression => expression
  | .block statements => .call (.parenthesized (.arrow [] [] .inline none (.block statements))) []

/-- Gives the statements of a block that gives what the body of an arrow function gives: the
statements of the block itself, or the return of the expression. -/
def statementsOf : TypeScript.Body → List TypeScript.Statement
  | .expression expression => [.return expression]
  | .block statements => statements

/-- Gives the statements that run statements and then those that a continuation writes at the
expression that they return, in place of every return, in either block of a choice. -/
def andThen (continuation : TypeScript.Expression → List TypeScript.Statement) :
    List TypeScript.Statement → List TypeScript.Statement
  | [] => []
  | .return expression :: _ => continuation expression
  | .ifElse condition whenTrue whenFalse :: _ =>
    [.ifElse condition (andThen continuation whenTrue) (andThen continuation whenFalse)]
  | statement :: rest => statement :: andThen continuation rest

/-- Gives the statements that run the statements of bodies in order and then those that a
continuation writes at the expressions that the bodies give. -/
def sequence : List TypeScript.Body → (List TypeScript.Expression → List TypeScript.Statement) →
    List TypeScript.Statement
  | [], continuation => continuation []
  | body :: rest, continuation =>
    andThen (fun expression ↦ sequence rest (continuation <| expression :: ·)) (statementsOf body)

/-- Gives the expressions of bodies where every body is an expression. -/
def expressionsOf : List TypeScript.Body → Option (List TypeScript.Expression)
  | [] => some []
  | .expression expression :: rest => (expression :: ·) <$> expressionsOf rest
  | .block _ :: _ => none

/-- Gives the body of an expression of the expressions that bodies give: the expression where every
body is an expression, and a block that runs the statements of the bodies before it otherwise. -/
def combine (bodies : List TypeScript.Body)
    (expression : List TypeScript.Expression → TypeScript.Expression) : TypeScript.Body :=
  match expressionsOf bodies with
  | some expressions => .expression (expression expressions)
  | none => .block (sequence bodies fun expressions ↦ [.return (expression expressions)])

/-- Gives the block of a choice between two branches by a condition, the choice between the blocks
of the branches after the statements of the condition, so that the statements of a branch run only
where the condition chooses it. -/
def choose (condition whenTrue whenFalse : TypeScript.Body) : TypeScript.Body :=
  .block (andThen
    (fun condition ↦ [.ifElse condition (statementsOf whenTrue) (statementsOf whenFalse)])
    (statementsOf condition))

/-- Tells whether the arguments of a call are the one value of the type of one value alone, which
the call writes as no arguments, as the function takes no parameters. -/
def unitAlone : List Core.Term → Bool
  | [.unit] => true
  | _ => false

/-- Gives the body that the rule of Effect writes for a primitive at the expressions of its
arguments, or refuses where the rule names an argument that the application does not give. -/
def ruleBodyOf (primitive : Core.Primitive) (arguments : List TypeScript.Expression) :
    Except Refusal TypeScript.Body :=
  match rule primitive with
  | .implemented template _ =>
    match template.instantiate arguments with
    | .ok expression => return .expression expression
    | .error .unsupportedLoop => throw (.unsupportedLoop primitive.word)
    | .error .missingArgument => throw (.templateArity primitive.word)
  | .unavailable _ => throw (.templateArity primitive.word)

/-- Gives the body that the rule of Effect writes for a primitive at the bodies of its arguments, or
refuses where the rule names an argument that the application does not give. Where an argument is a
block, a choice, a conjunction, and a disjunction choose between blocks, as their rules choose
between their arguments, an argument that the rule defers inside a thunk stays inside the call of a
function of its own, and every other block hoists before the application. -/
def appliedOf (primitive : Core.Primitive) (arguments : List TypeScript.Body) :
    Except Refusal TypeScript.Body :=
  match expressionsOf arguments, primitive, arguments with
  | some expressions, _, _ => ruleBodyOf primitive expressions
  | none, .booleanCond, [condition, whenTrue, whenFalse] =>
    pure (choose condition whenTrue whenFalse)
  | none, .booleanAnd, [left, right] =>
    pure (choose left right (.expression (.literal (.boolean false))))
  | none, .booleanOr, [left, right] =>
    pure (choose left (.expression (.literal (.boolean true))) right)
  | none, _, _ =>
    match rule primitive with
    | .unavailable _ => throw (.templateArity primitive.word)
    | .implemented (.kernel _) _ => ruleBodyOf primitive (arguments.map expressionOf)
    | .implemented template _ =>
      if arguments.length < template.arity then throw (.templateArity primitive.word) else
      -- An argument inside a thunk evaluates only when the thunk runs, so its block stays deferred,
      -- while eager arguments hoist their statements before the application.
      let deferred := template.argumentIndices true
      let staged := arguments.mapIdx fun index body ↦
        if deferred.contains index then .expression (expressionOf body) else body
      pure (combine staged fun expressions ↦ match template.instantiate expressions with
        | .ok expression => expression
        | .error _ => .literal .undefined)

end Translator.Effect

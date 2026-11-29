/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Translation
public import Translator.Refusal
public import Translator.Target.TypeScript.Syntax

/-!
# Target

The module defines the rule by which a target implements a primitive of the translator: a template
of the expression that an application of the primitive takes, built from the syntax of the target
with a hole for every argument, and the trust that the rule earns, an erasure, a structural
correspondence, or an assumption with the statement that it assumes, or the reason why the target
does not implement the primitive. The module defines as well the audit of the rules of a target,
which refuses every rule that assumes a statement no vector checks.

## Implementation Notes

A template is data rather than a function, so the audit and the checks read a rule as it stands.

A structural rule maps a constructor of Lean to a constructor of the target that holds the same
values, such as `Option.some` to `Option.some`, so it holds by the form of the two alone, while an
assumption, such as that `Rational.sum` adds two rational numbers, holds only where a vector checks
it against the value that the kernel of Lean computes.

A template may name an argument more than once, as a condition does, which a target evaluates
anew each time, as every argument is a value without effects.

A template binds no name of its own around an argument, so no argument meets a name that the
template binds. A function of two parameters that a target takes where Lean takes a function that
gives a function is the argument with its two arrows merged, which binds the names that the theory
writes, and an adapter that a template holds as it stands is closed, which the audit checks.
-/

public section

namespace Translator.Target

/-- The template of an expression of a target, with a hole for every argument of the application
of a primitive. -/
inductive Template where
  /-- The argument at an index. -/
  | argument (index : Nat)
  /-- A name that a file takes from a module it imports. -/
  | symbol (symbol : TypeScript.Symbol)
  /-- A literal. -/
  | literal (literal : TypeScript.Literal)
  /-- A call of a function. -/
  | call (callee : Template) (arguments : List Template)
  /-- An array by its elements. -/
  | array (elements : List Template)
  /-- The argument at an index, a function that gives a function, as one function of both
  parameters. -/
  | uncurried (index : Nat)
  /-- An expression of the target that names no argument and no variable but its own. -/
  | closed (expression : TypeScript.Expression)
  /-- An operator applied to two operands. -/
  | binary (operator : TypeScript.BinaryOperator) (left right : Template)
  /-- The value of one of two templates by a condition. -/
  | conditional (condition whenTrue whenFalse : Template)
  /-- The negation of a boolean. -/
  | not (operand : Template)
  /-- A call of a method of an object by its name. -/
  | method (object : Template) (name : String) (arguments : List Template)
  deriving Repr, BEq

/-- The trust that a rule of a target earns. -/
inductive Trust where
  /-- The rule erases a part of Lean that the target has no counterpart of. -/
  | erasure
  /-- The rule maps a constructor of Lean to a constructor of the target of the same values. -/
  | structural
  /-- The rule assumes a statement of the target, which a vector checks. -/
  | assumption (statement : String)
  deriving Repr, BEq

/-- The rule by which a target implements a primitive. -/
inductive Rule where
  /-- The template of the expression of an application and the trust that the rule earns. -/
  | implemented (template : Template) (trust : Trust)
  /-- The reason why the target does not implement the primitive. -/
  | unavailable (reason : String)
  deriving Repr, BEq

/-- Gives the expression that a template takes at the expressions of the arguments of the
application of a primitive, or refuses where it names an argument that the application does not
give or takes for a function that gives a function an argument that is no such function. -/
def Template.instantiate (primitive : String) (arguments : List TypeScript.Expression) :
    Template → Except Refusal TypeScript.Expression
  | .argument index => match arguments[index]? with
    | some expression => pure expression
    | none => throw (.templateArity primitive)
  | .symbol name => pure (.symbol name)
  | .literal value => pure (.literal value)
  | .call callee templates => do
    return .call (← Template.instantiate primitive arguments callee) (← instantiateAll templates)
  | .array templates => .array <$> instantiateAll templates
  | .uncurried index => match arguments[index]? with
    | some (.arrow [] [first] _ none (.expression (.arrow [] [second] _ none body))) =>
      pure (.arrow [] [first, second] .inline none body)
    | some _ => throw (.uncurriedArgument primitive index)
    | none => throw (.templateArity primitive)
  | .closed expression => pure expression
  | .binary operator left right => do
    return .binary operator (← Template.instantiate primitive arguments left)
      (← Template.instantiate primitive arguments right)
  | .conditional condition whenTrue whenFalse => do
    return .conditional (← Template.instantiate primitive arguments condition)
      (← Template.instantiate primitive arguments whenTrue)
      (← Template.instantiate primitive arguments whenFalse)
  | .not operand => .not <$> Template.instantiate primitive arguments operand
  | .method object name templates => do
    return .call (.member (← Template.instantiate primitive arguments object) name)
      (← instantiateAll templates)
where
  /-- Gives the expressions that the templates take, in order. -/
  instantiateAll : List Template → Except Refusal (List TypeScript.Expression)
    | [] => pure []
    | template :: rest => do
      return (← Template.instantiate primitive arguments template) :: (← instantiateAll rest)

/-- Gives the names that a pattern of a parameter binds, within the depth that the fuel allows. -/
def bindingNamesOf : Nat → TypeScript.Binding → List String
  | 0, _ => []
  | fuel + 1, binding =>
    match binding with
    | .identifier name => [name]
    | .object properties => properties.flatMap fun (_, binding) ↦ bindingNamesOf fuel binding
    | .array elements => elements.flatMap (bindingNamesOf fuel)

/-- Tells whether an expression names no variable but those that it binds itself or that are bound
around it, and tells so of no expression whose depth exceeds the fuel or whose arrow function takes
a block, which the check does not read. -/
def isClosed (bound : List String) : Nat → TypeScript.Expression → Bool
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
    | .object properties => properties.all fun | .mk _ _ value => isClosed bound fuel value
    | .array elements => elements.all (isClosed bound fuel)

/-- Gives the expressions that a template holds as they stand, the expressions that name no
argument. -/
def Template.closedOf : Template → List TypeScript.Expression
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

/-- Gives the reason why the target does not implement a primitive, where it does not. -/
def unavailableOf (rule : Falkara.Translation.Primitive → Rule)
    (primitive : Falkara.Translation.Primitive) : Option String :=
  match rule primitive with
  | .unavailable reason => some reason
  | .implemented .. => none

/-- Gives a refusal for every rule of a target that assumes a statement of its primitive where no
vector checks the primitive, and for every rule whose template holds an expression that names a
variable it does not bind, given the rule of the target and whether a primitive has a vector. -/
def audit (rule : Falkara.Translation.Primitive → Rule)
    (verified : Falkara.Translation.Primitive → Bool) : List Refusal :=
  Falkara.Translation.Primitive.all.flatMap fun primitive ↦
    match rule primitive with
    | .implemented template trust =>
      let unverified := match trust with
        | .assumption statement =>
          if verified primitive then [] else [Refusal.unverifiedRule primitive.word statement]
        | _ => []
      -- An expression of a template is closed within the depth of a small expression.
      let open_ := (template.closedOf.filter fun expression ↦ !isClosed [] 64 expression).map
        fun _ ↦ Refusal.openTemplate primitive.word
      unverified ++ open_
    | .unavailable _ => []

end Translator.Target

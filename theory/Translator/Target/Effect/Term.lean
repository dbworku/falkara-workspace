/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Translator.Refusal
public import Translator.Target.Effect.Declaration
public import TypeScript.Name

import Binding.Effect.Rules
import Translator.Path

/-!
# Term

The module defines the expressions of TypeScript that the terms of the core take in a test of
Effect: a variable by its name, or by the expression that reads it from the data of the test where
the test draws it, the data by their name, the natural number of a rational literal as an integer of
arbitrary size, a natural number as a number, a character and a string as a string, a list as an
array, an element of a tuple by its index, a field by its name, a pair as a tuple or a record, the
application of a function as a call, without arguments where it applies the function to the one
value of the type of one value alone, a function of one parameter as an arrow function, whose
parameter takes a pair apart as an array or an object and annotates its type where the core gives
one, a value bound to a name as a constant of a block that returns the body, a structure by the
constructor of its module, or by the primitive constructor of its module where it is bundled and
the term is the body of a function of its module, a function of the theory by its name in its
module, and a primitive by the rule of Effect.

## Implementation Notes

A test imports every module of the package that it names as a namespace after the last word of the
module of the theory, such as {lit}`Point.make`, as a value, as a test calls the module.

A parameter of a function shadows a variable of the same name, so it reads as itself in the body,
and so does every name that a pattern or a constant binds.

A function whose body binds a value takes the block of the constants and the return of the body as
its body, and a binding anywhere else is the call of a function of no parameters with that block,
as an expression of TypeScript binds no constant. A choice of which a branch binds a value is the
choice between the blocks of its branches, {lit}`if (condition) { … } else { … }`, which a body
holds as it is, rather than a condition between two such calls. A function that gives an object
takes it between parentheses, which TypeScript would read as a block otherwise.

The type of a parameter names every declaration of the theory after the namespace of its module,
as a term with the type of a parameter is written outside every module of the theory.

A pair without names of fields is a read-only tuple, {lit}`[x, y] as const`, as every product of
the theory is one, and TypeScript reads an array that nothing types as an array of the union of its
elements, as where a function that gives a pair is the step of {lit}`Stream.unfold`.

The body of a function lies in the module of its declaration. A bundled structure is the call of
the primitive constructor of its module there, as its constructor builds it at the identity monad
alone, while the primitive constructor builds it at the monad that its place expects, which
TypeScript infers from the type of the place, and every other structure takes the constructor of
the module of its declaration. A
function of the theory is called in the module of its declaration, and a term at the monad of
Effect calls a function in a monad at the monad of Effect, where the module writes it there, as the
function at the same monad is the one that its definition applies.

The one value of the type of one value is no parameter of a function, and a pattern refuses it as
a component of a pair, which no reading of the theory gives. The value is the literal
{lit}`undefined`, and a function or a binding still refuses the name.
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
  /-- The module of the theory whose module the term is the body of a function of, where it is
  one. -/
  module : Option Lean.Name := none
  /-- The bundled structures of the theory, which the term builds by their primitive constructor in
  a module. -/
  bundles : List Core.Reference := []
  /-- The functions that the modules of the package declare, by their module and their name, among
  which a term at the monad of Effect finds a function at the monad of Effect. -/
  functions : List (Lean.Name × String) := []
  /-- The monad that the function whose body the term is is written at, where it is written at
  one, at which the body calls every function in a monad. -/
  monad : Option Core.FunctionMonad := none

/-- Gives the context of the lowering of the body of a function of the module that a context
writes, with the bundled structures, the functions, and the monad that the body knows. -/
abbrev Context.termContext (context : Context) (bundles : List Core.Reference := [])
    (functions : List (Lean.Name × String) := []) (monad : Option Core.FunctionMonad := none) :
    TermContext :=
  { theory := context.theory, readers := [], module := some context.mainModule, bundles, functions,
    monad }

/-- Gives the symbol of a member of the module of the package that holds a declaration, which a
test imports as a namespace after the last word of the module of the theory. -/
def packageOf (theory : Lean.Name) (reference : Core.Reference) (member : String) :
    TypeScript.Symbol :=
  .package (match reference.module with
      | .str _ last => last
      | _ => "")
    (pathOf theory reference.module) member

/-- Gives the expression of a member of the module that holds a declaration, in a test or in a
module of the package. -/
def memberOf (context : TermContext) (reference : Core.Reference) (member : String) :
    TypeScript.Expression :=
  match context.module with
  | none => .symbol (packageOf context.theory reference member)
  | some module => theoryMemberOf context.theory module reference member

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

mutual

/-- Tells whether the binders of a term bind names of their own: whether no binding binds a name of
a scope, a parameter, or a name that a binder around it binds, and no function binds a name twice,
so that no block declares a constant twice and no term reads a constant before its block declares
it. A parameter of a function may take the name of a variable around it, which it shadows. -/
def ownNames (scope : List String) : Core.Term → Bool
  | .array terms | .global _ terms | .primitive _ terms => ownNamesAll scope terms
  | .element term _ | .field term _ | .morphism term | .functorMap _ term => ownNames scope term
  | .pair _ first second | .applyMorphism first second =>
    ownNames scope first && ownNames scope second
  | .call function arguments => ownNames scope function && ownNamesAll scope arguments
  | .lambda binders body _ =>
    let bound := binders.flatMap fun binder ↦ boundOf binder.pattern
    decide bound.Nodup && ownNames (bound ++ scope) body
  | .bind name value body =>
    !scope.contains name && ownNames scope value && ownNames (name :: scope) body
  | .construct _ _ fields => ownNamesFields scope fields
  | .bound _ | .sample _ | .natural _ | .number _ | .numeral .. | .character _ | .text _ | .unit =>
    true

/-- Tells whether the binders of terms bind names of their own. -/
def ownNamesAll (scope : List String) : List Core.Term → Bool
  | [] => true
  | term :: rest => ownNames scope term && ownNamesAll scope rest

/-- Tells whether the binders of the values of fields bind names of their own. -/
def ownNamesFields (scope : List String) : List (String × Core.Term) → Bool
  | [] => true
  | (_, term) :: rest => ownNames scope term && ownNamesFields scope rest

end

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
    | .error .missingArgument => throw (.templateArity primitive.word)
  | .unavailable _ => throw (.templateArity primitive.word)

mutual

/-- Tells whether TypeScript types a value of a type as the literal it is written as, rather than
as the type, where a tuple of constants holds it: a boolean, a natural number, a string, a
character, or a product of which a field is one, as {lit}`[value, true] as const` gives the type
{lit}`readonly [boolean, true]`. -/
def literalTyped : Core.TypeTerm → Bool
  | .boolean | .natural | .string | .character => true
  | .product _ fields => literalTypedFields fields
  | _ => false

/-- Tells whether TypeScript types a value of a field of fields as the literal it is written as. -/
def literalTypedFields : List Core.NamedType → Bool
  | [] => false
  | .mk _ type :: rest => literalTyped type || literalTypedFields rest

end

/-- Gives the parameters of TypeScript that the binders of a positional function take, or refuses
where a binder binds a forbidden name or takes the one value of the type of one value. -/
def lowerBinders (typeContext : Context) :
    List Core.Binder → Except Refusal (List TypeScript.Parameter)
  | [] => pure []
  | binder :: rest =>
    if (boundOf binder.pattern).any TypeScript.isForbiddenBinder then throw .forbiddenBinder else do
    let binding ← bindingOf binder.pattern
    let parameter := TypeScript.Parameter.mk binding (binder.type.map (lowerType typeContext))
    return parameter :: (← lowerBinders typeContext rest)

mutual

/-- Gives the body of an arrow function that a term takes, a block where the term binds a value and
an expression otherwise, or refuses where the rule of a primitive names an argument that the
application does not give, a pattern takes the one value of the type of one value as a component,
or a function or a binding binds the name {lit}`undefined`. -/
def lowerBody (context : TermContext) : Core.Term → Except Refusal TypeScript.Body
  | .bound name => pure (.expression ((context.readers.lookup name).getD (.identifier name)))
  | .sample name => pure (.expression (.identifier name))
  | .natural value => pure (.expression (.literal (.bigInt value)))
  | .number value => pure (.expression (.literal (.number value)))
  -- A numeral of an integer of fixed size is its remainder by the size, as Lean reads it.
  | .numeral .uint8 value _ => pure (.expression (.literal (.number (value % 2 ^ 8))))
  | .numeral .uint32 value _ => pure (.expression (.literal (.number (value % 2 ^ 32))))
  | .numeral _ mantissa exponent => pure (.expression (.numeral mantissa exponent))
  | .character value => pure (.expression (.literal (.string (String.singleton value))))
  | .text value => pure (.expression (.literal (.string value)))
  -- The one value of `void`.
  | .unit => pure (.expression (.literal .undefined))
  | .array elements => return .expression (.array (← lowerTerms context elements))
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
  | .applyMorphism function argument =>
    return .expression (.call (expressionOf (← lowerBody context function))
      [expressionOf (← lowerBody context argument)])
  | .call function arguments =>
    return .expression (.call (expressionOf (← lowerBody context function))
      (← if unitAlone arguments then pure [] else lowerTerms context arguments))
  -- The one value of the type of one value is the name `undefined`, which a binder of that name
  -- would capture.
  | .lambda binders body result => do
    let typeContext : Context :=
      { theory := context.theory, mainModule := Lean.Name.anonymous, channels := false }
    let parameters ← match binders with
      | [⟨.unit, _⟩] => pure []
      | binders => lowerBinders typeContext binders
    -- Every name that a binder binds shadows a variable of the same name.
    let bound := binders.flatMap fun binder ↦ boundOf binder.pattern
    let body ← lowerBody { context with readers := context.readers.filter (!bound.contains ·.1) }
      body
    -- The type of the value is written only where TypeScript would infer the literal in its place,
    -- a tuple of constants, as it widens a literal that a function gives alone.
    return .expression (.arrow [] parameters .inline
      ((result.filter fun type ↦ type matches .product .. && literalTyped type).map
        (lowerType typeContext)) body)
  | .bind name value body =>
    if TypeScript.isForbiddenBinder name then throw .forbiddenBinder else do
    -- The name shadows a variable of the same name.
    let rest ← lowerBody { context with readers := context.readers.filter (·.1 != name) } body
    return .block (.constant none false name none (expressionOf (← lowerBody context value)) ::
      statementsOf rest)
  | .construct reference _ fields => do
    let object := TypeScript.Expression.object (← lowerFields context fields)
    let constructor := match context.module with
      -- A test builds a kind of system at the monad of Effect by its constructor there.
      | none =>
        if context.monad matches some (.computation ..) && context.bundles.contains reference then
          s!"{constructorNameOf reference}Effect"
        else constructorNameOf reference
      -- A module builds a bundled structure by its primitive constructor.
      | some _ =>
        if context.bundles.contains reference then primitiveNameOf reference
        else constructorNameOf reference
    return .expression (.call (memberOf context reference constructor) [object])
  | .global reference arguments => do
    -- A term at the monad of Effect calls a function in a monad at the monad of Effect, where the
    -- function is written there, and the function itself otherwise.
    let effectName := valueNameOf (functionReferenceOf context.monad reference)
    let name := if context.functions.contains (reference.module, effectName) then effectName
      else valueNameOf reference
    let target := memberOf context reference name
    if unitAlone arguments then return .expression (.call target [])
    let arguments ← lowerTerms context arguments
    -- A value of the theory is the constant itself, which takes no arguments.
    return .expression (if arguments.isEmpty then target else .call target arguments)
  -- A choice of which a branch binds a value chooses between two blocks, as a body holds them,
  -- rather than between two calls of functions of no parameters.
  | .primitive .booleanCond [condition, whenTrue, whenFalse] => do
    let condition := expressionOf (← lowerBody context condition)
    let whenTrue ← lowerBody context whenTrue
    let whenFalse ← lowerBody context whenFalse
    match whenTrue, whenFalse with
    | .expression whenTrue, .expression whenFalse =>
      ruleBodyOf .booleanCond [condition, whenTrue, whenFalse]
    | _, _ => return .block [.ifElse condition (statementsOf whenTrue) (statementsOf whenFalse)]
  | .primitive primitive arguments => do
    ruleBodyOf primitive (← lowerTerms context arguments)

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
names an argument that the application does not give, a pattern takes the one value of the type of
one value as a component, or a function or a binding binds the name {lit}`undefined`. -/
def lowerTerm (context : TermContext) (term : Core.Term) :
    Except Refusal TypeScript.Expression :=
  return expressionOf (← lowerBody context term)

end Translator.Effect

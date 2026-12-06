/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import TypeScript.Syntax

/-!
# JavaScript

The module defines the values that the expressions of the TypeScript that the translator writes
take when JavaScript runs them, the environment of the names that an expression reads, the host,
which gives every value that the model does not make itself, the binding of the parameters of a
function to its arguments, and the evaluation of an expression, of the body of a function, of the
call of a function, and of a declaration of a module, as a relation between an environment, an
expression, and its value.

## Implementation Notes

The model is an assumption: that JavaScript evaluates every expression of the fragment to the value
that the relation gives it, wherever the relation gives it one. It is the evaluation of JavaScript
read off its specification for the fifteen expressions of the syntax, the four statements that a
body of a function holds, a constant, a return, a return where a condition holds, and a choice of
two blocks by a condition, and the two
declarations of a module that give a value, a constant and a function, and nothing else, so the
types and the parentheses of TypeScript leave the value as it is, and the relation gives no value
where JavaScript would throw. The relation gives fewer values than JavaScript in places, which keeps
it an underestimate: a property that a literal object lacks, a pattern of an array that takes apart
a value of the host, an operator of comparison at two values of different kinds but for the strict
equality of {lit}`undefined` and a value of the host, a condition that is no boolean, and a constant
that a function reads before its block binds it, have no value in the model.

The literal {lit}`undefined` is the value {lit}`undefined`, as the global object of JavaScript holds
the name as a property that no program changes, the translator refuses a function and a binding of
the name, and no module of the theory declares a value of the name. A value of the host is never
{lit}`undefined`, which the model holds as a value of its own, so the two are not strictly equal.

A declaration of a module gives its name the value of the expression of a constant, or the closure
of the parameters and the statements of a function over the environment of the module, as an arrow
function is, since the translator writes neither {lit}`this` nor {lit}`arguments` in a function but
in one whose first parameter declares the type of {lit}`this`, which TypeScript erases, such as the
method {lit}`pipe` of a root, which has no value in the model. The environment of the module is the
one the model is given, so a function that reads its own name reads what the environment binds it
to.

A value that the model does not make itself, such as a rational number of Effect or a function of a
module, is a value of the host, and the host gives the value of every name that a file imports, the
call of every function that is no arrow function of the model, and every property of a value that
is no literal object. So the model holds nothing of Effect, and every statement about Effect lies
in the assumptions of the rules.

A number of the model is a natural number and a string a string of Lean, a list of code points, as
JavaScript holds a natural number exactly below $`2^{53}` and every string that Lean holds as a
string of the same code points, so the model covers the programs whose numbers stay below $`2^{53}`.
The sum, the difference, and the product of two numbers have a value only where both numbers and
the exact result lie below $`2^{53}`, and the difference only where the subtrahend is at most the
minuend, as JavaScript computes them exactly there and rounds or gives a negative number elsewhere.
The order of two strings is that of their code units of UTF-16, as JavaScript compares them, which
differs from the order of their code points.

An arrow function that binds a name twice is an error of syntax in JavaScript, which the type check
of the files that the translator writes refuses before any program runs, so the model binds the
name to the later value, as a function of one parameter that gives a function of another does.

A literal object holds its properties last first, so the property of a name that it holds twice is
the later one, as in JavaScript. A computed property takes the string that its key evaluates to as
its name, as JavaScript does, and has no value in the model where its key evaluates to any other
value, which JavaScript converts to a string or takes as a symbol, which the model does not hold.
The model reads a property named {lit}`__proto__` as a property, where JavaScript sets the prototype
of the object, so it covers the objects whose properties take other names.
-/

@[expose] public section

namespace Translator.JavaScript

open TypeScript

/-- A value of JavaScript. -/
inductive Value where
  /-- The value {lit}`undefined`. -/
  | undefined
  /-- A boolean. -/
  | boolean (value : Bool)
  /-- A number, a natural number. -/
  | number (value : ℕ)
  /-- An integer of arbitrary size. -/
  | bigInt (value : ℤ)
  /-- A string by its code points. -/
  | string (value : String)
  /-- An array by its elements. -/
  | array (elements : List Value)
  /-- A literal object by its properties, the last first. -/
  | object (properties : List (String × Value))
  /-- An arrow function by the environment it closes over, its parameters, and its body. -/
  | closure (environment : List (String × Value)) (parameters : List Parameter) (body : Body)
  /-- A value that the host makes, which the model does not look into. -/
  | host (identity : ℕ)

/-- An environment, the value of every name in scope, the name bound last first. -/
abbrev Environment := List (String × Value)

/-- The host, which gives every value that the model does not make itself. -/
structure Host where
  /-- The value of every name that a file imports. -/
  symbol : Symbol → Value
  /-- The value that the call of a function that is no arrow function of the model gives, with the
  value of {lit}`this` and the arguments. -/
  call : Value → Value → List Value → Value → Prop
  /-- The value of a property of a value that is no literal object. -/
  member : Value → String → Value → Prop

/-- Tells whether a value holds a property of a name of a value: a literal object the value of its
property, and the host every other value. -/
def Host.Property (host : Host) : Value → String → Value → Prop
  | .object properties, name, value => properties.lookup name = some value
  | .array values, "length", value => value = .number values.length
  | other, name, value => host.member other name value

/-- Gives the value of a literal. -/
def Value.ofLiteral : Literal → Value
  | .string value | .template value => .string value
  | .number value => .number value
  | .bigInt value => .bigInt value
  | .boolean value => .boolean value
  | .undefined => .undefined

/-- Gives the code units of UTF-16 of a string, one for a code point below $`2^{16}` and the two of
its surrogate pair for every other. -/
def codeUnitsOf (string : String) : List ℕ :=
  string.toList.flatMap fun character ↦
    if character.toNat < 0x10000 then [character.toNat]
    else [0xD800 + (character.toNat - 0x10000) / 0x400,
      0xDC00 + (character.toNat - 0x10000) % 0x400]

/-- Gives whether two values of one primitive kind are strictly equal, false for {lit}`undefined`
and a value of the host, or none for two other values of different kinds or for a value that is no
primitive. -/
def strictlyEqual? : Value → Value → Option Bool
  | .undefined, .undefined => some true
  | .boolean left, .boolean right => some (left == right)
  | .number left, .number right => some (left == right)
  | .bigInt left, .bigInt right => some (left == right)
  | .string left, .string right => some (left == right)
  | .undefined, .host _ | .host _, .undefined => some false
  | _, _ => none

/-- Gives the boolean that an operator of comparison gives at two values, or none where the model
gives it none: the order and the strict order of two numbers, the order of two strings by their
code units, and the strict
equality and inequality of two values of one primitive kind and of {lit}`undefined` and a value of
the host. -/
def compare? : BinaryOperator → Value → Value → Option Bool
  | .lessEqual, .number left, .number right => some (decide (left ≤ right))
  | .lessThan, .number left, .number right => some (decide (left < right))
  | .lessEqual, .string left, .string right => some (decide (codeUnitsOf left ≤ codeUnitsOf right))
  | .strictEquals, left, right => strictlyEqual? left right
  | .strictNotEquals, left, right => (strictlyEqual? left right).map (!·)
  | _, _, _ => none

/-- Gives the exact number that an arithmetic operator gives at two numbers, or none where the
exact number is no natural number or the operator is no arithmetic operator: the sum, the
difference where the subtrahend is at most the minuend, and the product. -/
def arithmetic? : BinaryOperator → ℕ → ℕ → Option ℕ
  | .add, left, right => some (left + right)
  | .subtract, left, right => if right ≤ left then some (left - right) else none
  | .multiply, left, right => some (left * right)
  | _, _, _ => none

mutual

/-- Gives the names that a pattern binds a value to, the name bound last first, or none where the
value does not fit the pattern: a name the whole value, a pattern of an array the elements of an
array in order, {lit}`undefined` past its end, and a pattern of an object the properties of a
literal object. -/
def bind? : Binding → Value → Option Environment
  | .identifier name, value => some [(name, value)]
  | .array elements, .array values => bindElements? elements values
  | .object properties, .object values => bindProperties? properties values
  | _, _ => none

/-- Gives the names that the patterns of the elements of an array bind its elements to, the name
bound last first. -/
def bindElements? : List Binding → List Value → Option Environment
  | [], _ => some []
  | binding :: rest, values => do
    let first ← bind? binding (values.headD .undefined)
    return (← bindElements? rest values.tail) ++ first

/-- Gives the names that the patterns of the properties of an object bind its properties to, the
name bound last first. -/
def bindProperties? : List (String × Binding) → List (String × Value) → Option Environment
  | [], _ => some []
  | (name, binding) :: rest, values => do
    let first ← bind? binding (← values.lookup name)
    return (← bindProperties? rest values) ++ first

end

/-- Gives the names that the parameters of a function bind its arguments to, in order, the name
bound last first, {lit}`undefined` for a parameter past the last argument, and nothing for an
argument past the last parameter. -/
def bindParameters? : List Parameter → List Value → Option Environment
  | [], _ => some []
  | .mk (.rest name) _ :: [], values => some [(name, .array values)]
  | .mk binding _ :: rest, values => do
    let first ← bind? binding (values.headD .undefined)
    return (← bindParameters? rest values.tail) ++ first

/-- Consuming a non-rest parameter whose pattern binds the leading argument reduces
{name}`bindParameters?` to binding the remaining parameters. -/
theorem bindParameters?_cons_of_bind? {binding : Binding} {type : Option TypeExpression}
    {rest : List Parameter} {argument : Value} {trailing : List Value} {bound : Environment}
    (h : bind? binding argument = some bound) :
    bindParameters? (.mk binding type :: rest) (argument :: trailing) =
      (bindParameters? rest trailing).map (· ++ bound) := by
  cases binding with
  | rest _ => simp [bind?] at h
  | identifier _ | object _ | array _ =>
    simp only [bindParameters?, List.headD_cons, List.tail_cons, h, bind, Option.bind_some, pure]
    cases bindParameters? rest trailing <;> rfl

/-- Gives the names that the constant declarations of statements bind in their block. -/
def declaredNames : List Statement → List String
  | [] => []
  | .constant _ false name _ _ :: rest => name :: declaredNames rest
  | _ :: rest => declaredNames rest

/-- Removes every binding of a name in a temporal dead zone from an environment, so that reading
any such name gets stuck until its constant initializes. -/
def mask (blocked : List String) (environment : Environment) : Environment :=
  environment.filter fun entry ↦ !blocked.contains entry.1

mutual

/-- The value that an expression evaluates to in an environment. -/
inductive Evaluates (host : Host) : Environment → Expression → Value → Prop
  /-- A name the value that the environment binds it to. -/
  | identifier {environment : Environment} {name : String} {value : Value} :
    environment.lookup name = some value → Evaluates host environment (.identifier name) value
  /-- A name that a file imports the value that the host gives it. -/
  | symbol {environment : Environment} {symbol : Symbol} :
    Evaluates host environment (.symbol symbol) (host.symbol symbol)
  /-- A literal its value. -/
  | literal {environment : Environment} {literal : Literal} :
    Evaluates host environment (.literal literal) (.ofLiteral literal)
  /-- A property of a value. -/
  | member {environment : Environment} {object : Expression} {name : String}
    {whole value : Value} :
    Evaluates host environment object whole → host.Property whole name value →
    Evaluates host environment (.member object name) value
  /-- An element of an array by its index, {lit}`undefined` past its end. -/
  | element {environment : Environment} {object index : Expression} {values : List Value}
    {position : ℕ} :
    Evaluates host environment object (.array values) →
    Evaluates host environment index (.number position) →
    Evaluates host environment (.element object index) (values.getD position .undefined)
  /-- The call of a function that is no property, with {lit}`undefined` as {lit}`this`. -/
  | call {environment : Environment} {callee : Expression} {arguments : List Expression}
    {function result : Value} {values : List Value} :
    (∀ object name, callee ≠ .member object name) → (∀ inner, callee ≠ .parenthesized inner) →
    Evaluates host environment callee function → EvaluatesAll host environment arguments values →
    Calls host function .undefined values result →
    Evaluates host environment (.call callee arguments) result
  /-- The call of a property of a value, with the value as {lit}`this`. -/
  | method {environment : Environment} {object : Expression} {name : String}
    {arguments : List Expression} {whole function result : Value} {values : List Value} :
    Evaluates host environment object whole → host.Property whole name function →
    EvaluatesAll host environment arguments values → Calls host function whole values result →
    Evaluates host environment (.call (.member object name) arguments) result
  /-- The call of a function between parentheses, as the call of the function. -/
  | callParenthesized {environment : Environment} {callee : Expression}
    {arguments : List Expression} {result : Value} :
    Evaluates host environment (.call callee arguments) result →
    Evaluates host environment (.call (.parenthesized callee) arguments) result
  /-- A generic function at type arguments the function. -/
  | instantiation {environment : Environment} {expression : Expression}
    {types : List TypeExpression} {value : Value} :
    Evaluates host environment expression value →
    Evaluates host environment (.instantiation expression types) value
  /-- An arrow function the closure over the environment. -/
  | arrow {environment : Environment} {typeParameters : List TypeParameter}
    {parameters : List Parameter} {layout : Layout} {result : Option TypeExpression}
    {body : Body} :
    Evaluates host environment (.arrow typeParameters parameters layout result body)
      (.closure environment parameters body)
  /-- An object the literal object of its properties, the last first. -/
  | object {environment : Environment} {properties : List Property}
    {values : List (String × Value)} :
    EvaluatesProperties host environment properties values →
    Evaluates host environment (.object properties) (.object values.reverse)
  /-- An array the array of its elements. -/
  | array {environment : Environment} {elements : List Expression} {values : List Value} :
    EvaluatesAll host environment elements values →
    Evaluates host environment (.array elements) (.array values)
  /-- The negation of a boolean. -/
  | not {environment : Environment} {operand : Expression} {value : Bool} :
    Evaluates host environment operand (.boolean value) →
    Evaluates host environment (.not operand) (.boolean !value)
  /-- An expression between parentheses its value. -/
  | parenthesized {environment : Environment} {expression : Expression} {value : Value} :
    Evaluates host environment expression value →
    Evaluates host environment (.parenthesized expression) value
  /-- An expression whose arrays TypeScript reads as tuples its value. -/
  | asConst {environment : Environment} {expression : Expression} {value : Value} :
    Evaluates host environment expression value →
    Evaluates host environment (.asConst expression) value
  /-- The conjunction of a boolean that does not hold and any operand, which it never evaluates. -/
  | andFalse {environment : Environment} {left right : Expression} :
    Evaluates host environment left (.boolean false) →
    Evaluates host environment (.binary .and left right) (.boolean false)
  /-- The conjunction of a boolean that holds and an operand, the value of the operand. -/
  | andTrue {environment : Environment} {left right : Expression} {value : Value} :
    Evaluates host environment left (.boolean true) → Evaluates host environment right value →
    Evaluates host environment (.binary .and left right) value
  /-- The disjunction of a boolean that holds and any operand, which it never evaluates. -/
  | orTrue {environment : Environment} {left right : Expression} :
    Evaluates host environment left (.boolean true) →
    Evaluates host environment (.binary .or left right) (.boolean true)
  /-- The disjunction of a boolean that does not hold and an operand, the value of the operand. -/
  | orFalse {environment : Environment} {left right : Expression} {value : Value} :
    Evaluates host environment left (.boolean false) → Evaluates host environment right value →
    Evaluates host environment (.binary .or left right) value
  /-- An operator of comparison the boolean that it gives at the values of its operands. -/
  | compare {environment : Environment} {operator : BinaryOperator} {left right : Expression}
    {leftValue rightValue : Value} {result : Bool} :
    Evaluates host environment left leftValue → Evaluates host environment right rightValue →
    compare? operator leftValue rightValue = some result →
    Evaluates host environment (.binary operator left right) (.boolean result)
  /-- An arithmetic operator the exact number that it gives at two numbers, where both numbers and
  the exact number lie below $`2^{53}`. -/
  | arithmetic {environment : Environment} {operator : BinaryOperator} {left right : Expression}
    {leftValue rightValue result : ℕ} :
    Evaluates host environment left (.number leftValue) →
    Evaluates host environment right (.number rightValue) →
    arithmetic? operator leftValue rightValue = some result →
    leftValue < 2 ^ 53 → rightValue < 2 ^ 53 → result < 2 ^ 53 →
    Evaluates host environment (.binary operator left right) (.number result)
  /-- A condition that holds the value of its first branch. -/
  | conditionalTrue {environment : Environment} {condition whenTrue whenFalse : Expression}
    {value : Value} :
    Evaluates host environment condition (.boolean true) →
    Evaluates host environment whenTrue value →
    Evaluates host environment (.conditional condition whenTrue whenFalse) value
  /-- A condition that does not hold the value of its second branch. -/
  | conditionalFalse {environment : Environment} {condition whenTrue whenFalse : Expression}
    {value : Value} :
    Evaluates host environment condition (.boolean false) →
    Evaluates host environment whenFalse value →
    Evaluates host environment (.conditional condition whenTrue whenFalse) value

/-- The values that expressions evaluate to in an environment, in order. -/
inductive EvaluatesAll (host : Host) : Environment → List Expression → List Value → Prop
  /-- No expressions no values. -/
  | nil {environment : Environment} : EvaluatesAll host environment [] []
  /-- The value of the first expression before those of the rest. -/
  | cons {environment : Environment} {expression : Expression} {rest : List Expression}
    {value : Value} {values : List Value} :
    Evaluates host environment expression value → EvaluatesAll host environment rest values →
    EvaluatesAll host environment (expression :: rest) (value :: values)

/-- The values that the properties of an object evaluate to in an environment, each by its name,
in order. -/
inductive EvaluatesProperties (host : Host) :
    Environment → List Property → List (String × Value) → Prop
  /-- No properties no values. -/
  | nil {environment : Environment} : EvaluatesProperties host environment [] []
  /-- The value of the first property before those of the rest. -/
  | cons {environment : Environment} {documentation : Option Documentation} {name : String}
    {expression : Expression} {rest : List Property} {value : Value}
    {values : List (String × Value)} :
    Evaluates host environment expression value → EvaluatesProperties host environment rest values →
    EvaluatesProperties host environment (.mk documentation name expression :: rest)
      ((name, value) :: values)
  /-- The value of a computed property, by the string that its key evaluates to, before those of
  the rest. -/
  | computed {environment : Environment} {key expression : Expression} {rest : List Property}
    {name : String} {value : Value} {values : List (String × Value)} :
    Evaluates host environment key (.string name) → Evaluates host environment expression value →
    EvaluatesProperties host environment rest values →
    EvaluatesProperties host environment (.computed key expression :: rest)
      ((name, value) :: values)

/-- The value that the call of a function gives with a value of {lit}`this` and arguments. -/
inductive Calls (host : Host) : Value → Value → List Value → Value → Prop
  /-- An arrow function its body in the environment it closes over, after the names that its
  parameters bind its arguments to, whatever the value of {lit}`this`. -/
  | closure {captured : Environment} {parameters : List Parameter} {body : Body}
    {this : Value} {arguments : List Value} {bound : Environment} {result : Value} :
    bindParameters? parameters arguments = some bound →
    EvaluatesBody host (bound ++ captured) body result →
    Calls host (.closure captured parameters body) this arguments result
  /-- Every other function the value that the host gives its call. -/
  | host {function this : Value} {arguments : List Value} {result : Value} :
    (∀ captured parameters body, function ≠ .closure captured parameters body) →
    host.call function this arguments result → Calls host function this arguments result

/-- The value that the body of an arrow function gives in an environment. -/
inductive EvaluatesBody (host : Host) : Environment → Body → Value → Prop
  /-- An expression its value. -/
  | expression {environment : Environment} {expression : Expression} {value : Value} :
    Evaluates host environment expression value →
    EvaluatesBody host environment (.expression expression) value
  /-- A block the value that its statements return. -/
  | block {environment : Environment} {statements : List Statement} {value : Value} :
    EvaluatesStatements host environment statements value →
    EvaluatesBody host environment (.block statements) value

/-- The value that statements return in an environment. Every constant declaration requires its
name to be distinct from later constant declarations in the same block and removes every
uninitialized block constant from the environment while its initializer evaluates, modeling the
temporal dead zone of ECMA-262 block-scoped constants. -/
inductive EvaluatesStatements (host : Host) : Environment → List Statement → Value → Prop
  /-- A constant binds its name to its value for the statements after it, where its name is unique
  among later constants in the block and its initializer evaluates with every uninitialized block
  constant masked out of the environment. -/
  | constant {environment : Environment} {documentation : Option Documentation} {name : String}
    {type : Option TypeExpression} {expression : Expression} {rest : List Statement}
    {value result : Value} :
    name ∉ declaredNames rest →
    Evaluates host (mask (name :: declaredNames rest) environment) expression value →
    EvaluatesStatements host ((name, value) :: environment) rest result →
    EvaluatesStatements host environment
      (.constant documentation false name type expression :: rest) result
  /-- A return returns its value. -/
  | «return» {environment : Environment} {expression : Expression} {rest : List Statement}
    {value : Value} :
    Evaluates host environment expression value →
    EvaluatesStatements host environment (.return expression :: rest) value
  /-- A return where a condition holds returns its value, evaluated with every later block constant
  masked out of the environment. -/
  | returnWhenTrue {environment : Environment} {condition expression : Expression}
    {rest : List Statement} {value : Value} :
    Evaluates host (mask (declaredNames rest) environment) condition (.boolean true) →
    Evaluates host (mask (declaredNames rest) environment) expression value →
    EvaluatesStatements host environment (.returnWhen condition expression :: rest) value
  /-- A return where a condition does not hold returns what the statements after it return, with the
  condition evaluated while every later block constant is masked out of the environment. -/
  | returnWhenFalse {environment : Environment} {condition expression : Expression}
    {rest : List Statement} {value : Value} :
    Evaluates host (mask (declaredNames rest) environment) condition (.boolean false) →
    EvaluatesStatements host environment rest value →
    EvaluatesStatements host environment (.returnWhen condition expression :: rest) value
  /-- A choice of two blocks returns what the block that its condition chooses returns, with the
  condition and the block evaluated while every later block constant is masked out of the
  environment. -/
  | ifElse {environment : Environment} {condition : Expression}
    {whenTrue whenFalse rest : List Statement} {choice : Bool} {value : Value} :
    Evaluates host (mask (declaredNames rest) environment) condition (.boolean choice) →
    EvaluatesStatements host (mask (declaredNames rest) environment)
      (cond choice whenTrue whenFalse) value →
    EvaluatesStatements host environment (.ifElse condition whenTrue whenFalse :: rest) value

end

/-- The value that a declaration of a module gives its name in the environment of the module: a
constant the value of its expression, and a function whose first parameter declares no type of
{lit}`this` the closure of its parameters and its statements over the environment. -/
inductive Declares (host : Host) (environment : Environment) : Statement → Value → Prop
  /-- A constant the value of its expression. -/
  | constant {documentation : Option Documentation} {exported : Bool} {name : String}
    {type : Option TypeExpression} {expression : Expression} {value : Value} :
    Evaluates host environment expression value →
    Declares host environment (.constant documentation exported name type expression) value
  /-- A function the closure of its parameters and its statements over the environment, where its
  first parameter declares no type of {lit}`this`. -/
  | function {documentation : Option Documentation} {exported : Bool} {name : String}
    {overloads : List Member} {typeParameters : List TypeParameter}
    {parameters : List Parameter} {optional : Bool} {result : TypeExpression}
    {statements : List Statement} :
    (∀ type rest, parameters ≠ .mk (.identifier "this") type :: rest) →
    Declares host environment
      (.function documentation exported name overloads typeParameters parameters optional result
        statements)
      (.closure environment parameters (.block statements))

end Translator.JavaScript

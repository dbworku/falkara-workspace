/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Certificate.JavaScript.Intrinsic

/-!
# JavaScript

The module defines the evaluation of an expression of the TypeScript that the translator writes, of
the body of a function, of the call of a function, and of a declaration of a module, as a relation
between an environment, an expression, and its value.

## Implementation Notes

The model is an assumption: that JavaScript evaluates every expression of the fragment to the value
that the relation gives it, wherever the relation gives it one. It is the evaluation of JavaScript
read off its specification for the fifteen expressions of the syntax, the four statements that a
body of a function holds, a constant, a return, a return where a condition holds, and a choice of
two blocks by a condition, and the two declarations of a module that give a value, a constant and a
function, and nothing else, so the types and the parentheses of TypeScript leave the value as it is,
and the relation gives no value where JavaScript would throw. The relation gives fewer values than
JavaScript in places, which keeps it an underestimate: a property that a literal object lacks, a
pattern of an array that takes apart a value of the host, an operator of comparison at two values of
different kinds but for the strict equality of {lit}`undefined` and a value of the host, a condition
that is no boolean, and a constant that a function reads before its block binds it, have no value in
the model.

A declaration of a module gives its name the value of the expression of a constant, or the closure
of the parameters and the statements of a function over the environment of the module, as an arrow
function is, since the translator writes neither {lit}`this` nor {lit}`arguments` in a function but
in one whose first parameter declares the type of {lit}`this`, which TypeScript erases, such as the
method {lit}`pipe` of a root, which has no value in the model. The environment of the module is the
one the model is given, so a function that reads its own name reads what the environment binds it
to.
-/

@[expose] public section

namespace Translator.JavaScript

open TypeScript

mutual

/-- The value that an expression evaluates to in an environment. -/
inductive Evaluates : Host → Environment → Expression → Value → Prop
  /-- A name the value that the environment binds it to. -/
  | identifier {host : Host} {environment : Environment} {name : String} {value : Value} :
    environment.lookup name = some value → Evaluates host environment (.identifier name) value
  /-- A name that a file imports the value that the host gives it. -/
  | symbol {host : Host} {environment : Environment} {symbol : Symbol} :
    Evaluates host environment (.symbol symbol) (host.symbolValue symbol)
  /-- A literal its value. -/
  | literal {host : Host} {environment : Environment} {literal : Literal} :
    Evaluates host environment (.literal literal) (.ofLiteral literal)
  /-- A property of a value. -/
  | member {host : Host} {environment : Environment} {object : Expression} {name : String}
    {whole value : Value} :
    Evaluates host environment object whole → host.Property whole name value →
    Evaluates host environment (.member object name) value
  /-- An element of an array by its index, {lit}`undefined` past its end. -/
  | element {host : Host} {environment : Environment} {object index : Expression}
    {values : List Value} {position : ℕ} :
    Evaluates host environment object (.array values) →
    Evaluates host environment index (.number position) →
    Evaluates host environment (.element object index) (values.getD position .undefined)
  /-- A numeric zero literal can also be read as binary64 positive zero. -/
  | floatZero {host environment} :
    Evaluates host environment (.literal (.number 0)) (.binary64 default)
  /-- An integer-indexed exotic object gives its numeric element or undefined. -/
  | bufferElement {host environment object index buffer i v} :
    Evaluates host environment object buffer → Evaluates host environment index (.number i) →
    buffer.bufferElement? i = some v → Evaluates host environment (.element object index) v
  /-- A postfix assertion on an indexed read erases, including on an out-of-bounds read. -/
  | elementNonNull {host : Host} {environment : Environment} {object index : Expression}
      {value : Value} :
    Evaluates host environment (.element object index) value →
    Evaluates host environment (.elementNonNull object index) value
  /-- Coalescing a numeric value returns that value. -/
  | coalesceNumber {host environment left right v} : Evaluates host environment left v →
    v.isNumber → Evaluates host environment (.binary .coalesce left right) v
  /-- Coalescing an out-of-bounds read evaluates the default expression. -/
  | coalesceUndefined {host environment left right v} : Evaluates host environment left .undefined →
    Evaluates host environment right v → Evaluates host environment (.binary .coalesce left right) v
  /-- Bitwise complement inverts the low 32 bits and returns a signed number. -/
  | complement {host environment term v n} : Evaluates host environment term v →
    v.word32? = some n →
    Evaluates host environment (.unary .complement term) (.signedWord (2 ^ 32 - 1 - n))
  /-- The call of a function that is no property, with {lit}`undefined` as {lit}`this`. -/
  | call {host : Host} {environment : Environment} {callee : Expression}
    {arguments : List Expression} {function result : Value} {values : List Value} :
    (∀ object name, callee ≠ .member object name) → (∀ inner, callee ≠ .parenthesized inner) →
    Evaluates host environment callee function → EvaluatesAll host environment arguments values →
    Calls host function .undefined values result →
    Evaluates host environment (.call callee arguments) result
  /-- The call of a property of a value, with the value as {lit}`this`. -/
  | method {host : Host} {environment : Environment} {object : Expression} {name : String}
    {arguments : List Expression} {whole function result : Value} {values : List Value} :
    Evaluates host environment object whole → host.Property whole name function →
    EvaluatesAll host environment arguments values → Calls host function whole values result →
    Evaluates host environment (.call (.member object name) arguments) result
  /-- The call of a function between parentheses, as the call of the function. -/
  | callParenthesized {host : Host} {environment : Environment} {callee : Expression}
    {arguments : List Expression} {result : Value} :
    Evaluates host environment (.call callee arguments) result →
    Evaluates host environment (.call (.parenthesized callee) arguments) result
  /-- A generic function at type arguments the function. -/
  | instantiation {host : Host} {environment : Environment} {expression : Expression}
    {types : List TypeExpression} {value : Value} :
    Evaluates host environment expression value →
    Evaluates host environment (.instantiation expression types) value
  /-- An arrow function the closure over the environment. -/
  | arrow {host : Host} {environment : Environment} {typeParameters : List TypeParameter}
    {parameters : List Parameter} {layout : Layout} {result : Option TypeExpression} {body : Body} :
    Evaluates host environment (.arrow typeParameters parameters layout result body)
      (.closure environment parameters body)
  /-- An object the literal object of its properties, the last first. -/
  | object {host : Host} {environment : Environment} {properties : List Property}
    {values : List (String × Value)} :
    EvaluatesProperties host environment properties values →
    Evaluates host environment (.object properties) (.object values.reverse)
  /-- An array the array of its elements. -/
  | array {host : Host} {environment : Environment} {elements : List Expression}
    {values : List Value} :
    EvaluatesAll host environment elements values →
    Evaluates host environment (.array elements) (.array values)
  /-- The negation of a boolean. -/
  | not {host : Host} {environment : Environment} {operand : Expression} {value : Bool} :
    Evaluates host environment operand (.boolean value) →
    Evaluates host environment (.not operand) (.boolean !value)
  /-- An expression between parentheses its value. -/
  | parenthesized {host : Host} {environment : Environment} {expression : Expression}
    {value : Value} :
    Evaluates host environment expression value →
    Evaluates host environment (.parenthesized expression) value
  /-- An expression whose arrays TypeScript reads as tuples its value. -/
  | asConst {host : Host} {environment : Environment} {expression : Expression} {value : Value} :
    Evaluates host environment expression value →
    Evaluates host environment (.asConst expression) value
  /-- The conjunction of a boolean that does not hold and any operand, which it never evaluates. -/
  | andFalse {host : Host} {environment : Environment} {left right : Expression} :
    Evaluates host environment left (.boolean false) →
    Evaluates host environment (.binary .and left right) (.boolean false)
  /-- The conjunction of a boolean that holds and an operand, the value of the operand. -/
  | andTrue {host : Host} {environment : Environment} {left right : Expression} {value : Value} :
    Evaluates host environment left (.boolean true) → Evaluates host environment right value →
    Evaluates host environment (.binary .and left right) value
  /-- The disjunction of a boolean that holds and any operand, which it never evaluates. -/
  | orTrue {host : Host} {environment : Environment} {left right : Expression} :
    Evaluates host environment left (.boolean true) →
    Evaluates host environment (.binary .or left right) (.boolean true)
  /-- The disjunction of a boolean that does not hold and an operand, the value of the operand. -/
  | orFalse {host : Host} {environment : Environment} {left right : Expression} {value : Value} :
    Evaluates host environment left (.boolean false) → Evaluates host environment right value →
    Evaluates host environment (.binary .or left right) value
  /-- An operator of comparison the boolean that it gives at the values of its operands. -/
  | compare {host : Host} {environment : Environment} {operator : BinaryOperator}
    {left right : Expression} {leftValue rightValue : Value} {result : Bool} :
    Evaluates host environment left leftValue → Evaluates host environment right rightValue →
    compare? operator leftValue rightValue = some result →
    Evaluates host environment (.binary operator left right) (.boolean result)
  /-- An arithmetic operator the exact number that it gives at two numbers, where both numbers and
  the exact number lie below $`2^{53}`. -/
  | arithmetic {host : Host} {environment : Environment} {operator : BinaryOperator}
    {left right : Expression} {leftValue rightValue result : ℕ} :
    Evaluates host environment left (.number leftValue) →
    Evaluates host environment right (.number rightValue) →
    arithmetic? operator leftValue rightValue = some result →
    leftValue < 2 ^ 53 → rightValue < 2 ^ 53 → result < 2 ^ 53 →
    Evaluates host environment (.binary operator left right) (.number result)
  /-- Subtraction of exactly represented integers with exactly representable difference. -/
  | integerSubtract {host environment left right} {x y : Int} :
    Evaluates host environment left (.ofInt x) → Evaluates host environment right (.ofInt y) →
    x.natAbs < 2 ^ 53 → y.natAbs < 2 ^ 53 → (x - y).natAbs < 2 ^ 53 →
    Evaluates host environment (.binary .subtract left right) (.ofInt (x - y))
  /-- A bitwise binary operator converts its operands to words before computing its result. -/
  | bitwise {host environment operator left right x y z} :
    Evaluates host environment left x → Evaluates host environment right y →
    bitwise? operator x y = some z → Evaluates host environment (.binary operator left right) z
  /-- An arithmetic operator on two binary64 operands. -/
  | floatArithmetic {host environment operator left right x y z} :
    Evaluates host environment left (.binary64 x) → Evaluates host environment right (.binary64 y) →
    floatArithmetic? operator x y = some z →
    Evaluates host environment (.binary operator left right) (.binary64 z)
  /-- Unary minus on a binary64 operand, including signed zeros. -/
  | floatNegate {host environment expression x} :
    Evaluates host environment expression (.binary64 x) →
    Evaluates host environment (.unary .negate expression) (.binary64 (-x))
  /-- A condition that holds the value of its first branch. -/
  | conditionalTrue {host : Host} {environment : Environment}
    {condition whenTrue whenFalse : Expression} {value : Value} :
    Evaluates host environment condition (.boolean true) →
    Evaluates host environment whenTrue value →
    Evaluates host environment (.conditional condition whenTrue whenFalse) value
  /-- A condition that does not hold the value of its second branch. -/
  | conditionalFalse {host : Host} {environment : Environment}
    {condition whenTrue whenFalse : Expression} {value : Value} :
    Evaluates host environment condition (.boolean false) →
    Evaluates host environment whenFalse value →
    Evaluates host environment (.conditional condition whenTrue whenFalse) value

/-- The values that expressions evaluate to in an environment, in order. -/
inductive EvaluatesAll : Host → Environment → List Expression → List Value → Prop
  /-- No expressions no values. -/
  | nil {host : Host} {environment : Environment} : EvaluatesAll host environment [] []
  /-- The value of the first expression before those of the rest. -/
  | cons {host : Host} {environment : Environment} {expression : Expression}
    {rest : List Expression} {value : Value} {values : List Value} :
    Evaluates host environment expression value → EvaluatesAll host environment rest values →
    EvaluatesAll host environment (expression :: rest) (value :: values)

/-- The values that the properties of an object evaluate to in an environment, each by its name,
in order. -/
inductive EvaluatesProperties : Host → Environment → List Property → List (String × Value) → Prop
  /-- No properties no values. -/
  | nil {host : Host} {environment : Environment} : EvaluatesProperties host environment [] []
  /-- The value of the first property before those of the rest. -/
  | cons {host : Host} {environment : Environment} {documentation : Option Documentation}
    {name : String} {expression : Expression} {rest : List Property} {value : Value}
    {values : List (String × Value)} :
    Evaluates host environment expression value → EvaluatesProperties host environment rest values →
    EvaluatesProperties host environment (.mk documentation name expression :: rest)
      ((name, value) :: values)
  /-- The value of a computed property, by the string that its key evaluates to, before those of
  the rest. -/
  | computed {host : Host} {environment : Environment} {key expression : Expression}
    {rest : List Property} {name : String} {value : Value} {values : List (String × Value)} :
    Evaluates host environment key (.string name) → Evaluates host environment expression value →
    EvaluatesProperties host environment rest values →
    EvaluatesProperties host environment (.computed key expression :: rest)
      ((name, value) :: values)

/-- The value that the call of a function gives with a value of {lit}`this` and arguments. -/
inductive Calls : Host → Value → Value → List Value → Value → Prop
  /-- An arrow function its body in the environment it closes over, after the names that its
  parameters bind its arguments to, whatever the value of {lit}`this`. -/
  | closure {host : Host} {captured : Environment} {parameters : List Parameter} {body : Body}
    {this : Value} {arguments : List Value} {bound : Environment} {result : Value} :
    bindParameters? parameters arguments = some bound →
    EvaluatesBody host (bound ++ captured) body result →
    Calls host (.closure captured parameters body) this arguments result
  /-- A built-in object the value that the model gives its call. -/
  | intrinsic {host : Host} {intrinsic : Intrinsic} {this : Value} {arguments : List Value}
    {result : Value} :
    Intrinsic.Calls Calls host intrinsic this arguments result →
    Calls host (.intrinsic intrinsic) this arguments result
  /-- Every other function the value that the host gives its call. -/
  | host {host : Host} {function this : Value} {arguments : List Value} {result : Value} :
    (∀ captured parameters body, function ≠ .closure captured parameters body) →
    (∀ intrinsic, function ≠ .intrinsic intrinsic) →
    host.call function this arguments result → Calls host function this arguments result

/-- The value that the body of an arrow function gives in an environment. -/
inductive EvaluatesBody : Host → Environment → Body → Value → Prop
  /-- An expression its value. -/
  | expression {host : Host} {environment : Environment} {expression : Expression} {value : Value} :
    Evaluates host environment expression value →
    EvaluatesBody host environment (.expression expression) value
  /-- A block the value that its statements return. -/
  | block {host : Host} {environment : Environment} {statements : List Statement} {value : Value} :
    EvaluatesStatements host environment statements value →
    EvaluatesBody host environment (.block statements) value

/-- The value that statements return in an environment. Every constant declaration requires its
name to be distinct from later constant declarations in the same block and removes every
uninitialized block constant from the environment while its initializer evaluates, modeling the
temporal dead zone of ECMA-262 block-scoped constants. -/
inductive EvaluatesStatements : Host → Environment → List Statement → Value → Prop
  /-- A lexical block that returns propagates its return out of the enclosing function. -/
  | scope {host : Host} {environment : Environment} {body rest : List Statement} {result : Value} :
    EvaluatesStatements host (mask (declaredNames rest) environment) body result →
    EvaluatesStatements host environment (.scope body :: rest) result
  /-- A constant binds its name to its value for the statements after it, where its name is unique
  among later constants in the block and its initializer evaluates with every uninitialized block
  constant masked out of the environment. -/
  | constant {host : Host} {environment : Environment} {documentation : Option Documentation}
    {name : String} {type : Option TypeExpression} {expression : Expression} {rest : List Statement}
    {value result : Value} :
    name ∉ declaredNames rest →
    Evaluates host (mask (name :: declaredNames rest) environment) expression value →
    EvaluatesStatements host ((name, value) :: environment) rest result →
    EvaluatesStatements host environment
      (.constant documentation false name type expression :: rest) result
  /-- A return returns its value, evaluated with every later block constant masked out of the
  environment. -/
  | «return» {host : Host} {environment : Environment} {expression : Expression}
    {rest : List Statement} {value : Value} :
    Evaluates host (mask (declaredNames rest) environment) expression value →
    EvaluatesStatements host environment (.return expression :: rest) value
  /-- A return where a condition holds returns its value, evaluated with every later block constant
  masked out of the environment. -/
  | returnWhenTrue {host : Host} {environment : Environment} {condition expression : Expression}
    {rest : List Statement} {value : Value} :
    Evaluates host (mask (declaredNames rest) environment) condition (.boolean true) →
    Evaluates host (mask (declaredNames rest) environment) expression value →
    EvaluatesStatements host environment (.returnWhen condition expression :: rest) value
  /-- A return where a condition does not hold returns what the statements after it return, with the
  condition evaluated while every later block constant is masked out of the environment. -/
  | returnWhenFalse {host : Host} {environment : Environment} {condition expression : Expression}
    {rest : List Statement} {value : Value} :
    Evaluates host (mask (declaredNames rest) environment) condition (.boolean false) →
    EvaluatesStatements host environment rest value →
    EvaluatesStatements host environment (.returnWhen condition expression :: rest) value
  /-- A choice of two blocks returns what the block that its condition chooses returns, with the
  condition and the block evaluated while every later block constant is masked out of the
  environment. -/
  | ifElse {host : Host} {environment : Environment} {condition : Expression}
    {whenTrue whenFalse rest : List Statement} {choice : Bool} {value : Value} :
    Evaluates host (mask (declaredNames rest) environment) condition (.boolean choice) →
    EvaluatesStatements host (mask (declaredNames rest) environment)
      (cond choice whenTrue whenFalse) value →
    EvaluatesStatements host environment (.ifElse condition whenTrue whenFalse :: rest) value

end

/-- The TypeScript assertion on an indexed read cannot change the observed JavaScript value. -/
theorem evaluates_elementNonNull_iff {host : Host} {environment : Environment}
    {object index : Expression} {value : Value} :
    Evaluates host environment (.elementNonNull object index) value ↔
      Evaluates host environment (.element object index) value := by
  constructor
  · intro h
    cases h with | elementNonNull e => exact e
  · exact Evaluates.elementNonNull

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
    {overloads : List Member} {typeParameters : List TypeParameter} {parameters : List Parameter}
    {optional : Bool} {result : TypeExpression} {statements : List Statement} :
    (∀ type rest, parameters ≠ .mk (.identifier "this") type :: rest) →
    Declares host environment
      (.function documentation exported name overloads typeParameters parameters optional result
        statements)
      (.closure environment parameters (.block statements))

end Translator.JavaScript

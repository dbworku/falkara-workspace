/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import TypeScript.Print.Type -- shake: keep

/-!
# Print

The module defines the text of the syntax of TypeScript, unformatted, as oxfmt formats every file
after the translator writes it: every documentation comment, statement, member of an interface,
and documented property on a line of its own with no indentation, a blank line before every
documented statement after the first, the parameters of a list on lines where its node sets them
on lines, and every other part on the line of its node.

## Implementation Notes

An object and a type of objects take a line for every property where one of their properties is
documented, and their line alone otherwise, as a documentation comment takes lines of its own.
-/

public section

namespace Translator.TypeScript

/-- Tells whether an expression prints starting with an opening brace, which JavaScript would read
as a block body after {lit}`=>`. -/
def Expression.startsWithBrace : Expression → Bool
  | .object _ => true
  | .member whole _ | .element whole _ | .call whole _ | .instantiation whole _
  | .asConst whole | .binary _ whole _ | .conditional whole _ _ => whole.startsWithBrace
  | _ => false

/-- Gives the precedence of an operator of two operands, as the table of the operators of
JavaScript ranks it, where an operator of a greater precedence binds tighter.

See [the table of the operators of JavaScript](https://developer.mozilla.org/en-US/docs/Web/JavaScript/Reference/Operators/Operator_precedence).
-/
def BinaryOperator.precedence : BinaryOperator → Nat
  | .or => 3
  | .and => 4
  | .bitwiseOr => 5
  | .bitwiseExclusiveOr => 6
  | .bitwiseAnd => 7
  | .strictEquals | .strictNotEquals => 8
  | .lessEqual | .lessThan => 9
  | .shiftLeft | .unsignedShiftRight => 10
  | .add | .subtract => 11
  | .multiply | .divide | .remainder => 12
  -- JavaScript refuses {lit}`??` beside {lit}`&&` and {lit}`||` without parentheses, so the
  -- operands of {lit}`??` bind tighter than both, and {lit}`??` binds as loosely as a condition.
  | .coalesce => 5

/-- Gives the binding precedence of an expression in JavaScript and TypeScript, where greater
values bind tighter. -/
def Expression.precedence : Expression → Nat
  | .arrow .. => 1
  | .conditional .. | .binary .coalesce .. => 2
  | .binary operator .. => operator.precedence
  | .asConst _ => 9
  | .not _ | .unary .. => 14
  | .literal (.bigInt value) => if value < 0 then 14 else 17
  | .construct .. => 16
  | _ => 17

/-- Parenthesizes the text of an expression when its precedence is below {lit}`least` or when an
integer decimal literal opens a property access. -/
private def parenthesize (least : Nat) (expression : Expression) (text : String) : String :=
  let numeric := least ≥ 17 && match expression with
    | .literal (.number _) => true
    | .numeral mantissa exponent => exponent == 0 || mantissa == 0
    | _ => false
  if expression.precedence < least || numeric then s!"({text})" else text

mutual

/-- Gives the text of an expression. -/
def Expression.print : Expression → String
  | .identifier name => name
  | .symbol imported => imported.print
  | .literal value => value.print
  | .member whole name => s!"{parenthesize 17 whole whole.print}.{name}"
  | .element whole index => s!"{parenthesize 17 whole whole.print}[{index.print}]"
  | .call callee arguments =>
    s!"{parenthesize 17 callee callee.print}({", ".intercalate (arguments.map Expression.print)})"
  | .instantiation generic typeArguments =>
    s!"{parenthesize 17 generic generic.print}<\
      {", ".intercalate (typeArguments.map TypeExpression.print)}>"
  | .arrow typeParameters parameters layout result body =>
    let written := match layout with
      | .inline => s!"({", ".intercalate (parameters.map Parameter.print)})"
      | .lines => s!"(\n{String.join (parameters.map (s!"{Parameter.print ·},\n"))})"
    let printedBody := match body with
      | .expression inner =>
        let text := inner.print
        if inner.startsWithBrace then s!"({text})" else text
      | .block statements => s!"\{\n{Statement.printBlock statements}}"
    s!"{printGenerics typeParameters}{written}{(result.map (s!": {·.print}")).getD ""} => \
      {printedBody}"
  | .object properties =>
    if properties.any fun
        | .mk documentation _ _ => documentation.isSome
        | .computed .. | .spread _ => false then
      s!"\{\n{String.join (properties.map fun property ↦ s!"{property.print},\n")}}"
    else s!"\{ {", ".intercalate (properties.map Property.print)} }"
  | .array elements => s!"[{", ".intercalate (elements.map Expression.print)}]"
  | .not operand => s!"!{parenthesize 14 operand operand.print}"
  -- An operand that opens with an operator takes parentheses, so that two minus signs never read
  -- as a decrement.
  | .unary operator operand =>
    s!"{if operator == .negate then "-" else "~"}{parenthesize 15 operand operand.print}"
  | .numeral mantissa exponent =>
    let digits := toString mantissa
    if exponent = 0 || mantissa = 0 then digits
    else if 0 < exponent then s!"{digits}e{exponent}"
    else if exponent.natAbs < digits.length then
      s!"{digits.dropEnd exponent.natAbs}.{digits.takeEnd exponent.natAbs}"
    else s!"0.{String.ofList (List.replicate (exponent.natAbs - digits.length) '0')}{digits}"
  | .construct constructor arguments =>
    let printed := constructor.print
    let callee := if constructor matches .call .. then s!"({printed})"
      else parenthesize 17 constructor printed
    s!"new {callee}({", ".intercalate (arguments.map Expression.print)})"
  | .parenthesized inner => s!"({inner.print})"
  | .asConst inner => s!"{parenthesize 10 inner inner.print} as const"
  | .binary operator left right =>
    s!"{parenthesize operator.precedence left left.print} {operator.print} \
      {parenthesize (operator.precedence + 1) right right.print}"
  | .conditional condition whenTrue whenFalse =>
    s!"{parenthesize 3 condition condition.print} ? {parenthesize 3 whenTrue whenTrue.print} : \
      {parenthesize 3 whenFalse whenFalse.print}"

/-- Gives the text of a property of an object, its documentation comment included. -/
def Property.print : Property → String
  | .mk documentation name value => s!"{printDocumentation documentation}{name}: {value.print}"
  | .computed key value => s!"[{key.print}]: {value.print}"
  | .spread inner => s!"...{inner.print}"

/-- Gives the text of the body of an arrow function, a block between braces on lines of its own. -/
def Body.print : Body → String
  | .expression inner => inner.print
  | .block statements => s!"\{\n{Statement.printBlock statements}}"

/-- Gives the text of a statement, on lines of its own, its documentation comment included. -/
def Statement.print : Statement → String
  | .constant documentation exported name type value =>
    let annotated := (type.map (s!": {·.print}")).getD ""
    s!"{printDocumentation documentation}{printExport exported}const {name}{annotated} = \
      {value.print};\n"
  | .typeAlias documentation exported name typeParameters type =>
    s!"{printDocumentation documentation}{printExport exported}type \
      {name}{printGenerics typeParameters} = {type.print};\n"
  | .interface documentation exported name typeParameters extended members =>
    let extension := (extended.map (s!" extends {·.print}")).getD ""
    s!"{printDocumentation documentation}{printExport exported}interface \
      {name}{printGenerics typeParameters}{extension} \{\n{String.join (members.map fun member ↦
        s!"{member.print};\n")}}\n"
  | .expression documentation inner =>
    let text := inner.print
    let printed := if inner.startsWithBrace then s!"({text})" else text
    s!"{printDocumentation documentation}{printed};\n"
  | .returnIf condition => s!"if ({condition.print}) \{\nreturn;\n}\n"
  | .returnWhen condition value => s!"if ({condition.print}) return {value.print};\n"
  | .«return» value => s!"return {value.print};\n"
  | .ifElse condition whenTrue whenFalse =>
    s!"if ({condition.print}) \{\n{Statement.printBlock whenTrue}} else \{\n\
      {Statement.printBlock whenFalse}}\n"
  | .function documentation exported name overloads typeParameters parameters optional result
      statements =>
    let export_ := printExport exported
    -- The last parameter takes `?` where it is optional; a rest parameter takes no trailing comma.
    let written := parameters.zipIdx.map fun (parameter, index) ↦
      match parameter, optional && index + 1 == parameters.length with
      | .mk (.rest _) _, _ => s!"{parameter.print}\n"
      | .mk binding (some type), true => s!"{binding.print}?: {type.print},\n"
      | .mk binding none, true => s!"{binding.print}?,\n"
      | parameter, _ => s!"{parameter.print},\n"
    s!"{printDocumentation documentation}\
      {String.join (overloads.map fun overload ↦ s!"{export_}function {name}{overload.print};\n")}\
      {export_}function {name}{printGenerics typeParameters}(\n{String.join written}): \
      {result.print} \{\n{String.join (statements.map Statement.print)}}\n"
  | .exportAs binding name => s!"export \{ {binding} as {name} };\n"
  | .exportNamespace name path => s!"export * as {name} from '{path}';\n"

/-- Gives the text of the statements of a block or a module, with a blank line before every
documented statement after the first. -/
def Statement.printBlock : List Statement → String
  | [] => ""
  | first :: rest => first.print ++ String.join (rest.map fun statement ↦
    let opening := match statement with
      | .constant (some _) .. | .typeAlias (some _) .. | .interface (some _) ..
      | .expression (some _) _ | .function (some _) .. => "\n"
      | _ => ""
    opening ++ statement.print)

end

/-- Gives the text of a name that an import takes, after {lit}`type` where it takes it as a type
alone. -/
def ImportName.print (importName : ImportName) : String :=
  s!"{if importName.typeOnly then "type " else ""}{importName.name}"

/-- Gives the text of an import, on a line of its own. -/
def Import.print : Import → String
  | .named typeOnly names specifier =>
    s!"import {if typeOnly then "type " else ""}\{ {", ".intercalate (names.map (·.print))} } \
      from '{specifier}';\n"
  | .namespaced typeOnly name specifier =>
    s!"import {if typeOnly then "type " else ""}* as {name} from '{specifier}';\n"

/-- Gives the text of a module: the comment that opens it, then every group of imports and the
statements, each apart from the next by a blank line. -/
def Module.print (module : Module) : String :=
  let sections := module.imports.map (fun group ↦ String.join (group.map (·.print))) ++
    [Statement.printBlock module.statements]
  s!"// {module.header}\n{"\n".intercalate (sections.filter (!·.isEmpty))}"

end Translator.TypeScript

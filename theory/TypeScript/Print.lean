/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import TypeScript.Print.Type -- shake: keep
import TypeScript.Name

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
def Expression.printIn (qualified : String → Bool) : Expression → String
  | .identifier name => name
  | .symbol imported => imported.printIn qualified
  | .literal value => value.print
  | .member whole name => s!"{parenthesize 17 whole (whole.printIn qualified)}.{name}"
  | .element whole index =>
    s!"{parenthesize 17 whole (whole.printIn qualified)}[{index.printIn qualified}]"
  | .call callee arguments =>
    let printed := arguments.map (Expression.printIn qualified)
    s!"{parenthesize 17 callee (callee.printIn qualified)}({", ".intercalate printed})"
  | .instantiation generic typeArguments =>
    s!"{parenthesize 17 generic (generic.printIn qualified)}<\
      {", ".intercalate (typeArguments.map TypeExpression.print)}>"
  | .arrow typeParameters parameters layout result body =>
    let written := match layout with
      | .inline => s!"({", ".intercalate (parameters.map Parameter.print)})"
      | .lines => s!"(\n{String.join (parameters.map (s!"{Parameter.print ·},\n"))})"
    let printedBody := match body with
      | .expression inner =>
        let text := inner.printIn qualified
        if inner.startsWithBrace then s!"({text})" else text
      | .block statements => s!"\{\n{Statement.printBlockIn qualified statements}}"
    s!"{printGenerics typeParameters}{written}{(result.map (s!": {·.print}")).getD ""} => \
      {printedBody}"
  | .object properties =>
    if properties.any fun
        | .mk documentation _ _ => documentation.isSome
        | .computed .. | .spread _ => false then
      s!"\{\n{String.join (properties.map fun property ↦ s!"{property.printIn qualified},\n")}}"
    else s!"\{ {", ".intercalate (properties.map (Property.printIn qualified))} }"
  | .array elements => s!"[{", ".intercalate (elements.map (Expression.printIn qualified))}]"
  | .not operand => s!"!{parenthesize 14 operand (operand.printIn qualified)}"
  -- An operand that opens with an operator takes parentheses, so that two minus signs never read
  -- as a decrement.
  | .unary operator operand =>
    let sign := if operator == .negate then "-" else "~"
    s!"{sign}{parenthesize 15 operand (operand.printIn qualified)}"
  | .numeral mantissa exponent =>
    let digits := toString mantissa
    if exponent = 0 || mantissa = 0 then digits
    else if 0 < exponent then s!"{digits}e{exponent}"
    else if exponent.natAbs < digits.length then
      s!"{digits.dropEnd exponent.natAbs}.{digits.takeEnd exponent.natAbs}"
    else s!"0.{String.ofList (List.replicate (exponent.natAbs - digits.length) '0')}{digits}"
  | .construct constructor arguments =>
    let printed := constructor.printIn qualified
    let callee := if constructor matches .call .. then s!"({printed})"
      else parenthesize 17 constructor printed
    s!"new {callee}({", ".intercalate (arguments.map (Expression.printIn qualified))})"
  | .parenthesized inner => s!"({inner.printIn qualified})"
  | .asConst inner => s!"{parenthesize 10 inner (inner.printIn qualified)} as const"
  | .binary operator left right =>
    s!"{parenthesize operator.precedence left (left.printIn qualified)} {operator.print} \
      {parenthesize (operator.precedence + 1) right (right.printIn qualified)}"
  | .conditional condition whenTrue whenFalse =>
    -- Both integers have exact Number representations. Selecting the arm avoids a disjoint
    -- literal comparison. The parentheses preserve the selected arm in every expression context.
    let printConditional := fun () ↦ s!"{parenthesize 3 condition (condition.printIn qualified)} ? \
      {parenthesize 3 whenTrue (whenTrue.printIn qualified)} : \
      {parenthesize 3 whenFalse (whenFalse.printIn qualified)}"
    match condition with
    | .binary .strictEquals (.literal (.number a)) (.literal (.number b)) =>
      if a ≤ 2 ^ 53 && b ≤ 2 ^ 53 then
        if a == b then s!"({whenTrue.printIn qualified})" else s!"({whenFalse.printIn qualified})"
      else printConditional ()
    | _ => printConditional ()

/-- Gives the text of a property of an object, its documentation comment included. -/
def Property.printIn (qualified : String → Bool) : Property → String
  | .mk documentation name value =>
    s!"{printDocumentation documentation}{name}: {value.printIn qualified}"
  | .computed key value => s!"[{key.printIn qualified}]: {value.printIn qualified}"
  | .spread inner => s!"...{inner.printIn qualified}"

/-- Gives the text of the body of an arrow function, a block between braces on lines of its own. -/
def Body.printIn (qualified : String → Bool) : Body → String
  | .expression inner => inner.printIn qualified
  | .block statements => s!"\{\n{Statement.printBlockIn qualified statements}}"

/-- Gives the text of a statement, on lines of its own, its documentation comment included. -/
def Statement.printIn (qualified : String → Bool) : Statement → String
  | .constant documentation exported name type value =>
    let annotated := (type.map (s!": {·.print}")).getD ""
    s!"{printDocumentation documentation}{printExport exported}const {name}{annotated} = \
      {value.printIn qualified};\n"
  | .mutable name value type =>
    let annotated := (type.map (s!": {·.print}")).getD ""
    s!"let {name}{annotated} = {value.printIn qualified};\n"
  | .assign name value => s!"{name} = {value.printIn qualified};\n"
  | .assignIndex array index value =>
    let base := parenthesize 17 array (array.printIn qualified)
    let target := if array.startsWithBrace then s!"({base})" else base
    s!"{target}[{index.printIn qualified}] = {value.printIn qualified};\n"
  | .forRange index start stop stride body =>
    let bound := parenthesize (BinaryOperator.lessThan.precedence + 1) stop (stop.printIn qualified)
    s!"for (let {index} = {start.printIn qualified}; {index} < {bound}; \
      {index} += {stride.printIn qualified}) \{\n{Statement.printBlockIn qualified body}}\n"
  | .scope body => s!"\{\n{Statement.printBlockIn qualified body}}\n"
  | .whileLoop condition body =>
    s!"while ({condition.printIn qualified}) \{\n{Statement.printBlockIn qualified body}}\n"
  | .throwError value => s!"throw {value.printIn qualified};\n"
  | .typeAlias documentation exported name typeParameters type =>
    s!"{printDocumentation documentation}{printExport exported}type \
      {name}{printGenerics typeParameters} = {type.print};\n"
  | .interface documentation exported name typeParameters extended members =>
    let extension := (extended.map (s!" extends {·.print}")).getD ""
    s!"{printDocumentation documentation}{printExport exported}interface \
      {name}{printGenerics typeParameters}{extension} \{\n{String.join (members.map fun member ↦
        s!"{member.print};\n")}}\n"
  | .expression documentation inner =>
    let text := inner.printIn qualified
    let printed := if inner.startsWithBrace then s!"({text})" else text
    s!"{printDocumentation documentation}{printed};\n"
  | .returnIf condition => s!"if ({condition.printIn qualified}) \{\nreturn;\n}\n"
  | .returnWhen condition value =>
    s!"if ({condition.printIn qualified}) return {value.printIn qualified};\n"
  | .«return» value => s!"return {value.printIn qualified};\n"
  | .ifElse condition [.throwError value] [] =>
    s!"if ({condition.printIn qualified}) throw {value.printIn qualified};\n"
  | .ifElse condition whenTrue [] =>
    s!"if ({condition.printIn qualified}) \{\n{Statement.printBlockIn qualified whenTrue}}\n"
  | .ifElse condition whenTrue [next@(.ifElse ..)] =>
    s!"if ({condition.printIn qualified}) \{\n{Statement.printBlockIn qualified whenTrue}} \
      else {next.printIn qualified}"
  | .ifElse condition whenTrue whenFalse =>
    s!"if ({condition.printIn qualified}) \{\n{Statement.printBlockIn qualified whenTrue}} \
      else \{\n{Statement.printBlockIn qualified whenFalse}}\n"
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
      {result.print} \{\n{String.join (statements.map (Statement.printIn qualified))}}\n"
  | .exportAs binding name => s!"export \{ {binding} as {name} };\n"
  | .exportNamespace name path => s!"export * as {name} from '{path}';\n"

/-- Gives the text of the statements of a block or a module, with a blank line before every
documented statement after the first. -/
def Statement.printBlockIn (qualified : String → Bool) : List Statement → String
  | [] => ""
  | first :: rest => first.printIn qualified ++ String.join (rest.map fun statement ↦
    let opening := match statement with
      | .constant (some _) .. | .typeAlias (some _) .. | .interface (some _) ..
      | .expression (some _) _ | .function (some _) .. => "\n"
      | _ => ""
    opening ++ statement.printIn qualified)

end

/-- Gives the text of an expression, every property of the global object after {lit}`globalThis`.
-/
def Expression.print : Expression → String := Expression.printIn fun _ ↦ true

/-- Gives the text of a statement, every property of the global object after {lit}`globalThis`. -/
def Statement.print : Statement → String := Statement.printIn fun _ ↦ true

/-- Gives the text of the statements of a block or a module, every property of the global object
after {lit}`globalThis`. -/
def Statement.printBlock : List Statement → String := Statement.printBlockIn fun _ ↦ true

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

/-- Gives the name that an import binds in the file. -/
def Import.names : Import → List String
  | .named _ names _ => names.map (·.name)
  | .namespaced _ name _ => [name]

/-- Gives the name that a statement of a module declares in the file, where it declares one. -/
def Statement.declaredName? : Statement → Option String
  | .constant _ _ name .. | .typeAlias _ _ name .. | .interface _ _ name ..
  | .function _ _ name .. | .mutable name .. => some name
  | _ => none

/-- Tells whether a file reads a property of the global object after {lit}`globalThis`: where it is
no name of {name}`globalNames`, which no binding that the translator makes takes, or where an
import or a declaration of the file takes its name, as the module {lit}`Array` of Effect does. -/
def Module.qualifiesGlobal (module : Module) (name : String) : Bool :=
  !globalNames.contains name || (module.imports.flatten.flatMap Import.names).contains name ||
    (module.statements.filterMap Statement.declaredName?).contains name

/-- Gives the text of a module: the comment that opens it, then every group of imports and the
statements, each apart from the next by a blank line, every property of the global object by its
bare name where no name of the file hides it. -/
def Module.print (module : Module) : String :=
  let sections := module.imports.map (fun group ↦ String.join (group.map (·.print))) ++
    [Statement.printBlockIn module.qualifiesGlobal module.statements]
  s!"// {module.header}\n{"\n".intercalate (sections.filter (!·.isEmpty))}"

end Translator.TypeScript

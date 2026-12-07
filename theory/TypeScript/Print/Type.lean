/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import TypeScript.Syntax

/-!
# Type

The module defines the text of the types of the syntax of TypeScript, unformatted, with the
documentation comments, the symbols, the literals, the operators of two operands and their
precedences, the patterns of parameters, the members of an interface, the parameters, and the type
parameters, which its expressions share.
-/

public section

namespace Translator.TypeScript

/-- Gives the text of a documentation comment, on lines of its own: the paragraph between
{lit}`/**` and {lit}`*/` where it cites no address, and the paragraph, a blank line, and a tag
{lit}`@see` for every address on a line each otherwise. -/
def Documentation.print (documentation : Documentation) : String :=
  let escape (text : String) := text.replace "*/" "*\\/"
  let text := escape documentation.text
  if documentation.addresses.isEmpty then s!"/** {text} */\n"
  else s!"/**\n * {text}\n *\n\
    {String.join (documentation.addresses.map (s!" * @see {escape ·}\n"))} */\n"

/-- Gives the text of a symbol: the name of its member after the namespace of its module, the name
of a declaration of the file alone, and a property of the global object after {lit}`globalThis`. -/
def Symbol.print : Symbol → String
  | .effect qualifier member => s!"{qualifier}.{member}"
  | .theory qualifier _ member => s!"{qualifier}.{member}"
  | .package qualifier _ member => s!"{qualifier}.{member}"
  | .declared member => member
  | .global member => s!"globalThis.{member}"

/-- Gives the text of a literal, a string with every backslash, quote, and line break escaped, and a
string of lines with every backslash, backtick, and opening of a substitution escaped. -/
def Literal.print : Literal → String
  | .string value =>
    let escaped := (((((value.replace "\\" "\\\\").replace "'" "\\'").replace "\n" "\\n").replace
      "\r" "\\r").replace "\u2028" "\\u2028").replace "\u2029" "\\u2029"
    s!"'{escaped}'"
  | .template value =>
    let escaped := (((value.replace "\\" "\\\\").replace "`" "\\`").replace "${" "\\${").replace
      "\r" "\\r"
    s!"`{escaped}`"
  | .number value => toString value
  | .bigInt value => s!"{value}n"
  | .boolean value => toString value
  | .undefined => "undefined"

/-- Gives the text of an operator of two operands. -/
def BinaryOperator.print : BinaryOperator → String
  | .and => "&&"
  | .or => "||"
  | .lessEqual => "<="
  | .lessThan => "<"
  | .add => "+"
  | .subtract => "-"
  | .multiply => "*"
  | .strictEquals => "==="
  | .strictNotEquals => "!=="
  | .divide => "/"
  | .remainder => "%"
  | .bitwiseAnd => "&"
  | .bitwiseOr => "|"
  | .bitwiseExclusiveOr => "^"
  | .shiftLeft => "<<"
  | .unsignedShiftRight => ">>>"
  | .coalesce => "??"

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

/-- Gives the text of a type that a keyword names. -/
def Keyword.print : Keyword → String
  | .string => "string"
  | .boolean => "boolean"
  | .number => "number"
  | .void => "void"
  | .never => "never"
  | .unknown => "unknown"

/-- Gives the text of a name that a type refers to. -/
def TypeName.print : TypeName → String
  | .identifier name => name
  | .qualified qualifier name => s!"{qualifier}.{name}"
  | .symbol imported => imported.print

/-- Gives the texts of type parameters between angle brackets, or the empty text when there are
none. -/
def printBracketed : List String → String
  | [] => ""
  | texts => s!"<{", ".intercalate texts}>"

/-- Gives the text of a documentation comment when present. -/
def printDocumentation (documentation : Option Documentation) : String :=
  (documentation.map (·.print)).getD ""

mutual

/-- Gives the text of a pattern that a parameter binds. -/
def Binding.print : Binding → String
  | .identifier name => name
  | .object properties => s!"\{ {", ".intercalate (Binding.printProperties properties)} }"
  | .array elements => s!"[{", ".intercalate (Binding.printElements elements)}]"
  | .rest name => s!"...{name}"

/-- Gives the texts of the properties of a pattern of an object, a property that binds its own name
by the name alone. -/
def Binding.printProperties : List (String × Binding) → List String
  | [] => []
  | (name, .identifier bound) :: tail =>
    (if bound == name then name else s!"{name}: {bound}") :: Binding.printProperties tail
  | (name, binding) :: tail => s!"{name}: {binding.print}" :: Binding.printProperties tail

/-- Gives the texts of the elements of a pattern of an array, in order. -/
def Binding.printElements : List Binding → List String
  | [] => []
  | element :: tail => element.print :: Binding.printElements tail

end

mutual

/-- Gives the text of a type. -/
def TypeExpression.print : TypeExpression → String
  | .keyword named => named.print
  | .literal value => value.print
  | .reference name [] => name.print
  | .reference name arguments =>
    s!"{name.print}<{", ".intercalate (arguments.map TypeExpression.print)}>"
  | .this => "this"
  | .indexed whole index =>
    let printed := whole.print
    let base := match whole with
      | .function .. | .union .. | .intersection .. | .query .. | .predicate .. => s!"({printed})"
      | _ => printed
    s!"{base}[{index.print}]"
  | .tuple elements => s!"readonly [{", ".intercalate (elements.map TypeExpression.print)}]"
  | .object members =>
    if members.any fun
        | .property documentation .. => documentation.isSome
        | .computed .. | .call .. => false then
      s!"\{\n{String.join (members.map fun member ↦ s!"{member.print};\n")}}"
    else s!"\{ {"; ".intercalate (members.map Member.print)} }"
  | .function typeParameters parameters result =>
    s!"{printBracketed (typeParameters.map TypeParameter.print)}\
      ({", ".intercalate (parameters.map Parameter.print)}) => {result.print}"
  -- A function type binds looser than a union, so it takes parentheses as a member of one.
  | .union members => " | ".intercalate (members.map fun member ↦ match member with
    | .function .. => s!"({member.print})"
    | _ => member.print)
  -- A function type and a union bind looser than an intersection, so they take parentheses as a
  -- member of one.
  | .intersection members => " & ".intercalate (members.map fun member ↦ match member with
    | .function .. | .union .. => s!"({member.print})"
    | _ => member.print)
  | .query name => s!"typeof {name.print}"
  | .predicate parameter type => s!"{parameter} is {type.print}"

/-- Gives the text of a member of an interface or of a type of objects, its documentation comment
included. -/
def Member.print : Member → String
  | .property documentation name type =>
    s!"{printDocumentation documentation}readonly {name}: {type.print}"
  | .computed key type => s!"readonly [{key}]: {type.print}"
  | .call typeParameters parameters result =>
    s!"{printBracketed (typeParameters.map TypeParameter.print)}\
      ({", ".intercalate (parameters.map Parameter.print)}): {result.print}"

/-- Gives the text of a parameter, with the type it annotates. -/
def Parameter.print : Parameter → String
  | .mk binding none => binding.print
  | .mk binding (some type) => s!"{binding.print}: {type.print}"

/-- Gives the text of a type parameter, with its variance, its constraint, and its default type. -/
def TypeParameter.print : TypeParameter → String
  | .mk variance name constraint default =>
    let modifiers := match variance with
      | .inferred => "" | .contravariant => "in " | .covariant => "out " | .invariant => "in out "
    let extended := match constraint with | some c => s!" extends {c.print}" | none => ""
    let fallback := match default with | some d => s!" = {d.print}" | none => ""
    s!"{modifiers}{name}{extended}{fallback}"

end

/-- Gives the text of a type parameter list between angle brackets, or empty when none. -/
def printGenerics (typeParameters : List TypeParameter) : String :=
  printBracketed (typeParameters.map TypeParameter.print)

/-- Gives the {lit}`export ` prefix when a declaration is exported. -/
def printExport (exported : Bool) : String :=
  if exported then "export " else ""

end Translator.TypeScript

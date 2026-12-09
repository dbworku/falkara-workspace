/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

meta import Mathlib.Init -- shake: keep

/-!
# Name

The module defines the names of TypeScript: the words of a name joined in Pascal case for a type
and in camel case for a value, and the reserved words of JavaScript, which no binding takes as its
name.
-/

@[expose] public section

namespace Translator.TypeScript

/-- The reserved words of JavaScript, which no binding takes as its name. -/
def reservedWords : List String :=
  ["await", "break", "case", "catch", "class", "const", "continue", "debugger", "default",
    "delete", "do", "else", "enum", "export", "extends", "false", "finally", "for", "function",
    "if", "implements", "import", "in", "instanceof", "interface", "let", "new", "null",
    "package", "private", "protected", "public", "return", "static", "super", "switch", "this",
    "throw", "true", "try", "typeof", "var", "void", "while", "with", "yield"]

/-- Tells whether a string is a valid ASCII identifier of JavaScript and TypeScript: non-empty,
opening with a letter, {lit}`_`, or {lit}`$`, and continuing with letters, digits, {lit}`_`, or
{lit}`$`. -/
def isValidIdentifier (name : String) : Bool :=
  match name.toList with
  | first :: rest =>
    (first.isAlpha || first == '_' || first == '$') &&
      rest.all fun character ↦ character.isAlphanum || character == '_' || character == '$'
  | [] => false

/-- The properties of the global object that a file reads by their bare names, the built-in
objects that the rules of the primitives call, wherever no import and no declaration of the file
takes the name. No binding that the translator makes takes one of them. -/
def globalNames : List String :=
  ["Array", "ArrayBuffer", "Float32Array", "Float64Array", "Int32Array", "Math", "Number",
    "RangeError", "Reflect", "Uint8Array", "Uint32Array"]

/-- Tells whether a name is forbidden as a local binding in strict-mode JavaScript or would shadow
the global object {lit}`globalThis` or a built-in object that a file reads by its bare name. -/
def isForbiddenBinder (name : String) : Bool :=
  !isValidIdentifier name || name == "undefined" || name == "arguments" || name == "eval" ||
    name == "__proto__" || name == "globalThis" || globalNames.contains name ||
    reservedWords.contains name

/-- Gives the words joined in Pascal case, each capitalized. -/
def pascalCaseOf (words : List String) : String :=
  String.ofList (words.flatMap fun word ↦ match word.toList with
    | [] => []
    | first :: rest => first.toUpper :: rest)

/-- Gives the words joined in camel case, the first opening with a lowercase letter and every other
capitalized. -/
def camelCaseOf (words : List String) : String :=
  match (pascalCaseOf words).toList with
  | [] => ""
  | first :: rest => String.ofList (first.toLower :: rest)

end Translator.TypeScript

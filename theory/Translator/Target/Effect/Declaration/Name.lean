/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Declaration
public import Translator.Path
public import Translator.Target.Effect.Type -- shake: keep
public import TypeScript.Name

/-!
# Name

The module defines the names that a declaration of the core takes in Effect: its name as a type and
as a value, the reference of a function at its monad, the names of the instance of the class of
functors, of the constructor, of the primitive constructor, of the brand, and of the function pipe,
the documentation comment of a declaration, the expression of a member of the module of a
declaration, and the kind of a type lambda at a type.

## Implementation Notes

A declaration takes its name in Pascal case, such as {lit}`Tristimulus`, and its value, its
constructor, and the predicates of its axioms in camel case, {lit}`make` and {lit}`axioms` where it
takes the name of its module, as Effect names a constructor, such as {lit}`Tristimulus.make`.

A function in a monad at the monad of the computations, which Effect writes as its effects, takes
the words of the function without a final {lit}`M`, which names a function in a monad in Lean, as
{lit}`behaviorM`, followed by {lit}`Effect`, as Effect names the functions of its effects,
{lit}`behaviorEffect`, while the core holds the words of the function at every monad, as every
target names a function at a monad by conventions of its own.

The brand, {lit}`pipe`, and the primitive constructor take names without the name of the structure
where the structure takes the name of its module, {lit}`TypeId`, {lit}`pipeMethod`, and {lit}`of`,
as Effect names the brand and the primitive constructor, and the guard is {lit}`is` followed by the
name of the root, as {lit}`isCoalgebra`. The guard reads no type but the brand, so it names every
type lambda among the type parameters of the root as a type lambda and every other type as
{lit}`unknown`.
-/

@[expose] public section

namespace Translator.Effect

/-- Gives the documentation comment of TypeScript that a documentation of the core takes. -/
def documentationOf (documentation : Core.Documentation) : TypeScript.Documentation :=
  { text := documentation.text, addresses := documentation.addresses }

/-- Gives the name that a declaration takes as a type, its words in Pascal case. -/
def typeNameOf (reference : Core.Reference) : String :=
  TypeScript.pascalCaseOf reference.words

/-- Gives the name that a declaration takes as a value, its words in camel case. -/
def valueNameOf (reference : Core.Reference) : String :=
  TypeScript.camelCaseOf reference.words

/-- Gives the reference that a function takes at the monad that it is written at: at the monad of
the computations, the words of the function without a final {lit}`M`, followed by {lit}`Effect`,
and the reference itself at every other monad. -/
def functionReferenceOf (monad : Option Core.FunctionMonad) (reference : Core.Reference) :
    Core.Reference :=
  if monad matches some (.computation ..) then
    { reference with
      words := match reference.words.getLast? with
        | some last =>
          if last.toList.getLast? == some 'M' then
            reference.words.dropLast ++ [String.ofList last.toList.dropLast, "Effect"]
          else reference.words ++ ["Effect"]
        | none => ["Effect"] }
  else reference

/-- Gives the name that the instance of the class of functors that a functor takes takes, given the
class: the name of the class in camel case where the functor takes the name of its module, such as
{lit}`functor`, and the name of the functor otherwise. -/
def instanceNameOf (functorClass : Option Core.Reference) (reference : Core.Reference) : String :=
  if reference.takesModuleName then ((functorClass.map typeNameOf).getD "").decapitalize
  else valueNameOf reference

/-- Gives the name of the constructor of a structure: {lit}`make` where it takes the name of its
module, and its words in camel case otherwise. -/
def constructorNameOf (reference : Core.Reference) : String :=
  if reference.takesModuleName then "make" else valueNameOf reference

/-- Gives the name of the primitive constructor of a bundled structure: {lit}`of` where it takes the
name of its module, and its words in camel case followed by {lit}`Of` otherwise. -/
def primitiveNameOf (reference : Core.Reference) : String :=
  if reference.takesModuleName then "of" else valueNameOf reference ++ "Of"

/-- Gives the name of the brand of a root: {lit}`TypeId` where the root takes the name of its
module, and after the name of the root in camel case otherwise. -/
def typeIdNameOf (reference : Core.Reference) : String :=
  if reference.takesModuleName then "TypeId" else valueNameOf reference ++ "TypeId"

/-- Gives the name of {lit}`pipe` of a root: {lit}`pipeMethod` where the root takes the name of its
module, and after the name of the root in camel case otherwise. -/
def pipeNameOf (reference : Core.Reference) : String :=
  if reference.takesModuleName then "pipeMethod" else valueNameOf reference ++ "PipeMethod"

/-- Gives the expression of a member of the module that holds a declaration, in a module: the name
alone where the module is the same, and the symbol of the module of the declaration otherwise,
which the file imports as a namespace after the last word of the module of the theory. -/
def theoryMemberOf (theory module : Lean.Name) (reference : Core.Reference) (member : String) :
    TypeScript.Expression :=
  if reference.module == module then .identifier member
  else .symbol (.theory (match reference.module with
      | .str _ last => last
      | _ => "")
    (pathOf theory reference.module) member)

/-- Gives the type of TypeScript that the object of a type lambda that is a parameter takes at a
type, {lit}`HKT.Kind<F, never, never, never, X>`. -/
def kindOf (functor : String) (object : TypeScript.TypeExpression) : TypeScript.TypeExpression :=
  .reference (.symbol (.effect "HKT" "Kind"))
    [.reference (.identifier functor) [], .keyword .never, .keyword .never, .keyword .never, object]

end Translator.Effect

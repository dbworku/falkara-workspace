/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Binding.Effect.Export

/-!
# Reason

The module defines the refusals of the translator, a failure for every declaration, type, value,
and theorem of the theory that has no counterpart in TypeScript, for a path that holds a file by
hand, for a file that a program wrote and its run no longer writes, and for a call of the program
with other arguments than it takes, each by a constructor that names its reason.
-/

public section

namespace Translator

open Falkara

/-- A reason why the translator writes no TypeScript for the theory or a check fails. -/
inductive Refusal where
  /-- A declaration has no documentation comment, as the theory never gives it a counterpart. -/
  | noComment (name : Lean.Name)
  /-- A field of a structure has no documentation comment, as no clause of the command
  {lit}`export_typescript` gives it one. -/
  | noFieldComment (structureName field : Lean.Name)
  /-- A declaration has no comment under the role of a function that the translator derives from
  it. -/
  | noDerivedComment (name : Lean.Name) (role : ExportTypeScript.Derived)
  /-- A declaration takes a comment under the role of a function that the translator never derives
  from it. -/
  | surplusComment (name : Lean.Name) (role : ExportTypeScript.Derived)
  /-- A declaration takes a category that is not the category of types. -/
  | foreignCategory (type : Lean.Expr)
  /-- An expression is no binder that a telescope opens. -/
  | noBinder (binder : Lean.Expr)
  /-- The type of a field of a structure depends on the structure. -/
  | dependentField (field : Lean.Name)
  /-- A name is no field of a structure. -/
  | noField (field : Lean.Name)
  /-- A type applies no structure. -/
  | typeAppliesNoStructure (type : Lean.Expr)
  /-- The value of a declaration applies no structure. -/
  | appliesNoStructure (name : Lean.Name)
  /-- The type of a field of a bundled structure depends on a field whose value is no type. -/
  | fieldDependsOnField (field : Lean.Name)
  /-- A type has no type in TypeScript. -/
  | noType (type : Lean.Expr)
  /-- A declaration has no declaration in TypeScript, as the theory never gives it a
  counterpart. -/
  | notExported (name : Lean.Name)
  /-- The identity monad has no type lambda, as the theory labels no identity functor. -/
  | noIdentityLabel (constructor : Lean.Expr)
  /-- A type constructor or a functor has no type lambda, as the theory never gives its declaration
  a counterpart. -/
  | unexportedTypeLambda (constructor : Lean.Expr) (name : Lean.Name)
  /-- A type constructor or a functor has no type lambda. -/
  | noTypeLambda (constructor : Lean.Expr)
  /-- A stream in a monad takes a monad other than the monad of Effect. -/
  | foreignMonadicStream (monad : Lean.Expr)
  /-- A resumption in a monad takes a monad other than the monad of Effect. -/
  | foreignMonadicResumption (monad : Lean.Expr)
  /-- The instance of a functor takes its body from the theory, and the rules of the translator
  give the functor no equation. -/
  | noInstanceEquation (functor : Lean.Name)
  /-- The equation of an instance is no equality of the action of a functor on a morphism at a
  value. -/
  | noInstanceEquality (equation : Lean.Name)
  /-- The equation of a value is no equality of the value and a closed term. -/
  | noValueEquality (equation : Lean.Name)
  /-- The instance of a functor that takes functors has no sample at which a test checks its
  laws. -/
  | noInstanceSample (functor : Lean.Name)
  /-- Two values of a functor have no comparison in a target, such as two computations of
  functions. -/
  | noEquivalence (type : Lean.Expr)
  /-- The result of a function type depends on its parameter. -/
  | dependentResult (type : Lean.Expr) (parameter : Lean.Name)
  /-- A function type leaves a parameter unnamed. -/
  | unnamedParameter (type : Lean.Expr)
  /-- A function type takes a parameter that is not explicit. -/
  | implicitParameter (type : Lean.Expr) (parameter : Lean.Name)
  /-- An expression is no type of a functor. -/
  | noFunctorType (type : Lean.Expr)
  /-- The definition of a curried functor names no object. -/
  | noObject (functor : Lean.Expr)
  /-- A function type has no schema, as a schema describes data. -/
  | functionSchema (type : Lean.Expr)
  /-- A declaration is neither a structure whose every field takes a schema nor a refinement. -/
  | noDataSchema (name : Lean.Name)
  /-- A type has no schema. -/
  | noSchema (type : Lean.Expr)
  /-- An expression reduces to no natural number. -/
  | noNatural (expression reduced : Lean.Expr)
  /-- An expression reduces to no integer. -/
  | noInteger (expression reduced : Lean.Expr)
  /-- An expression reduces to no boolean. -/
  | noBoolean (expression reduced : Lean.Expr)
  /-- A computation reduces to no result. -/
  | noResult (expression reduced : Lean.Expr)
  /-- A value takes a structure that the theory never gives a counterpart. -/
  | unexportedStructureValue (name structureName : Lean.Name)
  /-- A value takes a structure that takes parameters. -/
  | parametricStructureValue (structureName : Lean.Name)
  /-- A value takes a type that has no value in TypeScript. -/
  | noValue (name : Lean.Name) (type : Lean.Expr)
  /-- A value takes a structure of another module, whose constructor the file never imports. -/
  | foreignStructureValue (name structureName : Lean.Name)
  /-- A value is no closed expression, as it holds a free variable or a metavariable. -/
  | openValue (name : Lean.Name) (expression : Lean.Expr)
  /-- The kernel of Lean fails to reduce an expression. -/
  | irreducible (expression : Lean.Expr)
  /-- The rules of the translator give no constant a structural part. -/
  | missingRule (part : String)
  /-- The template of the rule of a target names an argument that the application of its primitive
  does not give. -/
  | templateArity (primitive : String)
  /-- A bounded loop has an unsupported callback or accumulator. -/
  | unsupportedLoop (primitive : String)
  /-- The rule of a target assumes a statement of its primitive that no vector checks. -/
  | unverifiedRule (primitive statement : String)
  /-- A function of the theory that the binding exports and no vector checks. -/
  | vectorlessFunction (function : Lean.Name)
  /-- The template of the rule of a target holds an expression that names a variable it does not
  bind. -/
  | openTemplate (primitive : String)
  /-- A rule of the translator, by the text of the command that gives it, that no expression that
  the translator reads meets. -/
  | unreadRule (rule : String)
  /-- A word of a vocabulary of the core that no rule of the translator gives a constant. -/
  | ruleless (vocabulary word : String)
  /-- A step of an accumulating map gives the object of a functor whose declaration names its
  fields, where the map takes a pair. -/
  | recordStep (expression : Lean.Expr)
  /-- A morphism of an axiom of a functor has no expression. -/
  | noMorphism (morphism : Lean.Expr)
  /-- An axiom of a functor is no equality. -/
  | noEquality (statement : Lean.Expr)
  /-- An axiom of a functor equates no morphisms. -/
  | noMorphismEquality (statement : Lean.Expr)
  /-- A functor has no instance, as the theory gives no class of functors a counterpart. -/
  | noInstanceClass (name : Lean.Name)
  /-- A functor has no instance, as the theory gives the functor no value. -/
  | valuelessInstance (name : Lean.Name)
  /-- A type has no declaration, as the theory gives it no value. -/
  | valuelessType (name : Lean.Name)
  /-- A functor has no declaration, as the theory gives it no value. -/
  | valuelessFunctor (name : Lean.Name)
  /-- A type constructor has no declaration, as the theory gives it no value. -/
  | valuelessTypeConstructor (name : Lean.Name)
  /-- A bundled structure has no constructor, as the theory gives no class of functors a
  counterpart. -/
  | noConstructorClass (name : Lean.Name)
  /-- A declaration is no type constructor. -/
  | noTypeConstructor (name : Lean.Name)
  /-- A declaration is no curried functor. -/
  | noCurriedFunctor (name : Lean.Name)
  /-- A field of the structure of a curried functor takes no argument of the structure as its
  type. -/
  | unnamedFieldType (name structureName : Lean.Name)
  /-- A field of the structure of a curried functor has no documentation comment, as no clause of
  the attribute on the functor gives it one. -/
  | noClauseFieldComment (field structureName declaration : Lean.Name)
  /-- The structure of a curried functor has no documentation comment, as its clause of the
  attribute on the functor gives none. -/
  | noClauseComment (structureName declaration : Lean.Name)
  /-- A declaration lies in no module of the theory that a test can import. -/
  | noTestModule (name : Lean.Name)
  /-- A test applies an expression that is no morphism. -/
  | noApplicableMorphism (morphism shape : Lean.Expr)
  /-- A test takes apart an expression that is no pair. -/
  | noPair (pair shape : Lean.Expr)
  /-- An expression of a theorem has no expression in a test. -/
  | noTestExpression (expression : Lean.Expr)
  /-- A test zips two streams by a function that is no {name}`Prod.mk`. -/
  | zipWithoutPairs (expression function : Lean.Expr)
  /-- A test takes the first element of a stream that it does not draw. -/
  | undrawnHead (expression : Lean.Expr)
  /-- A test applies a primitive that the target does not implement, for the reason that the rule
  of the target gives. -/
  | unavailablePrimitive (expression : Lean.Expr) (reason : String)
  /-- A function or a binding binds a name that Lean makes up in place of the theory. -/
  | unnamedBinder (expression : Lean.Expr)
  /-- A term takes apart a pair other than the parameter of the function that it opens. -/
  | unboundPattern (expression : Lean.Expr)
  /-- A structure takes a carrier other than the carrier of a structure that a local binds. -/
  | unreadCarrier (expression : Lean.Expr)
  /-- A branch of a choice by a decided proposition uses the proof of the proposition or of its
  negation. -/
  | proofBranch (expression : Lean.Expr)
  /-- A pattern takes the one value of the type of one value apart as a component of a pair. -/
  | unitComponent
  /-- A function or a binding of a term binds a name that strict-mode JavaScript refuses there, a
  reserved word, {lit}`undefined`, {lit}`arguments`, {lit}`eval`, or {lit}`__proto__`, or a name
  that is not its own: a name that the function binds more than once or keeps for itself. -/
  | forbiddenBinder
  /-- A term binds a value or chooses between blocks where its place takes an expression alone. -/
  | boundExpression
  /-- A term writes an integer whose magnitude lies beyond $`2^{53} - 1`, where a number of
  JavaScript no longer holds every integer. -/
  | unsafeInteger (value : Nat)
  /-- A test draws data that hold a function. -/
  | drawnFunctionInData (type : Lean.Expr)
  /-- A test draws a function from another type than a type variable. -/
  | drawnFunction (type : Lean.Expr)
  /-- A test draws a declaration that is no structure of data. -/
  | undrawnDeclaration (name : Lean.Name)
  /-- A test draws a system in another monad than the identity monad. -/
  | drawnMonadicSystem (type : Lean.Expr)
  /-- A test draws a type that has no schema. -/
  | undrawnType (type : Lean.Expr)
  /-- A hypothesis of a theorem is neither an equation nor an inequation. -/
  | noHypothesis (type : Lean.Expr)
  /-- A theorem names a variable that the test takes for a side of the conclusion. -/
  | sideVariable (name : Lean.Name) (binder : String)
  /-- A test draws a system whose structure has several fields that are no types. -/
  | drawnSystemFields (declaration : Lean.Name)
  /-- The conclusion of a theorem is no equation. -/
  | noEquation (equation : Lean.Expr)
  /-- The conclusion of a theorem equates streams of streams. -/
  | streamOfStreams (equation : Lean.Expr)
  /-- The conclusion of a theorem equates streams and the theorem takes several streams. -/
  | severalStreams (equation : Lean.Expr) (name : Lean.Name)
  /-- A module of the theory has no name that a test can import it under. -/
  | noImportName (module : Lean.Name)
  /-- A function of the theory has no value in the environment. -/
  | noBody (name : Lean.Name)
  /-- The definition of a function of the theory opens no function for every parameter of its
  signature. -/
  | bodyParameters (name : Lean.Name)
  /-- A function of the theory takes a stream as its last parameter and a type parameter or a
  parameter by a name that the body that passes the stream on takes for its own. -/
  | reservedName (name : Lean.Name) (reserved : String)
  /-- The program takes other arguments than the directory of a theory and of a source, the word
  {lit}`rules` and the directories of theories, or the word {lit}`conformance` and a directory. -/
  | arguments
  /-- A path that a program writes holds a file that no program of the theory wrote. -/
  | handwrittenFile (path : String)
  /-- A file that a program wrote, among the files that its run looks after, is no file that the
  run writes. -/
  | staleFile (path program : String)
  /-- The manifest of Lake names no tag and no commit of Mathlib, which the register of the
  assumptions names. -/
  | noMathlib
  /-- Reading an expression takes more steps than its fuel allows. -/
  | fuel (expression : Lean.Expr)
  /-- Erasing the operations of the identity monad from the body of a function takes more steps
  than its fuel allows. -/
  | identityFuel (name : Lean.Name)
  /-- Lean synthesizes no instance that a function in a monad takes at a monad it is written at. -/
  | noMonadInstance (name : Lean.Name) (instance_ : Lean.Expr)
  /-- A function in a monad applies an operation of the monad, while the theory gives the monad of
  Effect no counterpart. -/
  | noEffectMonad (name : Lean.Name)

end Translator

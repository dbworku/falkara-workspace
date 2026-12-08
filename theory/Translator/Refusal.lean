/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Lean.Message
public import Translator.Refusal.Reason -- shake: keep

meta import Mathlib.Init -- shake: keep

/-!
# Refusal

The module defines the message that every refusal of the translator renders, beside the refusals of
{module}`Translator.Refusal.Reason`. The refusals of a design of the editor lie in
{lit}`Checker/Refusal`, as the checker links them, and those of the palette in
{lit}`Palette/Refusal`, as the translator writes no palette.

## Implementation Notes

A refusal is data, which renders its message only where it is reported, so a computation that
refuses names the reason by a constructor and the message of every reason stands in one place.

A refusal that names an expression of Lean renders it as a message of Lean, which prints the
expression in the context where the refusal is reported, so a local variable keeps its name and a
long expression breaks over lines as Lean breaks it.
-/

public section

namespace Translator

open Falkara

/-- Gives the message of a refusal. -/
def Refusal.render : Refusal → Lean.MessageData
  | .noComment name => m!"`{name}` has no documentation comment in TypeScript, as the theory \
      never gives it a counterpart in TypeScript."
  | .noFieldComment structureName field => m!"The field `{field}` of `{structureName}` has no \
      documentation comment in TypeScript, as no clause of the command `export_typescript` gives \
      it one."
  | .noDerivedComment name role => m!"`{name}` has no comment of its {role.word} in TypeScript, \
      as its command `export_typescript` gives none under `{role.word}`."
  | .surplusComment name role => m!"`{name}` takes no comment under `{role.word}` in its \
      command `export_typescript`, as the translator derives no {role.word} from the \
      declaration."
  | .foreignCategory type => m!"`{type}` takes a category that is not the category of types, the \
      one category of TypeScript."
  | .noBinder binder => m!"`{binder}` is no binder."
  | .dependentField field => m!"`{field}` has no field in TypeScript, as its type depends on the \
      structure."
  | .noField field => m!"`{field}` is no field of a structure."
  | .typeAppliesNoStructure type => m!"`{type}` applies no structure."
  | .appliesNoStructure name => m!"`{name}` applies no structure."
  | .fieldDependsOnField field => m!"`{field}` has no field in TypeScript, as its type depends on \
      a field whose value is no type."
  | .noType type => m!"`{type}` has no type in TypeScript."
  | .notExported name => m!"`{name}` has no declaration in TypeScript, as the theory never gives \
      it a counterpart in TypeScript."
  | .noIdentityLabel constructor => m!"`{constructor}` has no type lambda in TypeScript, as the \
      theory labels no identity functor."
  | .unexportedTypeLambda constructor name => m!"`{constructor}` has no type lambda in \
      TypeScript, as the theory never gives `{name}` a counterpart in TypeScript."
  | .noTypeLambda constructor => m!"`{constructor}` has no type lambda in TypeScript."
  | .foreignMonadicStream monad => m!"A stream in the monad `{monad}` has no type in TypeScript, \
      as a stream in a monad takes one at the monad of Effect alone."
  | .foreignMonadicResumption monad => m!"A resumption in the monad `{monad}` has no type in \
      TypeScript, as a resumption in a monad takes one at the monad of Effect alone."
  | .noInstanceEquation functor => m!"The instance of `{functor}` has no body in TypeScript, as \
      the rules of the translator give its functor no equation of its action on a morphism."
  | .noInstanceEquality equation => m!"`{equation}` gives no body of an instance, as it is no \
      equality of the action of a functor on a morphism at a value."
  | .noValueEquality equation => m!"`{equation}` gives no value, as it is no equality of a value \
      and a closed term."
  | .noInstanceSample functor => m!"The instance of `{functor}` has no test of its laws, as the \
      rules of the translator give its functor, which takes functors, no sample."
  | .noEquivalence type => m!"`{type}` has no test of the laws of its functor, as two of its \
      values have no comparison in TypeScript."
  | .dependentResult type parameter => m!"`{type}` has no type in TypeScript, as its result \
      depends on its parameter `{parameter}`."
  | .unnamedParameter type => m!"`{type}` has no type in TypeScript, as TypeScript names every \
      parameter and the theory names none."
  | .implicitParameter type parameter => m!"`{type}` has no type in TypeScript, as its parameter \
      `{parameter}` is not explicit."
  | .noFunctorType type => m!"`{type}` is no type of a functor."
  | .noObject functor => m!"`{functor}` has no type in TypeScript, as its definition names no \
      object."
  | .functionSchema type => m!"`{type}` has no schema in TypeScript, as a schema describes data \
      and the type is a function."
  | .noDataSchema name => m!"`{name}` has no schema in TypeScript, as it is neither a structure \
      whose every field takes a schema nor a refinement."
  | .noSchema type => m!"`{type}` has no schema in TypeScript."
  | .noNatural expression reduced => m!"`{expression}` reduces to `{reduced}`, which is no \
      natural number."
  | .noInteger expression reduced => m!"`{expression}` reduces to `{reduced}`, which is no \
      integer."
  | .noBoolean expression reduced => m!"`{expression}` reduces to `{reduced}`, which is no \
      boolean."
  | .noResult expression reduced => m!"`{expression}` reduces to `{reduced}`, which is no \
      result of a computation."
  | .unexportedStructureValue name structureName => m!"`{name}` has no value in TypeScript, as \
      `{structureName}` is no structure that the theory gives a counterpart in TypeScript."
  | .parametricStructureValue structureName => m!"`{structureName}` has no value in TypeScript, \
      as it takes parameters."
  | .noValue name type => m!"`{name}` has no value in TypeScript, as `{type}` has none."
  | .foreignStructureValue name structureName => m!"`{name}` has no value in TypeScript, as \
      `{structureName}` lies in another module, whose constructor the file never imports."
  | .openValue name expression => m!"`{name}` has no value in TypeScript, as `{expression}` holds \
      a variable or a metavariable, which the kernel of Lean never reduces."
  | .irreducible expression => m!"`{expression}` has no value in TypeScript, as the kernel of Lean \
      fails to reduce it."
  | .missingRule part => m!"The rules of the translator give no constant the structural part \
      `{part}`, so the module `Translation.Rules` is missing from the environment."
  | .unsupportedLoop primitive => m!"The loop `{primitive}` requires a first-order callback \
      with the same product layout as its initial state."
  | .templateArity primitive => m!"The rule of the target for `{primitive}` names an argument \
      that the application of the primitive does not give."
  | .unverifiedRule primitive statement => m!"The rule of the target for `{primitive}` assumes \
      that {statement}, and no vector checks it."
  | .vectorlessFunction function => m!"The binding exports the function `{function}`, and no \
      vector checks it, so the function that a target writes from its definition is checked at \
      no value."
  | .openTemplate primitive => m!"The rule of the target for `{primitive}` holds an expression \
      that names a variable it does not bind."
  | .unreadRule rule => m!"The rule `{rule}` meets no expression that the translator reads of the \
      theories and the vectors, so it is used nowhere."
  | .ruleless vocabulary word => m!"No rule of the translator gives a constant the {vocabulary} \
      `{word}`, so it is used nowhere."
  | .recordStep expression => m!"`{expression}` has no expression in TypeScript, as its step gives \
      the object of a functor whose declaration names its fields, where the map takes a pair."
  | .noMorphism morphism => m!"`{morphism}` has no expression in TypeScript."
  | .noEquality statement => m!"`{statement}` has no predicate in TypeScript, as it is no \
      equality."
  | .noMorphismEquality statement => m!"`{statement}` has no predicate in TypeScript, as it \
      equates no morphisms."
  | .noInstanceClass name => m!"`{name}` has no instance in TypeScript, as the theory gives no \
      class of functors a counterpart in TypeScript."
  | .valuelessInstance name => m!"`{name}` has no instance in TypeScript, as the theory gives the \
      functor no value."
  | .valuelessType name => m!"`{name}` has no declaration in TypeScript, as the theory gives the \
      type no value."
  | .valuelessFunctor name => m!"`{name}` has no declaration in TypeScript, as the theory gives \
      the functor no value."
  | .valuelessTypeConstructor name => m!"`{name}` has no declaration in TypeScript, as the theory \
      gives the type constructor no value."
  | .noConstructorClass name => m!"`{name}` has no constructor in TypeScript, as the theory gives \
      no class of functors a counterpart in TypeScript."
  | .noTypeConstructor name => m!"`{name}` is no type constructor."
  | .noCurriedFunctor name => m!"`{name}` is no curried functor."
  | .unnamedFieldType name structureName => m!"`{name}` has no type in TypeScript, as a field of \
      `{structureName}` takes no argument of the structure as its type."
  | .noClauseFieldComment field structureName declaration => m!"The field `{field}` of \
      `{structureName}` has no documentation comment in TypeScript, as no clause of the command \
      `export_typescript` of `{declaration}` gives it one."
  | .noClauseComment structureName declaration => m!"`{structureName}` has no documentation \
      comment in TypeScript, as its clause of the command `export_typescript` of `{declaration}` \
      gives none."
  | .noTestModule name => m!"`{name}` lies in no module of the theory that a test can import."
  | .noApplicableMorphism morphism shape => m!"`{morphism}` is no morphism that a test can apply, \
      as its type reads as `{shape}`."
  | .noPair pair shape => m!"`{pair}` is no pair that a test can take apart, as its type reads as \
      `{shape}`."
  | .noTestExpression expression => m!"`{expression}` has no expression in a test of TypeScript."
  | .zipWithoutPairs expression function => m!"`{expression}` has no expression in a test of \
      TypeScript, as a test zips two streams into pairs alone and `{function}` is no `Prod.mk`."
  | .undrawnHead expression => m!"`{expression}` has no expression in a test of TypeScript, as \
      the first element of a stream that the test does not draw takes an effect."
  | .unavailablePrimitive expression reason => m!"`{expression}` has no expression in a test of \
      TypeScript, as {reason}."
  | .unnamedBinder expression => m!"`{expression}` has no expression in TypeScript, as it binds a \
      name that Lean makes up in place of the theory."
  | .unboundPattern expression => m!"`{expression}` has no expression in TypeScript, as it takes \
      apart a pair other than the parameter of the function that it opens."
  | .unreadCarrier expression => m!"`{expression}` has no expression in TypeScript, as its carrier \
      is no carrier of a structure that a local binds."
  | .proofBranch expression => m!"`{expression}` has no expression in TypeScript, as a branch of \
      the choice uses the proof of its condition, which TypeScript holds no value of."
  | .unitComponent => m!"A pattern has no parameter in TypeScript, as it takes the one value of \
      the type of one value as a component of a pair, which a parameter binds to no name."
  | .forbiddenBinder => m!"A function or a binding has no body in TypeScript, as it binds a name \
      that strict-mode JavaScript refuses there, a reserved word, `undefined`, `arguments`, \
      `eval`, or `__proto__`, or a name that the function binds more than once or keeps for \
      itself."
  | .boundExpression => m!"A term has no expression in TypeScript, as it binds a value or chooses \
      between blocks where its place takes an expression alone."
  | .unsafeInteger value => m!"The integer `{value}` has no literal in TypeScript, as it lies \
      beyond 2^53 - 1, where a number of JavaScript no longer holds every integer."
  | .drawnFunctionInData type => m!"`{type}` has no schema that a test can draw from, as it holds \
      a function where a test draws data alone."
  | .drawnFunction type => m!"`{type}` has no schema that a test can draw from, as a test draws a \
      function from a type variable alone."
  | .undrawnDeclaration name => m!"`{name}` has no schema that a test can draw from."
  | .drawnMonadicSystem type => m!"`{type}` has no schema that a test can draw from, as a test \
      draws a system in the identity monad alone."
  | .undrawnType type => m!"`{type}` has no schema that a test can draw from."
  | .noHypothesis type => m!"`{type}` is no hypothesis that a test can skip the values of."
  | .sideVariable name binder => m!"`{name}` names a variable `{binder}`, which the test takes for \
      a side of the conclusion."
  | .drawnSystemFields declaration => m!"`{declaration}` has no schema that a test can draw from, \
      as a test draws a system of one field that is no type alone."
  | .noEquation equation => m!"`{equation}` is no equation that a test can check."
  | .streamOfStreams equation => m!"`{equation}` is no equation that a test can check, as a test \
      compares a prefix of a stream and no stream of streams."
  | .severalStreams equation name => m!"`{equation}` is no equation that a test can check, as a \
      test compares a prefix as long as the one stream it draws and `{name}` takes several."
  | .noImportName module => m!"`{module}` has no name that a test can import it under."
  | .noBody name => m!"`{name}` has no body in TypeScript, as it has no value in the environment."
  | .bodyParameters name => m!"`{name}` has no body in TypeScript, as its definition opens no \
      function for every parameter of its signature."
  | .reservedName name reserved => m!"`{name}` has no body in TypeScript, as it takes a stream as \
      its last parameter and names a parameter `{reserved}`, which the body takes for its own."
  | .arguments => m!"The translator takes the directory of the theory of a package, such as \
      `Presentation`, and the directory of the source of the package to write the files of \
      TypeScript into, `rules` and the directories of the theories of packages whose reading \
      every rule is to meet, or `conformance` and the directory of the conformance suite to write \
      the tests of the vectors and the register of the assumptions into."
  | .handwrittenFile path => m!"`{path}` is written by hand, as its first line is no header of the \
      translator, of the palette program, or of the design program, so the program leaves it as \
      it is and writes nothing."
  | .staleFile path program => m!"`{path}` is written by {program}, as its first line is its \
      header, and the run writes it no longer, so {program} writes nothing until the file is \
      deleted."
  | .noMathlib => m!"`lake-manifest.json` names no tag and no commit of Mathlib, which the \
      register of the assumptions names."
  | .fuel expression => m!"`{expression}` has no translation, as reading it takes more steps than \
      its depth and the unfoldings of the translator allow."
  | .identityFuel name => m!"`{name}` has no body at the identity monad, as erasing the \
      operations of the monad takes more steps than the depth of the body allows."
  | .noMonadInstance name instance_ => m!"`{name}` has no declaration at a monad it is written \
      at, as Lean synthesizes no instance of `{instance_}`."
  | .noEffectMonad name => m!"`{name}` has no declaration at the monad of Effect, as the theory \
      gives no type constructor of the computations that read requirements and may fail a \
      counterpart."

end Translator

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Checker.Design.Read
public import Lean.Elab.Term.TermElabM
public import Palette.Primitive
public import Translation.Rule

import Lean.Elab.SyntheticMVars
import Lean.Meta.Reduce
import Translator.Lean.Reify

/-!
# Box

The module defines the elaboration of a box of a design of the editor into a term of Lean: the term
that the text of a parameter takes at its type, the term and the type of a box of the constructor of
a bundled structure, built from its carrier and a morphism of the category of types for every other
field, and the function, the arguments, the term, and the type of a box of a function of the theory,
with the box that Lean elaborates and the kernel of Lean checks.

## Implementation Notes

The type of a parameter that depends on an input port, such as the state space of the machine wired
into it, is reduced before the text is elaborated at it, as Lean elaborates a numeral at a pair of
rational numbers and at no state space of a machine. Lean logs the errors of an elaboration rather
than throwing them and gives the text {lit}`sorry`, so a text whose elaboration logs an error or
holds a {lit}`sorry` refuses, and the elaboration of a text runs with the text as its file, which
the messages of Lean point into.

The morphism of the category of types that a function gives is {lit}`TypeCat.ofHom`, which the rules
of the translator erase, so a box of a constructor names it to build a field, and every other
constant that the elaboration builds comes from the declaration of the primitive or from the rules
of the translator.

The elaboration takes the universe level {lit}`0` for every level of a declaration, as the types
that a design names are types of data, such as {name}`Rat`, and the identity monad for a monad that
neither a wire nor a text fixes, such as that of the machine of a function, as a design builds its
systems in the identity monad.
-/

public section

namespace Translator.Lean.Design

open Falkara

/-- An argument of the term of a box: the box whose wire enters it, or a term of its own. -/
inductive Argument where
  /-- The box whose wire enters the input port, by its id. -/
  | wire (box : String)
  /-- A term of the box itself, an implicit argument or the term of the text of a parameter. -/
  | term (term : Lean.Expr)

/-- A box that Lean elaborates and the kernel of Lean checks. -/
structure Checked where
  /-- The id of the box. -/
  box : String
  /-- The name of TypeScript that the program binds the term of the box to. -/
  name : String
  /-- The names of the output ports of the box, which the primitive of the box gives. -/
  outputs : List String
  /-- The function of the term of the box, the declaration of its primitive, the term itself where
  the box is the constructor of a bundled structure, or a function of the terms of the boxes that
  its arguments name. -/
  function : Lean.Expr
  /-- The arguments that the function takes. -/
  arguments : List Argument
  /-- The type of the term. -/
  type : Lean.Expr
  /-- The closed term, which holds the closed term of every box wired into it. -/
  value : Lean.Expr

/-- Gives the names of the binders of a type, in order. -/
def binderNamesOf : Lean.Expr → List Lean.Name
  | .forallE name _ body _ => name :: binderNamesOf body
  | _ => []

/-- Gives the text of an expression as Lean prints it in a design, the declarations of the package
after its namespace, every function by its name, and every function written as
{lit}`fun x ↦ e`. -/
def printedOf (expression : Lean.Expr) : Lean.MetaM String :=
  Lean.withOptions (fun options ↦ (options.setBool `pp.fieldNotation.generalized false).setBool
      `pp.unicode.fun true) do
    return toString (← Lean.Meta.ppExpr expression)

/-- Gives the term that the text of a parameter of a box takes at a type, or refuses with the reason
where Lean cannot parse the text or the elaboration of the text throws, logs an error, or gives a
{lit}`sorry`. -/
def elaborateText (box parameter text : String) (expected : Lean.Expr) :
    Lean.Elab.TermElabM (Except DesignRefusal Lean.Expr) := do
  match Lean.Parser.runParserCategory (← Lean.getEnv) `term text with
  | .error message => return .error (.parameterSyntax box parameter message)
  | .ok syntaxTree =>
    let printedExpected ← printedOf (← Lean.instantiateMVars expected)
    -- The messages of the elaboration of the text alone, apart from those of any other text.
    let saved ← Lean.Core.getMessageLog
    Lean.Core.resetMessageLog
    let elaborated ← withTheReader Lean.Core.Context
        (fun context ↦ { context with fileMap := Lean.FileMap.ofString text }) do
      -- A text that runs out of the heartbeats or the depth of the elaboration refuses as well.
      Lean.tryCatchRuntimeEx
        (do
          let term ← Lean.Elab.Term.elabTermEnsuringType syntaxTree expected
          Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
          return Except.ok (← Lean.instantiateMVars term))
        fun error ↦ return .error (← error.toMessageData.toString)
    let messages ← Lean.Core.getMessageLog
    Lean.Core.setMessageLog saved
    let errors := messages.toList.filter (·.severity == .error)
    match elaborated, errors with
    | .error message, _ => return .error (.parameterType box parameter printedExpected message)
    | .ok _, error :: _ =>
      return .error (.parameterType box parameter printedExpected (← error.data.toString))
    | .ok term, [] =>
      if term.hasSyntheticSorry then
        return .error (.parameterType box parameter printedExpected "Lean gives the text `sorry`.")
      else return .ok term

/-- Gives the expected type of the text of the parameter of a constructor of a bundled structure,
the function of nested parameters into a pair that its type of the palette states, each type a
metavariable of the type parameter that it names, and the number of its nested parameters, or none
where the type is no such function. -/
def constructorTypeOf (rules : List Translation.Rule) (variables : List (String × Lean.Expr)) :
    Palette.TypeTerm → Lean.MetaM (Option (Lean.Expr × Nat))
  | .function [.variable parameter] result => do
    let some domain := variables.lookup parameter | return none
    let some (codomain, depth) ← constructorTypeOf rules variables result | return none
    return some (← Lean.mkArrow domain codomain, depth + 1)
  | .record _ [(_, .variable first), (_, .variable second)]
  | .product (.variable first) (.variable second) => do
    let (some first, some second, product :: _) :=
        (variables.lookup first, variables.lookup second,
          Translation.constantsOf rules (.type .product))
      | return none
    return some (Lean.mkApp2 (Lean.mkConst product [.zero, .zero]) first second, 0)
  | _ => return none

/-- Gives the names of the type parameters that a type of the palette names, each once. -/
def variablesOf : Palette.TypeTerm → List String
  | .variable name => [name]
  | .product first second => (variablesOf first ++ variablesOf second).eraseDups
  | .function [parameter] result => (variablesOf parameter ++ variablesOf result).eraseDups
  | .record _ [(_, first), (_, second)] => (variablesOf first ++ variablesOf second).eraseDups
  | _ => []

/-- Gives the morphism of the category of types that a function of a number of nested parameters
gives, a {lit}`TypeCat.ofHom` for every parameter, each around the function of the next parameter
by the name of its binder, with the function applied to the parameters inside, or the function as
it is where its type takes fewer parameters. -/
def morphismOf (applied : Lean.Expr) : Nat → Lean.MetaM Lean.Expr
  | 0 => return applied.headBeta
  | depth + 1 => do
    let .forallE name domain _ _ ← Lean.Meta.whnf (← Lean.Meta.inferType applied)
      | return applied
    Lean.Meta.withLocalDeclD name domain fun parameter ↦ do
      let inner ← morphismOf (Lean.mkApp applied parameter) depth
      Lean.Meta.mkAppM `TypeCat.ofHom #[← Lean.Meta.mkLambdaFVars #[parameter] inner]

/-- Gives the term and the type of a box of the constructor of a bundled structure: the structure
built from the carrier and from the morphism that the text of its parameter gives for every other
field, or refuses with the reason where a field is no function of nested parameters into a pair,
the text does not elaborate, or a type parameter stays open. -/
def elaborateConstructor (rules : List Translation.Rule) (box : Design.Box)
    (primitive : Palette.Primitive) :
    ExceptT DesignRefusal Lean.Elab.TermElabM (Lean.Expr × Lean.Expr) := do
  let environment ← Lean.getEnv
  let [parameter] := primitive.parameters
    | throwThe DesignRefusal
        (.designConstructor box.id (", ".intercalate (primitive.parameters.map (·.name))))
  -- A metavariable of a type for every type parameter that the parameter names, by its name.
  let variables ← (variablesOf parameter.type).mapM fun name ↦ do
    return (name, ← Lean.Meta.mkFreshExprMVar (some (.sort 1)) (userName := .mkSimple name))
  let some (expected, depth) ← constructorTypeOf rules variables parameter.type
    | throwThe DesignRefusal (.designConstructor box.id parameter.name)
  let function ← ExceptT.mk (elaborateText box.id parameter.name
    ((box.parameters.lookup parameter.name).getD "") expected)
  let variables ← variables.mapM fun (name, metavariable) ↦ do
    return (name, ← Lean.instantiateMVars metavariable)
  if variables.any (·.2.hasMVar) then
    throwThe DesignRefusal
      (.undeterminedType box.id (← printedOf (← Lean.instantiateMVars function)))
  -- The type of the structure, the declaration applied to the type parameters that the text fixes,
  -- the default value of every parameter with one, and the instance of every class.
  let information ← Lean.getConstInfo primitive.declaration
  let declaration := Lean.mkConst primitive.declaration (information.levelParams.map fun _ ↦ .zero)
  let (arguments, binders, _) ← Lean.Meta.forallMetaTelescope (← Lean.Meta.inferType declaration)
  for ((argument, binder), name) in
      (arguments.toList.zip binders.toList).zip (binderNamesOf information.type) do
    let argumentType ← Lean.Meta.inferType argument
    if let some value := variables.lookup name.toString then argument.mvarId!.assign value
    else if let some default := argumentType.getOptParamDefault? then
      argument.mvarId!.assign default
    else if binder.isInstImplicit then
      argument.mvarId!.assign (← Lean.Meta.synthInstance (← Lean.instantiateMVars argumentType))
  let type ← Lean.instantiateMVars (Lean.mkAppN declaration arguments)
  if type.hasMVar then throwThe DesignRefusal (.undeterminedType box.id (← printedOf type))
  -- The structure that the type unfolds to, built by its constructor from its fields.
  let structureType ← Lean.Meta.whnfR type
  let .const structureName levels := structureType.getAppFn
    | throwThe DesignRefusal (.designConstructor box.id parameter.name)
  unless Lean.isStructure environment structureName do
    throwThe DesignRefusal (.designConstructor box.id parameter.name)
  let constructor := Lean.getStructureCtor environment structureName
  let fields ← (Lean.getStructureFields environment structureName).toList.mapM fun field ↦ do
    let name := Source.fieldNameOf environment structureName field
    if let some carrier := variables.lookup name then return carrier
    else if name == parameter.name then morphismOf function depth
    else throwThe DesignRefusal (.designConstructor box.id name)
  let value := Lean.mkAppN (Lean.mkConst constructor.name levels)
    (structureType.getAppArgs ++ fields.toArray)
  unless ← Lean.Meta.isDefEq (← Lean.Meta.inferType value) type do
    throwThe DesignRefusal (.designConstructor box.id parameter.name)
  return (← Lean.instantiateMVars value, type)

/-- Gives the function, the arguments, the term, and the type of a box of a function of the theory:
the declaration applied to the term of the box of every wire that enters an input port, which
fixes its type parameters, and to the term of the text of every parameter, or refuses with the
reason where a wire carries a type that its port does not take, a text does not elaborate, or a
type parameter stays open. A monad that no wire fixes is the identity monad. -/
def elaborateFunction (rules : List Translation.Rule) (box : Design.Box)
    (primitive : Palette.Primitive) (wired : List (String × Checked))
    (valueOf : Value → Except String (Lean.Expr × Lean.Expr)) :
    ExceptT DesignRefusal Lean.Elab.TermElabM
      (Lean.Expr × List Argument × Lean.Expr × Lean.Expr) := do
  let information ← Lean.getConstInfo primitive.declaration
  let function := Lean.mkConst primitive.declaration (information.levelParams.map fun _ ↦ .zero)
  let (arguments, binders, _) ← Lean.Meta.forallMetaTelescope (← Lean.Meta.inferType function)
  let names := binderNamesOf information.type
  -- The argument of every explicit binder by the name of the binder.
  let explicit := ((names.zip arguments.toList).zip binders.toList).filterMap fun
    | ((name, argument), binder) => if binder.isExplicit then some (name.toString, argument)
      else none
  -- Every wire fixes the type parameters that the type of its port names.
  for (port, source) in wired do
    let some argument := explicit.lookup port | throwThe DesignRefusal (.unknownPort box.id port)
    let expected ← Lean.instantiateMVars (← Lean.Meta.inferType argument)
    unless ← Lean.Meta.isDefEq expected source.type do
      throwThe DesignRefusal (.wireMismatch box.id port (← printedOf source.type)
        (← printedOf (← Lean.instantiateMVars expected)))
    argument.mvarId!.assign source.value
  -- A monad that no wire fixes, such as that of the machine of a function, is the identity monad.
  if let some identity := (Translation.constantsOf rules (.type .identity)).head? then
    for argument in arguments do
      if !(← argument.mvarId!.isAssigned) &&
          isTypeConstructorType (← Lean.instantiateMVars (← Lean.Meta.inferType argument)) then
        argument.mvarId!.assign (Lean.mkConst identity [.zero])
  -- The metavariables of the input ports, which the type of a parameter depends on.
  let ports := (wired.filterMap fun (port, _) ↦ explicit.lookup port).map (·.mvarId!)
  for parameter in primitive.parameters do
    let some argument := explicit.lookup parameter.name
      | throwThe DesignRefusal (.missingParameter box.id parameter.name)
    let declared ← Lean.Meta.inferType argument
    let expected ← Lean.instantiateMVars declared
    let expected ← if (declared.findMVar? (ports.contains ·)).isSome then
        Lean.Meta.reduce expected (skipTypes := false)
      else pure expected
    -- A value takes its term by the grammar, and a text by the elaboration.
    let refusal := DesignRefusal.parameterType box.id parameter.name (← printedOf expected)
    let term ← match (box.values.lookup parameter.name).map valueOf with
      | some (.ok (term, _)) => pure term
      | some (.error reason) => throwThe DesignRefusal (refusal reason)
      | none => ExceptT.mk (elaborateText box.id parameter.name
          ((box.parameters.lookup parameter.name).getD "") expected)
    unless ← Lean.Meta.isDefEq argument term do
      throwThe DesignRefusal (.parameterType box.id parameter.name (← printedOf expected)
        "Lean gives the text another type.")
  for (argument, binder) in arguments.toList.zip binders.toList do
    if binder.isInstImplicit && !(← argument.mvarId!.isAssigned) then
      argument.mvarId!.assign
        (← Lean.Meta.synthInstance (← Lean.instantiateMVars (← Lean.Meta.inferType argument)))
  let value ← Lean.instantiateMVars (Lean.mkAppN function arguments)
  let type ← Lean.instantiateMVars (← Lean.Meta.inferType value)
  if value.hasMVar || type.hasMVar then
    throwThe DesignRefusal (.undeterminedType box.id (← printedOf value))
  let termArguments ← ((names.zip arguments.toList).zip binders.toList).mapM
    fun ((name, argument), binder) ↦ do
      match binder.isExplicit, wired.lookup name.toString with
      | true, some source => return Argument.wire source.box
      | _, _ => return Argument.term (← Lean.instantiateMVars argument)
  return (function, termArguments, value, type)

end Translator.Lean.Design

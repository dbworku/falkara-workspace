/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Lean.Elab.Term.TermElabM
public import Translator.Core.Design
public import Checker.Design.Diagnostics
public import Translator.Lean.Elaborate.Type
public import Translator.Lean.Tree.Term
public import Translator.Target.Palette.Primitive

import Lean.Elab.SyntheticMVars
import Lean.Meta.Reduce
import Translator.Lean.Elaborate.Term
import Translator.Lean.Evaluate
import Translator.Lean.Reify
import Translator.Lean.Reify.Term

/-!
# Design

The module defines the elaboration of a design of the editor into terms of Lean, box by box, which
the kernel of Lean checks, and the design of the core that the checked terms take. A box is the
declaration of its primitive applied to its arguments: every input port takes the term of the box
whose wire enters it, which fixes the type parameters of the declaration by unification, and every
parameter takes its text, which Lean parses and elaborates at the type that the wires fix, or, in
a diagram of signals, its value, whose term the grammar of the wiring of machines gives. A box of
the constructor of a bundled structure builds the structure from its carrier and a morphism of the
category of types for every other field, which the text of its parameter gives as a function of
nested parameters into a pair. The kernel of Lean checks the closed term of every box, and the
evaluation computes the first elements of every box whose term is a stream, which the program of
the design is checked against.

## Implementation Notes

The boxes are elaborated in an order where every box follows the boxes wired into it, and a box
whose wire leaves a box that Lean refuses is left out without a refusal of its own, as the refusal
of the other box names the fault.

A box takes the closed term of every box wired into it, so the kernel checks a closed term and the
text of a parameter is elaborated where no box is a local, as only a wire passes a box. The term of
a box in the core names every box wired into it by the local that binds the term of the box
instead, as the program binds the term of every box once.

The type of a parameter that depends on an input port, such as the state space of the machine
wired into it, is reduced before the text is elaborated at it, as Lean elaborates a numeral at a
pair of rational numbers and at no state space of a machine. Lean logs the errors of an elaboration
rather than throwing them and gives the text `sorry`, so a text whose elaboration logs an error or
holds a `sorry` refuses, and the elaboration of a text runs with the text as its file, which the
messages of Lean point into.

The morphism of the category of types that a function gives is `TypeCat.ofHom`, which the rules
of the translator erase, so a box of a constructor names it to build a field, and every other
constant that the elaboration builds comes from the declaration of the primitive or from the rules
of the translator.

The elaboration takes the universe level `0` for every level of a declaration, as the types that a
design names are types of data, such as `Rat`, and the identity monad for a monad that neither a
wire nor a text fixes, such as that of the machine of a function, as a design builds its systems in
the identity monad.
-/

public section

namespace Translator.Lean.Design

open Falkara

/-- Enables the initializers of the imported modules, as `enableInitializers` does. -/
unsafe def enableInitializersUnsafe : IO Unit := Lean.enableInitializersExecution

/-- Enables the initializers of the imported modules, which the parser of the terms of Lean takes
the notations of the theory and of Mathlib from, before the program imports them. -/
@[implemented_by enableInitializersUnsafe]
opaque enableInitializers : IO Unit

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

/-- What Lean makes of a design: the refusals in the order that the elaboration meets them, the
type and the term of every box that the kernel of Lean checks, as Lean prints them, and the design
of the core that the boxes with a term of the core take. -/
structure Outcome where
  /-- The refusals of the design. -/
  refusals : List DesignRefusal
  /-- The type of every checked box, by the id of the box. -/
  types : List (String × String)
  /-- The term of every checked box with a term of the core, by the id of the box, which names
  every box wired into it by its name. -/
  terms : List (String × String)
  /-- The design of the core of the boxes with a term of the core. -/
  design : Core.Design
  /-- The run of a diagram of signals that Lean accepts, none for a design. -/
  run : Option Design.Run := none

/-- Gives the name of TypeScript that the term of a box binds to, the words of its id between
hyphens in camel case, such as `box1` for `box-1`, where the words give a name that is no reserved
word of JavaScript. -/
def nameOf? (id : String) : Option String :=
  let name := TypeScript.camelCaseOf ((id.splitOn "-").filter (!·.isEmpty))
  match name.toList with
  | first :: rest =>
    if (first.isAlpha || first == '_' || first == '$') &&
        rest.all (fun character ↦ character.isAlphanum || character == '_' || character == '$') &&
        !TypeScript.reservedWords.contains name then some name
    else none
  | [] => none

/-- Gives the names of the binders of a type, in order. -/
def binderNamesOf : Lean.Expr → List Lean.Name
  | .forallE name _ body _ => name :: binderNamesOf body
  | _ => []

/-- Gives every closed type that a term may name where a target cannot infer it: the type of every
parameter of a function, and every argument of an application, which holds the carrier of every
structure that the term builds. -/
def candidateTypesOf : Lean.Expr → List Lean.Expr
  | .lam _ domain body _ => domain :: candidateTypesOf body
  | .app function argument => candidateTypesOf function ++ argument :: candidateTypesOf argument
  | .letE _ _ value body _ => candidateTypesOf value ++ candidateTypesOf body
  | .mdata _ inner => candidateTypesOf inner
  | _ => []

/-- Gives the text of an expression as Lean prints it in a design, the declarations of the package
after its namespace, every function by its name, and every function written as `fun x ↦ e`. -/
def printedOf (expression : Lean.Expr) : Lean.MetaM String :=
  Lean.withOptions (fun options ↦ (options.setBool `pp.fieldNotation.generalized false).setBool
      `pp.unicode.fun true) do
    return toString (← Lean.Meta.ppExpr expression)

/-- Gives the term that the text of a parameter of a box takes at a type, or refuses with the reason
where Lean cannot parse the text or the elaboration of the text throws, logs an error, or gives a
`sorry`. -/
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
gives, a `TypeCat.ofHom` for every parameter, each around the function of the next parameter by the
name of its binder, with the function applied to the parameters inside, or the function as it is
where its type takes fewer parameters. -/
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

/-- Gives the checked box that a box takes, or none where a wire into it leaves a box that Lean
refuses, or refuses with the reason where its primitive is unknown, a port is unknown, an input
port takes no wire, a parameter has no text, the elaboration refuses, or the kernel of Lean refuses
its term. -/
def checkedOf (rules : List Translation.Rule)
    (primitives : List (String × Except String Palette.Primitive)) (design : Design)
    (checked : List Checked) (box : Design.Box)
    (valueOf : Value → Except String (Lean.Expr × Lean.Expr) := fun _ ↦
      .error "A design takes the texts of its parameters.") :
    ExceptT DesignRefusal Lean.Elab.TermElabM (Option Checked) := do
  let wires := design.wires.filter (·.to.box == box.id)
  -- The box that every wire into the box leaves, which Lean checks before the box.
  let some sources := wires.mapM fun wire ↦ (checked.find? (·.box == wire.from.box)).map (wire, ·)
    | return none
  let some name := nameOf? box.id
    | throwThe DesignRefusal (.untranslatable box.id s!"`{box.id}` gives no name of TypeScript.")
  if checked.any (·.name == name) then
    throwThe DesignRefusal
      (.untranslatable box.id s!"`{box.id}` gives the name `{name}` of another box.")
  let primitive ← match primitives.lookup box.primitive with
    | some (.ok primitive) => pure primitive
    | some (.error reason) => throwThe DesignRefusal (.untranslatable box.id reason)
    | none => throwThe DesignRefusal (.unknownPrimitive box.id box.primitive)
  for (wire, source) in sources do
    unless source.outputs.contains wire.from.port do
      throwThe DesignRefusal (.unknownPort wire.from.box wire.from.port)
    unless primitive.inputs.any (·.name == wire.to.port) do
      throwThe DesignRefusal (.unknownPort box.id wire.to.port)
  for input in primitive.inputs do
    unless wires.any (·.to.port == input.name) do
      throwThe DesignRefusal (.missingInput box.id input.name)
  for parameter in primitive.parameters do
    if ((box.parameters.lookup parameter.name).getD "").toList.all Char.isWhitespace &&
        (box.values.lookup parameter.name).isNone then
      throwThe DesignRefusal (.missingParameter box.id parameter.name)
  let wired := sources.map fun (wire, source) ↦ (wire.to.port, source)
  -- A primitive whose declaration is a type is the constructor of the structure that it unfolds to.
  let isType ← (Lean.Meta.forallTelescope (← Lean.getConstInfo primitive.declaration).type
    fun _ result ↦ return result.isSort : Lean.MetaM Bool)
  let (function, arguments, value, type) ← if isType then do
      let (value, type) ← elaborateConstructor rules box primitive
      pure (value, [], value, type)
    else elaborateFunction rules box primitive wired valueOf
  match Lean.Kernel.check (← Lean.getEnv) {} value with
  | .ok _ => return some {
      box := box.id, name, outputs := primitive.outputs.map (·.name), function, arguments, type,
      value }
  | .error error =>
    throwThe DesignRefusal
      (.kernelRefusal box.id (← (error.toMessageData (← Lean.getOptions)).toString))

/-- Gives the type of the core that a closed type of Lean takes, or none where it takes none. -/
def coreTypeOf (context : Elaborate.Context) (packageNamespace : Lean.Name) (type : Lean.Expr) :
    Lean.MetaM (Option Core.TypeTerm) := do
  if type.hasFVar || type.hasMVar || type.hasLooseBVars then return none
  unless ← Lean.Meta.isType type do return none
  tryCatch
    (do
      let tree ← reify { rules := context.rules, packageNamespace, target := none } (fuelOf type)
        type
      return (tree.toType context).toOption)
    fun _ ↦ return none

/-- Gives every local that a tree of a term names by its name, as the reading of the term binds
them, so that a refusal of the tree prints every local by its name once the reading has left its
binders. -/
def boundOf : Nat → TermTree → List (Lean.FVarId × String)
  | 0, _ => []
  | fuel + 1, tree => match tree with
    | .bound name (.fvar bound) => [(bound, name)]
    | .bound .. | .literal .. | .text .. | .other _ => []
    | .apply _ _ arguments _ _ => arguments.flatMap fun | .mk argument _ => boundOf fuel argument
    | .call function arguments _ => boundOf fuel function ++ arguments.flatMap (boundOf fuel)
    | .lambda _ _ _ body _ => boundOf fuel body
    | .bind _ value body _ => boundOf fuel value ++ boundOf fuel body
    | .destructure pair _ _ _ body _ => boundOf fuel pair ++ boundOf fuel body

/-- Gives the binding of the core that the term of a checked box takes, where the boxes wired into
it are locals by the names of their bindings, or refuses with the reason where the term has no term
of the core. -/
def bindingOf (context : Elaborate.Context) (packageNamespace : Lean.Name)
    (unavailable : Core.Primitive → Option String) (locals : List (String × Lean.Expr))
    (checked : Checked) : Lean.MetaM (Except DesignRefusal (Core.Design.Binding × String)) := do
  let some arguments := checked.arguments.mapM fun
      | .wire box => locals.lookup box
      | .term term => some term
    | return .error (.untranslatable checked.box s!"A box wired into `{checked.box}` has no term.")
  -- A function of the terms of the boxes that the arguments name takes the locals of the boxes.
  let term := (Lean.mkAppN checked.function arguments.toArray).headBeta
  let printed ← printedOf term
  tryCatch
    (do
      let tree ← reifyTerm context.rules packageNamespace (fuelOf term) (some checked.type) term
      let types ← (candidateTypesOf term).eraseDups.filterMapM fun type ↦ do
        return (← coreTypeOf context packageNamespace type).map (type, ·)
      let fuel := tree.source.approxDepth.toNat + unfoldingDepth
      match tree.toTerm { rules := context.rules, streams := [], unavailable, types } fuel with
      | .ok core => return .ok ({ box := checked.box, name := checked.name, term := core }, printed)
      | .error refusal =>
        -- The locals of the reading, which the refusal prints by their names.
        let locals := (boundOf fuel tree).foldl (init := ← Lean.getLCtx)
          fun locals (fvar, name) ↦
            if locals.contains fvar then locals
            else locals.mkLocalDecl fvar (.mkSimple name) (.sort 0)
        Lean.Meta.withLCtx locals (← Lean.Meta.getLocalInstances) do
          return .error (.untranslatable checked.box
            (← (← Lean.addMessageContext refusal.render).toString)))
    fun error ↦ return .error (.untranslatable checked.box (← error.toMessageData.toString))

/-- Gives the check of a checked box whose term is a stream or a sequence, the values of its first
five elements that the kernel of Lean computes, none for every other box, or refuses with the
reason where an element has no value. -/
def checkOf (rules : List Translation.Rule) (packageNamespace : Lean.Name) (checked : Checked) :
    Lean.MetaM (Except DesignRefusal (Option Core.Design.Check)) := do
  let isStream := match checked.type with
    | .app (.const former _) _ => Translation.formerOf? rules former == some .stream ||
        Translation.formerOf? rules former == some .sequence
    | _ => false
  if !isStream then return .ok none
  match Evaluate.prefixOf (← Lean.getEnv) packageNamespace (.mkSimple checked.box) unfoldingDepth
      checked.type checked.value 5 with
  | .ok values => return .ok (some { box := checked.box, name := checked.name, values })
  | .error refusal => return .error (.untranslatable checked.box
      (← (← Lean.addMessageContext refusal.render).toString))

/-- Gives what Lean makes of the checked boxes of a design, each under a local that binds its term
to its name for the boxes after it, by the locals of the boxes before it. -/
def outcomeOf (context : Elaborate.Context) (packageNamespace : Lean.Name)
    (unavailable : Core.Primitive → Option String) (name : String)
    (locals : List (String × Lean.Expr)) : List Checked → Lean.MetaM Outcome
  | [] => return {
      refusals := []
      types := []
      terms := []
      design := { name, bindings := [], checks := [] } }
  | checked :: rest => do
    let binding ← bindingOf context packageNamespace unavailable locals checked
    let check ← checkOf context.rules packageNamespace checked
    let type ← printedOf checked.type
    Lean.Meta.withLetDecl (.mkSimple checked.name) checked.type checked.value fun bound ↦ do
      let outcome ← outcomeOf context packageNamespace unavailable name
        ((checked.box, bound) :: locals) rest
      let (refusals, terms, bindings) := match binding with
        | .ok (binding, printed) => ([], [(checked.box, printed)], [binding])
        | .error refusal => ([refusal], [], [])
      let (refusals, checks) := match check with
        | .ok check => (refusals, check.toList)
        | .error refusal => (refusals ++ [refusal], [])
      return {
        refusals := refusals ++ outcome.refusals
        types := (checked.box, type) :: outcome.types
        terms := terms ++ outcome.terms
        design := {
          name
          bindings := bindings ++ outcome.design.bindings
          checks := checks ++ outcome.design.checks } }

/-- Gives what Lean makes of a design, given the context of a translation into the core, the
namespace of the package, the reason why the target does not implement a primitive, where it does
not, and the primitive of every name that a box of the design names, or the reason why the
primitive has none. -/
def elaborate (context : Elaborate.Context) (packageNamespace : Lean.Name)
    (unavailable : Core.Primitive → Option String)
    (primitives : List (String × Except String Palette.Primitive)) (design : Design) :
    Lean.MetaM Outcome :=
  -- The names of the package read and print after its namespace.
  withTheReader Lean.Core.Context (fun core ↦ { core with currNamespace := packageNamespace }) do
  Lean.Elab.Term.TermElabM.run' do
    let (ordered, cyclic) := design.orderOf
    let (refusals, checked) ← ordered.foldlM (init := ([], [])) fun (refusals, checked) box ↦ do
      match ← (checkedOf context.rules primitives design checked box).run with
      | .ok (some box) => return (refusals, checked ++ [box])
      | .ok none => return (refusals, checked)
      | .error refusal => return (refusals ++ [refusal], checked)
    let cycle := if cyclic.isEmpty then [] else [DesignRefusal.cyclicDesign (cyclic.map (·.id))]
    let outcome ← outcomeOf context packageNamespace unavailable design.name [] checked
    return { outcome with refusals := refusals ++ cycle ++ outcome.refusals }

end Translator.Lean.Design

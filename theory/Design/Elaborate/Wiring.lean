/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Design.Elaborate

import Checker.Image
import Lean.Meta.Reduce
import Palette.Grammar
import Palette.Operation
import Translator.Lean.Reify

/-!
# Wiring

The module defines the run of a diagram of signals: the elaboration of its leaves and of the
streams of its inputs, the compilation of the diagram into a term of the grammar of the wiring of
machines, the elaboration of the initial value of every delay at the type that the compilation
gives it, and the term of Lean of the machine of the diagram, of the state that it starts from, of
the stream of its inputs, and of its outputs, which the kernel of Lean checks, and the design of the
core that the leaves and these four take as bindings, {lit}`machine`, {lit}`state`, {lit}`inputs`,
and {lit}`outputs`, the outputs checked against the first values that the kernel of Lean computes,
and the run of the diagram, which the checker gives as well.

## Implementation Notes

A leaf is a box of a primitive of the palette that takes no input port and gives a Mealy machine,
such as the constructor of a Mealy machine or the machine of a function, and is elaborated as a box
of a design is, alone, or a box of an operation, whose machine applies the function of Mathlib of
the operation to the two components of its input, as the checker builds it. Its state is the text
or the value of its parameter {lit}`state` at its state space, or the one value of the type of one
value where the state space is that type and the box gives neither. The types of a leaf are those of
the machine of a function at the identity monad that its type unifies with, as every Mealy machine
at the identity monad is one at a pair of types. A parameter, the stream of an input, and the
initial value of a delay take a value in place of a text, and so does the value of a constant, which
takes its type from its value, whose term the grammar gives, as the checker gives it.

The grammar is the one of {module}`Palette.Grammar`, which the image of the checker holds as well,
so the checker and the program {lit}`design` build the same terms.

The run takes its first values by the reading of the checker, {name}`Translator.Image.valueOf`, so
that the first values of the run that the program {lit}`design` writes are the ones that the
checker gives.

The term of the machine in the core names every leaf by the local that binds the term of the leaf,
as the program binds the term of every leaf once, while the kernel of Lean checks the closed term.
-/

public section

namespace Translator.Lean.Design.Wiring

open Falkara

/-- Gives a refusal of a design that a refusal of the compiler takes, every type as Lean prints
it. -/
def refusalOf : Wiring.Refusal → Lean.MetaM DesignRefusal
  | .design refusal => pure refusal
  | .wireMismatch box port actual expected => do
    return .wireMismatch box port (← printedOf actual) (← printedOf expected)
  | .notAPair box port type => return .notAPair box port (← printedOf type)

/-- Tells whether the text of a parameter of a box is missing, as a parameter without a text or
with blanks alone is. -/
def isBlank (text : Option String) : Bool :=
  (text.getD "").toList.all Char.isWhitespace

/-- Gives the term of the value of a parameter of a box at a type, or refuses with the reason where
the value has none or has another type. -/
def valueTermOf (grammar : Wiring.Grammar) (box : Design.Box) (parameter : String)
    (expected : Lean.Expr) (value : Value) :
    ExceptT DesignRefusal Lean.Elab.TermElabM Lean.Expr := do
  match grammar.valueOf value with
  | .error reason =>
    throwThe DesignRefusal (.parameterType box.id parameter (← printedOf expected) reason)
  | .ok (term, type) =>
    unless type == expected do
      throwThe DesignRefusal (.parameterType box.id parameter (← printedOf expected)
        s!"The value is of `{← printedOf type}`.")
    return term

/-- Gives the checked box of a leaf, the types of its machine, and its state, or refuses with the
reason where Lean refuses the box, the box gives no Mealy machine, or its state has no text and no
value. -/
def leafOf (rules : List Translation.Rule) (grammar : Wiring.Grammar)
    (primitives : List (String × Except String Palette.Primitive)) (box : Design.Box) :
    ExceptT DesignRefusal Lean.Elab.TermElabM (Checked × Wiring.Leaf × Lean.Expr) := do
  let noMachine := DesignRefusal.untranslatable box.id s!"`{box.id}` gives no Mealy machine."
  -- An operation is the machine of the function that applies its term to the components of its
  -- input, the right-nested pair of its operands, upon a state that holds nothing, as the checker
  -- builds it.
  if let some name := Wiring.operationOf? box.primitive then
    let some operation := Palette.operations.find? (·.name == name)
      | throwThe DesignRefusal (.unknownPrimitive box.id box.primitive)
    let term ← operation.termOf grammar.rational grammar.boolean
    let some (ports, value) := Wiring.operandsOf term (← Lean.Meta.inferType term)
      | throwThe DesignRefusal noMachine
    let some bindingName := nameOf? box.id
      | throwThe DesignRefusal
          (.untranslatable box.id s!"`{box.id}` gives no name of TypeScript.")
    let (some input, some machine) := (grammar.productOf (ports.map (·.2)),
        grammar.operationOf term (ports.map (·.2)) value)
      | throwThe DesignRefusal noMachine
    let checked : Checked := {
      box := box.id, name := bindingName, outputs := ["output"], function := machine,
      arguments := [], type := ← Lean.Meta.inferType machine, value := machine }
    return (checked, { input, output := value, state := grammar.unit }, grammar.unitValue)
  -- The box alone, as a leaf takes no wire into a port of its primitive.
  let some checked ← checkedOf rules primitives { name := "", boxes := [box], wires := [] } [] box
      grammar.valueOf
    | throwThe DesignRefusal noMachine
  -- The types of the machine, those of the machine of a function at the identity monad whose type
  -- the type of the box unifies with.
  let input ← Lean.Meta.mkFreshExprMVar (some (.sort (.succ .zero)))
  let output ← Lean.Meta.mkFreshExprMVar (some (.sort (.succ .zero)))
  let .forallE _ _ machineType _ ←
      Lean.Meta.whnf (← Lean.Meta.inferType (Lean.mkApp2 grammar.ofFunction input output).headBeta)
    | throwThe DesignRefusal noMachine
  unless ← Lean.Meta.isDefEq machineType checked.type do throwThe DesignRefusal noMachine
  -- The state space, the carrier of the bundled structure of the machine.
  let some structureName ← bundledOf (← Lean.Meta.whnfR checked.type)
    | throwThe DesignRefusal noMachine
  let fields := (Lean.getStructureFields (← Lean.getEnv) structureName).toList
  let some carrier ← fields.findSomeM? fun field ↦ do
      let projection ← Lean.Meta.mkProjection checked.value field
      if (← Lean.Meta.whnfR (← Lean.Meta.inferType projection)).isSort then
        return some (← Lean.instantiateMVars (← Lean.Meta.whnf projection))
      return none
    | throwThe DesignRefusal noMachine
  let state ← match isBlank (box.parameters.lookup "state"), box.values.lookup "state" with
    | true, none =>
      if carrier == grammar.unit then pure grammar.unitValue
      else throwThe DesignRefusal (.missingParameter box.id "state")
    | true, some value => valueTermOf grammar box "state" carrier value
    | false, _ => ExceptT.mk (elaborateText box.id "state" ((box.parameters.lookup "state").getD "")
      (← Lean.Meta.reduce carrier (skipTypes := false)))
  let leaf : Wiring.Leaf := {
    input := ← Lean.instantiateMVars input
    output := ← Lean.instantiateMVars output
    state := carrier }
  return (checked, leaf, state)

/-- Gives the stream of an input box with the type of its elements, or refuses with the reason where
its stream has no text and no value, does not elaborate, is no stream, or leaves the type of its
elements open. -/
def inputOf (rules : List Translation.Rule) (grammar : Wiring.Grammar) (box : Design.Box) :
    ExceptT DesignRefusal Lean.Elab.TermElabM (Lean.Expr × Lean.Expr) := do
  let some stream := (Translation.constantsOf rules (.type .stream)).head?
    | throwThe DesignRefusal (.untranslatable box.id "No rule of the translator names the streams.")
  if let (true, some value) := (isBlank (box.parameters.lookup "inputs"),
      box.values.lookup "inputs") then
    let refusal := DesignRefusal.parameterType box.id "inputs" "a stream"
    match grammar.valueOf value with
    | .ok (term, .app _ element) => return (term, element)
    | .ok _ => throwThe DesignRefusal (refusal "The value is no stream.")
    | .error reason => throwThe DesignRefusal (refusal reason)
  if isBlank (box.parameters.lookup "inputs") then
    throwThe DesignRefusal (.missingParameter box.id "inputs")
  let element ← Lean.Meta.mkFreshExprMVar (some (.sort (.succ .zero)))
  let value ← ExceptT.mk (elaborateText box.id "inputs"
    ((box.parameters.lookup "inputs").getD "") (Lean.mkApp (Lean.mkConst stream [.zero]) element))
  let element ← Lean.instantiateMVars element
  if element.hasMVar then throwThe DesignRefusal (.undeterminedType box.id (← printedOf value))
  return (value, element)

/-- Gives the value of a constant box with its type, or refuses with the reason where its value has
no text and no value, does not elaborate, or leaves its type open. -/
def constantOf (grammar : Wiring.Grammar) (box : Design.Box) :
    ExceptT DesignRefusal Lean.Elab.TermElabM (Lean.Expr × Lean.Expr) := do
  if let (true, some value) := (isBlank (box.parameters.lookup "value"),
      box.values.lookup "value") then
    match grammar.valueOf value with
    | .ok term => return term
    | .error reason => throwThe DesignRefusal (.parameterType box.id "value" "a value" reason)
  if isBlank (box.parameters.lookup "value") then
    throwThe DesignRefusal (.missingParameter box.id "value")
  let type ← Lean.Meta.mkFreshExprMVar (some (.sort (.succ .zero)))
  let value ← ExceptT.mk (elaborateText box.id "value" ((box.parameters.lookup "value").getD "")
    type)
  let type ← Lean.instantiateMVars type
  if type.hasMVar then throwThe DesignRefusal (.undeterminedType box.id (← printedOf value))
  return (value, type)

/-- Gives the checked boxes of a diagram of signals, its leaves and the bindings {lit}`machine`,
{lit}`state`, {lit}`inputs`, and {lit}`outputs`, and its run, or refuses with the reasons. -/
def bindingsOf (rules : List Translation.Rule)
    (primitives : List (String × Except String Palette.Primitive)) (behavior : Option Lean.Name)
    (design : Design) :
    ExceptT (List DesignRefusal) Lean.Elab.TermElabM (List Checked × Design.Run) := do
  let some behavior := behavior
    | throwThe (List DesignRefusal)
        [.untranslatable "outputs" "The palette has no behavior of a Mealy machine."]
  let some grammar ← Palette.grammarOf rules behavior
    | throwThe (List DesignRefusal) [.untranslatable design.name "The rules of the translator \
        give no grammar of the wiring of machines."]
  -- The leaves and the inputs, every refusal of every box before any compilation.
  let isLeaf := fun (box : Design.Box) ↦ (Wiring.operationOf? box.primitive).isSome ||
    match primitives.lookup box.primitive with
    | some (.ok primitive) =>
      primitive.inputs.isEmpty && primitive.outputs.map (·.name) == ["machine"]
    | _ => false
  let leaves ← (design.boxes.filter isLeaf).mapM fun box ↦ do
    return (box.id, ← (leafOf rules grammar primitives box).run)
  let inputs ← (design.boxes.filter (·.primitive == "Wiring.input")).mapM fun box ↦ do
    return (box.id, ← (inputOf rules grammar box).run)
  let constants ← (design.boxes.filter (·.primitive == "Wiring.constant")).mapM fun box ↦ do
    return (box.id, ← (constantOf grammar box).run)
  let refusals := (leaves.filterMap fun (_, result) ↦ match result with
      | .error refusal => some refusal
      | .ok _ => none) ++
    (inputs.filterMap fun (_, result) ↦ match result with
      | .error refusal => some refusal
      | .ok _ => none) ++
    constants.filterMap fun (_, result) ↦ match result with
      | .error refusal => some refusal
      | .ok _ => none
  unless refusals.isEmpty do throwThe (List DesignRefusal) refusals
  let leaves := leaves.filterMap fun (id, result) ↦ result.toOption.map (id, ·)
  let inputs := inputs.filterMap fun (id, result) ↦ result.toOption.map (id, ·)
  let types : Wiring.Leaves := {
    machines := leaves.map fun (id, _, leaf, _) ↦ (id, leaf)
    inputs := inputs.map fun (id, _, element) ↦ (id, element)
    -- The ports of every operation, each with the type of its operand, as the operation states
    -- them.
    operations := design.boxes.filterMap fun box ↦ do
      let name ← Wiring.operationOf? box.primitive
      let operation ← Palette.operations.find? (·.name == name)
      return (box.id, operation.ports.map fun (port, operand) ↦
        (port, operand.typeOf grammar.rational grammar.boolean))
    constants := constants.filterMap fun (id, result) ↦ result.toOption.map (id, ·) }
  let compiled ← match Wiring.compile grammar types design with
    | .ok compiled => pure compiled
    | .error refusal => throwThe (List DesignRefusal) [← refusalOf refusal]
  -- The initial value of every delay at the type that the compilation gives it.
  let initials ← compiled.delays.mapM fun (id, type) ↦ do
    let box := design.boxes.find? (·.id == id)
    let text := box.bind (·.parameters.lookup "initial")
    match isBlank text, box, box.bind (·.values.lookup "initial") with
    | true, some box, some value =>
      return (id, ← (valueTermOf grammar box "initial" type value).run)
    | true, _, _ => return (id, Except.error (DesignRefusal.missingParameter id "initial"))
    | false, _, _ => return (id, ← elaborateText id "initial" (text.getD "") type)
  let refusals := initials.filterMap fun (_, result) ↦ match result with
    | .error refusal => some refusal
    | .ok _ => none
  unless refusals.isEmpty do throwThe (List DesignRefusal) refusals
  let initials := initials.filterMap fun (id, result) ↦ result.toOption.map (id, ·)
  -- The closed terms of the machine, the state, the inputs, and the outputs.
  let fault := fun (box : String) ↦ [DesignRefusal.untranslatable box
    s!"The compilation of `{design.name}` gives `{box}` no term."]
  let some (machine, input, output) := Wiring.Term.toExpr grammar types
      (fun id ↦ (leaves.lookup id).map (·.1.value)) compiled.term
    | throwThe (List DesignRefusal) (fault "machine")
  let some (state, stateType) := Wiring.State.toExpr grammar types compiled.delays
      (fun id ↦ (leaves.lookup id).map (·.2.2)) (fun id ↦ initials.lookup id) compiled.state
    | throwThe (List DesignRefusal) (fault "state")
  let some (stream, _) :=
      grammar.inputsOf (compiled.inputs.filterMap fun id ↦ inputs.lookup id)
    | throwThe (List DesignRefusal) (fault "inputs")
  let run := Lean.mkApp2 grammar.behavior input output
  let outputs := Lean.mkApp3 run machine state stream
  -- The term of the machine in the core names every leaf by its local.
  let named := leaves.map fun (id, checked, _) ↦ (id, checked)
  let function ← Lean.Meta.withLocalDeclsDND (named.map fun (_, checked) ↦
      (.mkSimple checked.name, checked.type)).toArray fun locals ↦ do
    let some (term, _, _) := Wiring.Term.toExpr grammar types
        (fun id ↦ (named.findIdx? (·.1 == id)).bind (locals[·]?)) compiled.term
      | return none
    return some (← Lean.Meta.mkLambdaFVars locals term)
  let some function := function | throwThe (List DesignRefusal) (fault "machine")
  let bindings : List Checked := [
    { box := "machine", name := "machine", outputs := [], function,
      arguments := named.map fun (id, _) ↦ .wire id, type := ← Lean.Meta.inferType machine,
      value := machine },
    { box := "state", name := "state", outputs := [], function := state, arguments := [],
      type := stateType, value := state },
    { box := "inputs", name := "inputs", outputs := [], function := stream, arguments := [],
      type := ← Lean.Meta.inferType stream, value := stream },
    { box := "outputs", name := "outputs", outputs := [], function := run,
      arguments := [.wire "machine", .wire "state", .wire "inputs"],
      type := ← Lean.Meta.inferType outputs, value := outputs }]
  -- The bindings take names that no leaf takes, and the kernel of Lean checks every term.
  for binding in bindings do
    if named.any (·.2.name == binding.name) then
      throwThe (List DesignRefusal) [.untranslatable binding.box s!"A box takes the name \
        `{binding.name}` of a binding of the diagram."]
    if let .error error := Lean.Kernel.check (← Lean.getEnv) {} binding.value then
      throwThe (List DesignRefusal)
        [.kernelRefusal binding.box (← (error.toMessageData (← Lean.getOptions)).toString)]
  -- The first values of the outputs, read as the checker reads them.
  let environment ← Lean.getEnv
  let image : Image := { environment, grammar, package := .anonymous, identity := "" }
  let values ← match (List.range 5).mapM fun index ↦
      image.valueOf Value.depth output (Lean.mkApp outputs (Lean.mkNatLit index)) with
    | .ok values => pure values
    | .error reason => throwThe (List DesignRefusal) [.untranslatable "outputs"
        s!"The kernel of Lean computes no value of the outputs: {reason}."]
  -- The type of the values of every type of the plumbing, read as the checker reads it.
  let valueTypes ← match grammar.valueTypesOf compiled.term with
    | .ok valueTypes => pure valueTypes
    | .error type => throwThe (List DesignRefusal) [.untranslatable "machine" s!"The plumbing \
        carries `{image.printedOf Value.depth type}`, which is no type of a signal."]
  return (named.map (·.2) ++ bindings, {
    term := compiled.term
    valueTypes
    state := compiled.state
    inputs := compiled.inputs
    outputs := values })

/-- Gives what Lean makes of a diagram of signals, given the context of a translation into the core,
the namespace of the package, the reason why the target does not implement a primitive, where it
does not, the primitive of every name that a box of the diagram names, or the reason why the
primitive has none, and the behavior of a Mealy machine, where the palette gives one. -/
def elaborate (context : Elaborate.Context) (packageNamespace : Lean.Name)
    (unavailable : Core.Primitive → Option String)
    (primitives : List (String × Except String Palette.Primitive)) (behavior : Option Lean.Name)
    (design : Design) : Lean.MetaM Outcome :=
  -- The names of the package read and print after its namespace.
  withTheReader Lean.Core.Context (fun core ↦ { core with currNamespace := packageNamespace }) do
  Lean.Elab.Term.TermElabM.run' do
    match ← (bindingsOf context.rules primitives behavior design).run with
    | .ok (checked, run) =>
      return { ← outcomeOf context packageNamespace unavailable design.name [] checked with
        run := some run }
    | .error refusals => return {
        refusals
        types := []
        terms := []
        design := { name := design.name, bindings := [], checks := [] } }

end Translator.Lean.Design.Wiring

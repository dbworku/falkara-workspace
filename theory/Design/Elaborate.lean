/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Checker.Design.Diagnostics
public import Design.Core
public import Design.Elaborate.Box -- shake: keep
public import Translator.Lean.Elaborate.Type

import Design.Program
import Lean.Elab.SyntheticMVars -- shake: keep
import Translator.Lean.Body
import Translator.Lean.Evaluate
import Translator.Lean.Reify

/-!
# Elaborate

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
-/

public section

namespace Translator.Lean.Design

open Falkara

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
  let some name := Effect.bindingNameOf? box.id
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
      let core ← closedTermOf context packageNamespace unavailable checked.type term
      return .ok ({ box := checked.box, name := checked.name, term := core }, printed))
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

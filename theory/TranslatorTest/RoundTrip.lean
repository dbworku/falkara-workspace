module

meta import Binding.Effect.Export
meta import Binding.Effect.Rules
meta import Lean.Elab.Term
meta import Lean.Parser.Term
meta import Translator.Target.Lean.Print
meta import TranslatorTest.RoundTrip.Denotation
import Binding.Effect.Simulation.Coalgebra
import Binding.Effect.Simulation.Coalgebra.DeterministicAutomaton
import Binding.Effect.Simulation.Coalgebra.MealyMachine
import Binding.Effect.Simulation.Coalgebra.ResumptionCoalgebra
import Binding.Effect.Simulation.Coalgebra.SequenceCoalgebra
import Binding.Effect.Simulation.Coalgebra.StreamCoalgebra
import Binding.Effect.Simulation.Functor
import Binding.Effect.Simulation.Functor.BinaryCoproductFunctor
import Binding.Effect.Simulation.Functor.BinaryProductFunctor
import Binding.Effect.Simulation.Functor.EffectFunctor
import Binding.Effect.Simulation.Functor.ExponentFunctor
import Translation.Instances
import Translation.Rules
import all Binding.Effect.Model
import all Falkara.Simulation.Coalgebra
import all Falkara.Simulation.Functor
import all Falkara.Simulation.Coalgebra.DeterministicAutomaton
import all Falkara.Simulation.Coalgebra.MealyMachine
import all Falkara.Simulation.Coalgebra.ResumptionCoalgebra
import all Falkara.Simulation.Coalgebra.SequenceCoalgebra
import all Falkara.Simulation.Coalgebra.StreamCoalgebra
import all Falkara.Simulation.Functor.BinaryCoproductFunctor
import all Falkara.Simulation.Functor.BinaryProductFunctor
import all Falkara.Simulation.Functor.ExponentFunctor

/-!
# Round Trip

The module defines the round trip of the translator over every declaration of Falkara Simulation
that the binding exports to TypeScript: the core of a declaration printed back into Lean
and closed against the declaration it was read from by {tactic}`rfl`, where the core has a term of
Lean. The object of every functor, type constructor, and curried functor at a type closes by
{tactic}`rfl`, that of the functor of the exponents, a morphism of the category of types, among
them, and a bundled structure, a class of functors, and a function have no term of Lean that the
core gives, each for its reason.

The action of every instance that the reading reads from the equation of its functor closes against
the right side of the equation by its denotation, as a function of the morphism and the value, but
the action of the composite of two functors, whose object applies two functors that are type
parameters, which no semantic type reads. The printer prints that action back into Lean as a
function of the morphism and the value, and it closes against the right side of the equation by
{tactic}`rfl`, and the equation itself closes against the functor of Mathlib by {tactic}`rfl`. The
printer closes every body that the denotation does not cover in the same way, with the reason why
the denotation does not cover it, which no body of the three packages is.

## Implementation Notes

The check closes a printed object against the object that the reading takes it from, the object of
the functor at a local type, by the definitional equality that {tactic}`rfl` decides, which unfolds
the declarations of the theory and of Mathlib.

A bundled structure and a class of functors are declarations of fields rather than terms, so
neither has a term to close.

The checks compare the results with their expected values by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of Mathlib
refuses.
-/

open Translator Translator.Lean

/--
info: [("Falkara.Simulation.EffectFunctor", "rfl"),
  ("Falkara.Simulation.Functor", "a class of functors is a declaration of fields"),
  ("Falkara.Simulation.Functor.id", "rfl"), ("Falkara.Simulation.Functor.comp", "rfl"),
  ("Falkara.Simulation.Functor.const", "rfl"), ("Falkara.Simulation.binaryCoproductFunctor", "rfl"),
  ("Falkara.Simulation.binaryProductFunctor", "rfl"), ("Falkara.Simulation.exponentFunctor", "rfl"),
  ("Falkara.Simulation.Coalgebra", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.MealyMachine", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.MealyMachine.behavior", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.steps", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.mapOutput", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.mapInput", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.series", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.parallel", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.ofFunction", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.identity", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.feedback", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.behaviorM", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.stepsM", "a function unbundles its systems"),
  ("Falkara.Simulation.DeterministicAutomaton", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.DeterministicAutomaton.behavior", "a function unbundles its systems"),
  ("Falkara.Simulation.DeterministicAutomaton.mapOutput", "a function unbundles its systems"),
  ("Falkara.Simulation.DeterministicAutomaton.mapInput", "a function unbundles its systems"),
  ("Falkara.Simulation.DeterministicAutomaton.toMealyMachine", "a function unbundles its systems"),
  ("Falkara.Simulation.DeterministicAutomaton.behaviorM", "a function unbundles its systems"),
  ("Falkara.Simulation.SequenceCoalgebra", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.SequenceCoalgebra.behavior", "a function unbundles its systems"),
  ("Falkara.Simulation.SequenceCoalgebra.steps", "a function unbundles its systems"),
  ("Falkara.Simulation.SequenceCoalgebra.mapOutput", "a function unbundles its systems"),
  ("Falkara.Simulation.SequenceCoalgebra.behaviorM", "a function unbundles its systems"),
  ("Falkara.Simulation.SequenceCoalgebra.stepsM", "a function unbundles its systems"),
  ("Falkara.Simulation.ResumptionCoalgebra", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra", "a function unbundles its systems"),
  ("Falkara.Simulation.ResumptionCoalgebra.behavior", "a function unbundles its systems"),
  ("Falkara.Simulation.ResumptionCoalgebra.steps", "a function unbundles its systems"),
  ("Falkara.Simulation.ResumptionCoalgebra.behaviorM", "a function unbundles its systems"),
  ("Falkara.Simulation.ResumptionCoalgebra.stepsM", "a function unbundles its systems"),
  ("Falkara.Simulation.ResumptionCoalgebra.channel", "a function unbundles its systems"),
  ("Falkara.Simulation.ResumptionCoalgebra.channelM", "a function unbundles its systems"),
  ("Falkara.Simulation.StreamCoalgebra", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.StreamCoalgebra.behavior", "a function unbundles its systems"),
  ("Falkara.Simulation.StreamCoalgebra.steps", "a function unbundles its systems"),
  ("Falkara.Simulation.StreamCoalgebra.mapOutput", "a function unbundles its systems"),
  ("Falkara.Simulation.StreamCoalgebra.toMealyMachine", "a function unbundles its systems"),
  ("Falkara.Simulation.StreamCoalgebra.behaviorM", "a function unbundles its systems"),
  ("Falkara.Simulation.StreamCoalgebra.stepsM", "a function unbundles its systems")]
-/
#guard_msgs in
#eval show Lean.Elab.TermElabM (List (String × String)) from do
  let rules ← rulesOf
  let environment ← Lean.getEnv
  let modules := environment.header.moduleNames.toList.filter fun module ↦
    (`Falkara.Simulation).isPrefixOf module || (`Binding.Effect.Simulation).isPrefixOf module
  let names := modules.flatMap fun module ↦ (Source.moduleOf environment module).declarations
  names.mapM fun name ↦ do
    -- The printed object closes against the object of the reading by `rfl`.
    let close := fun (parameters : List Lean.Expr) (object : Core.TypeTerm)
        (original : Lean.Expr) ↦ do
      let functors ← parameters.filterMapM fun parameter ↦ do
        if isFunctorType rules (← Lean.Meta.inferType parameter) then
          return some (← binderNameOf parameter)
        return none
      match LeanTarget.TypeTerm.toLean { rules, functors, target := "target" } object with
      | .error reason => return reason
      | .ok text =>
        let .ok parsed := Lean.Parser.runParserCategory (← Lean.getEnv) `term text
          | return s!"the text `{text}` does not parse"
        let printed ← Lean.instantiateMVars (← Lean.Elab.Term.elabTerm parsed none)
        return if ← Lean.Meta.isDefEq printed original then "rfl" else s!"`{text}` differs"
    let declarations ← declarationsOf `Falkara.Simulation name
    let object := declarations.findSome? fun
      | .lambda _ _ _ object | .curried _ _ _ _ object _ => some object
      | _ => none
    let result ← match ← kindOf name, object with
      | .functor, some object =>
        parametersOf rules (← Lean.getConstInfo name) fun parameters rest value ↦ do
          let some value := value | return "the functor has no value"
          lambdaObjectOf rules value rest fun _ original ↦ close parameters.toList object original
      | .typeConstructor, some object =>
        parametersOf rules (← Lean.getConstInfo name) fun parameters rest value ↦ do
          let (some value, .forallE _ domain _ _) := (value, rest)
            | return "the type constructor has no value"
          Lean.Meta.withLocalDeclD `target domain fun target ↦
            close parameters.toList object (Lean.mkApp value target)
      | .curriedFunctor, some object =>
        parametersOf rules (← Lean.getConstInfo name) fun parameters rest value ↦ do
          let (some value, some targetType) := (value, curriedTargetOf? rules rest)
            | return "the curried functor has no value"
          curriedObjectOf rules name value rest fun parameter functor ↦
            lambdaObjectOf rules functor targetType fun _ original ↦
              close (parameters.toList ++ [parameter]) object original
      | .bundled, _ => pure "a bundled structure is a declaration of fields"
      | .functorClass, _ => pure "a class of functors is a declaration of fields"
      | .function, _ => pure "a function unbundles its systems"
      | _, _ => pure "the declaration has no term of the core"
    return (name.toString, result)

-- The list is printed in full, past the depth at which the printer elides a term by default.
set_option pp.deepTerms true in
/--
info: [("Falkara.Simulation.EffectFunctor", "rfl by the denotation"),
  ("Falkara.Simulation.Functor.id", "rfl by the denotation"),
  ("Falkara.Simulation.Functor.comp", "rfl by the printer, as the object has no semantic type"),
  ("Falkara.Simulation.Functor.const", "rfl by the denotation"),
  ("Falkara.Simulation.binaryCoproductFunctor", "rfl by the denotation"),
  ("Falkara.Simulation.binaryProductFunctor", "rfl by the denotation"),
  ("Falkara.Simulation.exponentFunctor", "rfl by the denotation")]
-/
#guard_msgs in
#eval show Lean.Elab.TermElabM (List (String × String)) from do
  let rules ← rulesOf
  let environment ← Lean.getEnv
  let modules := environment.header.moduleNames.toList.filter fun module ↦
    (`Falkara.Simulation).isPrefixOf module || (`Binding.Effect.Simulation).isPrefixOf module
  let names := (modules.flatMap fun module ↦ (Source.moduleOf environment module).declarations)
    |>.filter (Falkara.Translation.instanceEquationOf? environment · |>.isSome)
  let unavailable := Target.unavailableOf Effect.rule
  let fields := [("structure", "str"), ("output", "1"), ("next", "2")]
  -- The printed action of an instance closes against the right side of its equation, at the
  -- morphism and the value of the equation.
  names.mapM fun name ↦ Lean.withCurrHeartbeats <| Lean.withoutModifyingEnv do
    let some equation := Falkara.Translation.instanceEquationOf? environment name
      | return (name.toString, "the functor has no equation")
    let .ok body ← instanceBodyOf rules unavailable `Falkara.Simulation name
      | return (name.toString, "the instance has no body of the core")
    -- An action that the denotation covers closes by its denotation alone, and every other action
    -- by the printer, with the reason why the denotation does not cover it.
    let reason ← match ← instanceDenotationOf `Falkara.Simulation name body with
      | .ok result => return (name.toString, result)
      | .error reason => pure reason
    let result ← Lean.Meta.forallTelescope (← Lean.getConstInfo equation).type
      fun binders statement ↦ do
        let some (_, _, right) := statement.eq? | return "the equation is no equality"
        let original ← Lean.Meta.mkLambdaFVars (binders.extract (binders.size - 2)) right
        let printing : LeanTarget.TermContext :=
          { rules, functors := [], target := "target", fields }
        let .ok text := LeanTarget.Term.toLean printing (fuelOf right) body.term
          | return "the core has no term of Lean"
        let .ok parsed := Lean.Parser.runParserCategory (← Lean.getEnv) `term
            s!"fun {" ".intercalate body.parameters} ↦ {text}"
          | return "the text does not parse"
        let printed ← try
            let printed ← Lean.Elab.Term.withoutErrToSorry
              (Lean.Elab.Term.elabTermEnsuringType parsed (some (← Lean.Meta.inferType original)))
            Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
            pure (some (← Lean.instantiateMVars printed))
          catch _ => pure none
        let some printed := printed | return "the text does not elaborate"
        return if ← Lean.Meta.isDefEq printed original then "rfl" else "the term differs"
    return (name.toString, s!"{result} by the printer, as {reason}")

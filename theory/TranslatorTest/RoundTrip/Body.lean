module

meta import Binding.Effect.Export
meta import Binding.Effect.Rules
meta import Core.Term.Simplification
meta import Lean.Elab.Term
meta import Lean.Parser.Term
meta import Translator.Target.Lean.Print
meta import TranslatorTest.RoundTrip.Denotation
import Binding.Effect.Cli.Filename
import Binding.Effect.Presentation.Colorimetry.Chromaticity
import Binding.Effect.Presentation.Colorimetry.Tristimulus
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
import all Falkara.Cli.Filename
import all Falkara.Presentation.Colorimetry.Chromaticity
import all Falkara.Presentation.Colorimetry.Tristimulus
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
# Body

The module defines the round trip of the body of every function of Falkara Simulation, Falkara
Presentation, and Falkara Cli that the reading reads, which closes against the definition it was
read from by its denotation where the denotation covers it: the kernel of Lean checks the theorem
that the body means the definition at the semantic type of the signature of the function, for every
type of Lean of every type parameter and of the carrier of every bundled structure that it takes,
and for every lawful monad where the monad is a type parameter, under the interpretation of the
declarations of its package that the definition uses, by {tactic}`rfl` or else by the congruence of
the unfold that both apply, at steps that differ by an option mapped by the pair of the components
of every pair, the identity by the eta rule of pairs, which {name}`Option.map_id'` closes. Every
function of the three packages closes by its denotation, the checked quotients and the binary map of
two options of the chromaticity and the conditions of a filename among them, where Lean decides
again every proposition that stands for a boolean, and every function of Falkara Simulation by
{tactic}`rfl` but the behavior of a sequence coalgebra, which closes by the congruence, as its step
gives a record within an option, which the translation maps to a pair. A function in a monad that
applies an operation of the monad closes at its monad as a type parameter, and at the identity monad
as well, as the body whose operations the identity erases, against the definition at the identity
monad, so the erasure that writes the function at the identity monad adds no trust. A function that
calls another function of the theory at its type parameters, such as the identity machine, which
calls the machine of a function, closes under the interpretation that gives the callee at the
instance of the call.

## Implementation Notes

The checks compare the results with their expected values by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of Mathlib
refuses.
-/

open Translator Translator.Lean

/--
info: [("Falkara.Simulation.MealyMachine.behavior", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.steps", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.mapOutput", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.mapOutput at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.mapInput", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.series", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.series at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.parallel", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.parallel at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.ofFunction", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.ofFunction at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.identity", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.identity at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.feedback", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.feedback at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.behaviorM", "rfl by the denotation"),
  ("Falkara.Simulation.MealyMachine.stepsM", "rfl by the denotation"),
  ("Falkara.Simulation.DeterministicAutomaton.behavior", "rfl by the denotation"),
  ("Falkara.Simulation.DeterministicAutomaton.mapOutput", "rfl by the denotation"),
  ("Falkara.Simulation.DeterministicAutomaton.mapInput", "rfl by the denotation"),
  ("Falkara.Simulation.DeterministicAutomaton.toMealyMachine", "rfl by the denotation"),
  ("Falkara.Simulation.DeterministicAutomaton.toMealyMachine at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.DeterministicAutomaton.behaviorM", "rfl by the denotation"),
  ("Falkara.Simulation.SequenceCoalgebra.behavior", "a congruence by the denotation"),
  ("Falkara.Simulation.SequenceCoalgebra.steps", "rfl by the denotation"),
  ("Falkara.Simulation.SequenceCoalgebra.mapOutput", "rfl by the denotation"),
  ("Falkara.Simulation.SequenceCoalgebra.mapOutput at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.SequenceCoalgebra.behaviorM", "rfl by the denotation"),
  ("Falkara.Simulation.SequenceCoalgebra.stepsM", "rfl by the denotation"),
  ("Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra", "rfl by the denotation"),
  ("Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.ResumptionCoalgebra.behavior", "rfl by the denotation"),
  ("Falkara.Simulation.ResumptionCoalgebra.steps", "rfl by the denotation"),
  ("Falkara.Simulation.ResumptionCoalgebra.behaviorM", "rfl by the denotation"),
  ("Falkara.Simulation.ResumptionCoalgebra.stepsM", "rfl by the denotation"),
  ("Falkara.Simulation.ResumptionCoalgebra.channel", "rfl by the denotation"),
  ("Falkara.Simulation.ResumptionCoalgebra.channelM", "rfl by the denotation"),
  ("Falkara.Simulation.StreamCoalgebra.behavior", "rfl by the denotation"),
  ("Falkara.Simulation.StreamCoalgebra.steps", "rfl by the denotation"),
  ("Falkara.Simulation.StreamCoalgebra.mapOutput", "rfl by the denotation"),
  ("Falkara.Simulation.StreamCoalgebra.mapOutput at the identity monad", "rfl by the denotation"),
  ("Falkara.Simulation.StreamCoalgebra.toMealyMachine", "rfl by the denotation"),
  ("Falkara.Simulation.StreamCoalgebra.behaviorM", "rfl by the denotation"),
  ("Falkara.Simulation.StreamCoalgebra.stepsM", "rfl by the denotation"),
  ("Falkara.Presentation.Tristimulus.add", "rfl by the denotation"),
  ("Falkara.Presentation.Tristimulus.scale", "rfl by the denotation"),
  ("Falkara.Presentation.Chromaticity.z", "rfl by the denotation"),
  ("Falkara.Presentation.Chromaticity.ofTristimulus", "rfl by the denotation"),
  ("Falkara.Cli.isPortableFilenameCharacter", "rfl by the denotation"),
  ("Falkara.Cli.isPortableFilename", "rfl by the denotation"),
  ("Falkara.Cli.hasLeadingHyphenMinus", "rfl by the denotation"),
  ("Falkara.Cli.hasTrailingPeriod", "rfl by the denotation"), ("Falkara.Cli.isReservedName", "rfl by the denotation"),
  ("Falkara.Cli.isFilename", "rfl by the denotation")]
-/
#guard_msgs in
#eval show Lean.Elab.TermElabM (List (String × String)) from do
  let rules ← rulesOf
  let environment ← Lean.getEnv
  -- Every declaration of the packages, with the namespace of its package.
  let declarations := [`Falkara.Simulation, `Falkara.Presentation, `Falkara.Cli].flatMap
    fun package ↦
    (environment.header.moduleNames.toList.filter package.isPrefixOf).flatMap fun module ↦
      (Source.moduleOf environment module).declarations.map (package, ·)
  let names ← declarations.filterM fun (_, name) ↦ return (← kindOf name) matches .function
  -- A bundled structure takes its carrier, and a structure of data its fields alone.
  let bundles ← declarations.filterMapM fun (package, name) ↦ do
    if (← kindOf name) matches .bundled then
      return some (← declarationReferenceOf package name)
    return none
  let unavailable := Target.unavailableOf Effect.rule
  -- The fields of the core take the names that the command `export_typescript` gives them: the
  -- structure of a coalgebra and the output and the next state of the product of a step, and the
  -- fields of the structures of data of Presentation, as Lean names them.
  let fields := [("structure", "str"), ("output", "1"), ("next", "2"), ("X", "X"), ("Y", "Y"),
    ("Z", "Z"), ("x", "x"), ("y", "y")]
  -- The printed term of a body closes against the definition of a declaration, the definition at
  -- the identity monad for the body whose operations of the monad the identity erases.
  let close := fun (information : Lean.ConstantInfo) (term : Core.Term) ↦
    -- The elaboration of a printed body adds the matchers of its patterns to the environment, which
    -- the check leaves as it found it.
    Lean.withoutModifyingEnv do
        parametersOf rules information fun typeParameters rest value? ↦ do
          let some value := value? | return "the function has no value"
          -- The monad of the function names the monad of every operation of the monad.
          let monad ← typeParameters.toList.findSomeM? fun parameter ↦ do
            if isTypeConstructorType (← Lean.Meta.inferType parameter) then
              return some (← binderNameOf parameter)
            return none
          Lean.Meta.lambdaBoundedTelescope value rest.getForallArity fun parameters _ ↦ do
            -- A type parameter of a carrier is the carrier of its parameter, such as `first.V`.
            let carriers ← (← carriersOf parameters.toList).mapM fun (projection, name) ↦ do
              return (name, toString (← Lean.Meta.ppExpr projection))
            let printing : LeanTarget.TermContext :=
              { rules, functors := [], target := "target", parameters := carriers, fields, monad,
                bundles }
            let .ok text := LeanTarget.Term.toLean printing (fuelOf value) term
              | return "the core has no term of Lean"
            let names ← parameters.toList.mapM fun parameter ↦
              (binderNameOf parameter : Lean.MetaM _)
            -- A function without parameters is its body itself.
            let source := if names.isEmpty then text else s!"fun {" ".intercalate names} ↦ {text}"
            let .ok parsed := Lean.Parser.runParserCategory (← Lean.getEnv) `term source
              | return "the text does not parse"
            let printed ← try
                let printed ← Lean.Elab.Term.withoutErrToSorry
                  (Lean.Elab.Term.elabTermEnsuringType parsed (some rest))
                Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
                pure (some (← Lean.instantiateMVars printed))
              catch _ => pure none
            let some printed := printed | return "the text does not elaborate"
            if ← Lean.Meta.isDefEq printed value then return "rfl"
            -- The two bodies at the parameters, as the unfold that they apply is closed by its
            -- congruence.
            let target ← Lean.Meta.mkEq (printed.beta parameters) (value.beta parameters)
            return if (← tryProveByTactic target
                "(congr 1; funext current; exact Option.map_id')").isSome then
              "a congruence"
            else "the term differs"
  let bundled ← [`Falkara.Simulation, `Falkara.Presentation, `Falkara.Cli].mapM fun package ↦
    return (package, ← bundlesOf package)
  -- Every function takes the heartbeats of a command of its own.
  names.flatMapM fun (package, name) ↦ Lean.withCurrHeartbeats do
    match ← bodyOf rules unavailable package name with
    | .error _ => return [(name.toString, "the body has no term of the core")]
    | .ok body =>
      -- A body that the denotation covers closes by its denotation alone, and every other body by
      -- the printer, with the reason why the denotation does not cover it.
      let closeBy := fun (atIdentity : Bool) (information : Lean.ConstantInfo)
          (term : Core.Term) ↦ do
        -- Every check takes the heartbeats of a command of its own.
        match ← Lean.withCurrHeartbeats <| Lean.withoutModifyingEnv (denotationOf
            ((bundled.lookup package).getD []) package name { body with term } atIdentity) with
        | .ok result => return result
        | .error reason => return s!"{← close information term} by the printer, as {reason}"
      let generic ← closeBy false (← Lean.getConstInfo name) body.term
      -- A function in a monad that applies an operation of the monad closes as well at the
      -- identity monad, by the body whose operations the identity erases.
      match ← functionMonadsOf rules (← Lean.getConstInfo name) with
      | some readings =>
        match readings.find? (·.2 == .identity), Core.Term.atIdentity 4096 body.term with
        | some (identity, _), some erased =>
          return [(name.toString, generic),
            (s!"{name} at the identity monad", ← closeBy true identity erased)]
        | _, _ => return [(name.toString, generic)]
      | none => return [(name.toString, generic)]


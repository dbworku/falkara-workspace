module

meta import Lean.Elab.Tactic
meta import Lean.Elab.Term
meta import Lean.Parser.Term
meta import Translator.Lean.Body
meta import Translator.Main
meta import Translator.Target
meta import Translator.Target.Effect.Rules
meta import Translator.Target.Lean.Print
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
import Falkara.Translation.Instances
import Falkara.Translation.Rules
import all Binding.Effect.Model
import all Falkara.Cli.Filename
import all Falkara.Presentation.Colorimetry.Chromaticity
import all Falkara.Presentation.Colorimetry.Tristimulus
import all Falkara.References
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
and closed against the declaration it was read from by `rfl`, where the core has a term of Lean.
The object of every functor, type constructor, and curried functor at a type closes by `rfl`, that
of the functor of the exponents, a morphism of the category of types, among them, and a bundled
structure, a class of functors, and a function have no term of Lean that the core gives, each for
its reason.

The body of every function of Falkara Simulation, Falkara Presentation, and Falkara Cli that the
reading reads, the checked quotients and the binary map of two options of the chromaticity and the
conditions of a filename among them, where Lean decides again every proposition that stands for a
boolean, is printed
back into Lean as a function of its parameters and closed against the definition it was read from,
a structure of data by its fields alone, by `rfl` or else by the congruence
of the unfold that both apply, at steps that differ by an option mapped by the pair of the
components of every pair, the identity by the eta rule of pairs, which `Option.map_id'` closes.
Every body that the reading reads closes by `rfl` but the behavior of a sequence coalgebra, which
closes by the congruence, as its step gives a record within an option, which the translation maps
to a pair. The body of a function in a monad that applies an operation of the monad closes as it
stands, every operation at the monad of the function, and at the identity monad as well, as the
body whose operations the identity erases, against the definition at the identity monad, so the
erasure that writes the function at the identity monad adds no trust. The action of every instance
that the reading reads from the equation of its functor is printed back into Lean as a function of
the morphism and the value and closes against the right side of the equation by `rfl`, and the
equation itself closes against the functor of Mathlib by `rfl`.

## Implementation Notes

The check closes a printed object against the object that the reading takes it from, the object of
the functor at a local type, by the definitional equality that `rfl` decides, which unfolds the
declarations of the theory and of Mathlib.

A bundled structure and a class of functors are declarations of fields rather than terms, and the
signature of a function takes a type parameter for every field whose value is a type of a bundled
structure that it takes, a form that no type of Lean has, so neither has a term to close.

The checks compare the results with their expected values by `#guard_msgs` on `#eval`, as `#guard`
emits no message on success, which the linter `linter.hashCommand` of Mathlib refuses.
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
  ("Falkara.Simulation.MealyMachine.add", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.scale", "a function unbundles its systems"),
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
info: [("Falkara.Simulation.MealyMachine.behavior", "rfl"), ("Falkara.Simulation.MealyMachine.steps", "rfl"),
  ("Falkara.Simulation.MealyMachine.mapOutput", "rfl"),
  ("Falkara.Simulation.MealyMachine.mapOutput at the identity monad", "rfl"),
  ("Falkara.Simulation.MealyMachine.mapInput", "rfl"), ("Falkara.Simulation.MealyMachine.series", "rfl"),
  ("Falkara.Simulation.MealyMachine.series at the identity monad", "rfl"),
  ("Falkara.Simulation.MealyMachine.parallel", "rfl"),
  ("Falkara.Simulation.MealyMachine.parallel at the identity monad", "rfl"),
  ("Falkara.Simulation.MealyMachine.ofFunction", "rfl"),
  ("Falkara.Simulation.MealyMachine.ofFunction at the identity monad", "rfl"),
  ("Falkara.Simulation.MealyMachine.identity", "rfl"),
  ("Falkara.Simulation.MealyMachine.identity at the identity monad", "rfl"),
  ("Falkara.Simulation.MealyMachine.add", "rfl"), ("Falkara.Simulation.MealyMachine.add at the identity monad", "rfl"),
  ("Falkara.Simulation.MealyMachine.scale", "rfl"),
  ("Falkara.Simulation.MealyMachine.scale at the identity monad", "rfl"),
  ("Falkara.Simulation.MealyMachine.feedback", "rfl"),
  ("Falkara.Simulation.MealyMachine.feedback at the identity monad", "rfl"),
  ("Falkara.Simulation.MealyMachine.behaviorM", "rfl"), ("Falkara.Simulation.MealyMachine.stepsM", "rfl"),
  ("Falkara.Simulation.DeterministicAutomaton.behavior", "rfl"),
  ("Falkara.Simulation.DeterministicAutomaton.mapOutput", "rfl"),
  ("Falkara.Simulation.DeterministicAutomaton.mapInput", "rfl"),
  ("Falkara.Simulation.DeterministicAutomaton.toMealyMachine", "rfl"),
  ("Falkara.Simulation.DeterministicAutomaton.toMealyMachine at the identity monad", "rfl"),
  ("Falkara.Simulation.DeterministicAutomaton.behaviorM", "rfl"),
  ("Falkara.Simulation.SequenceCoalgebra.behavior", "a congruence"),
  ("Falkara.Simulation.SequenceCoalgebra.steps", "rfl"), ("Falkara.Simulation.SequenceCoalgebra.mapOutput", "rfl"),
  ("Falkara.Simulation.SequenceCoalgebra.mapOutput at the identity monad", "rfl"),
  ("Falkara.Simulation.SequenceCoalgebra.behaviorM", "rfl"), ("Falkara.Simulation.SequenceCoalgebra.stepsM", "rfl"),
  ("Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra", "rfl"),
  ("Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra at the identity monad", "rfl"),
  ("Falkara.Simulation.ResumptionCoalgebra.behavior", "rfl"), ("Falkara.Simulation.ResumptionCoalgebra.steps", "rfl"),
  ("Falkara.Simulation.ResumptionCoalgebra.behaviorM", "rfl"), ("Falkara.Simulation.ResumptionCoalgebra.stepsM", "rfl"),
  ("Falkara.Simulation.ResumptionCoalgebra.channel", "rfl"), ("Falkara.Simulation.ResumptionCoalgebra.channelM", "rfl"),
  ("Falkara.Simulation.StreamCoalgebra.behavior", "rfl"), ("Falkara.Simulation.StreamCoalgebra.steps", "rfl"),
  ("Falkara.Simulation.StreamCoalgebra.mapOutput", "rfl"),
  ("Falkara.Simulation.StreamCoalgebra.mapOutput at the identity monad", "rfl"),
  ("Falkara.Simulation.StreamCoalgebra.toMealyMachine", "rfl"), ("Falkara.Simulation.StreamCoalgebra.behaviorM", "rfl"),
  ("Falkara.Simulation.StreamCoalgebra.stepsM", "rfl"), ("Falkara.Presentation.Tristimulus.add", "rfl"),
  ("Falkara.Presentation.Tristimulus.scale", "rfl"), ("Falkara.Presentation.Chromaticity.z", "rfl"),
  ("Falkara.Presentation.Chromaticity.ofTristimulus", "rfl"), ("Falkara.Cli.isPortableFilenameCharacter", "rfl"),
  ("Falkara.Cli.isPortableFilename", "rfl"), ("Falkara.Cli.hasLeadingHyphenMinus", "rfl"),
  ("Falkara.Cli.hasTrailingPeriod", "rfl"), ("Falkara.Cli.isReservedName", "rfl"), ("Falkara.Cli.isFilename", "rfl")]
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
  let context : Elaborate.TermContext :=
    { rules, streams := [], unavailable := Target.unavailableOf Effect.rule }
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
            let goal ← Lean.Meta.mkFreshExprMVar (← Lean.Meta.mkEq (printed.beta parameters)
              (value.beta parameters))
            let .mvar goalId := goal | return "the term differs"
            let .ok tactic := Lean.Parser.runParserCategory (← Lean.getEnv) `tactic
                "(congr 1; funext current; exact Option.map_id')"
              | return "the tactic does not parse"
            let remaining ← try Lean.Elab.Tactic.run goalId (Lean.Elab.Tactic.evalTactic tactic)
              catch _ => pure [goalId]
            return if remaining.isEmpty then "a congruence" else "the term differs"
  names.flatMapM fun (package, name) ↦ do
    match ← bodyOf context package name with
    | .error _ => return [(name.toString, "the body has no term of the core")]
    | .ok body =>
      let generic ← close (← Lean.getConstInfo name) body.term
      -- A function in a monad that applies an operation of the monad closes as well at the
      -- identity monad, by the body whose operations the identity erases.
      match ← functionMonadsOf rules (← Lean.getConstInfo name) with
      | some readings =>
        match readings.find? (·.2 == .identity), Core.Term.atIdentity name 4096 body.term with
        | some (identity, _), .ok erased =>
          return [(name.toString, generic),
            (s!"{name} at the identity monad", ← close identity erased)]
        | _, _ => return [(name.toString, generic)]
      | none => return [(name.toString, generic)]

/--
info: [("Falkara.Simulation.EffectFunctor", "rfl"), ("Falkara.Simulation.Functor.id", "rfl"),
  ("Falkara.Simulation.Functor.comp", "rfl"), ("Falkara.Simulation.Functor.const", "rfl"),
  ("Falkara.Simulation.binaryCoproductFunctor", "rfl"), ("Falkara.Simulation.binaryProductFunctor", "rfl"),
  ("Falkara.Simulation.exponentFunctor", "rfl")]
-/
#guard_msgs in
#eval show Lean.Elab.TermElabM (List (String × String)) from do
  let rules ← rulesOf
  let environment ← Lean.getEnv
  let modules := environment.header.moduleNames.toList.filter fun module ↦
    (`Falkara.Simulation).isPrefixOf module || (`Binding.Effect.Simulation).isPrefixOf module
  let names := (modules.flatMap fun module ↦ (Source.moduleOf environment module).declarations)
    |>.filter (Falkara.Translation.instanceEquationOf? environment · |>.isSome)
  let context : Elaborate.TermContext :=
    { rules, streams := [], unavailable := Target.unavailableOf Effect.rule }
  let fields := [("structure", "str"), ("output", "1"), ("next", "2")]
  -- The printed action of an instance closes against the right side of its equation, at the
  -- morphism and the value of the equation.
  names.mapM fun name ↦ Lean.withoutModifyingEnv do
    let some equation := Falkara.Translation.instanceEquationOf? environment name
      | return (name.toString, "the functor has no equation")
    let .ok body ← instanceBodyOf context `Falkara.Simulation name
      | return (name.toString, "the instance has no body of the core")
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
    return (name.toString, result)

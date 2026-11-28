module

meta import Lean.Elab.Tactic
meta import Lean.Elab.Term
meta import Lean.Parser.Term
meta import Translator.Lean.Body
meta import Translator.Main
meta import Translator.Target
meta import Translator.Target.Effect.Rules
meta import Translator.Target.Lean.Print
import Falkara.Translation.Rules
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
import all Falkara.Simulation.Functor.EffectFunctor
import all Falkara.Simulation.Functor.ExponentFunctor

/-!
# Round Trip

The module defines the round trip of the translator over every declaration of Falkara Simulation
that the theory gives a counterpart in TypeScript: the core of a declaration printed back into Lean
and closed against the declaration it was read from by `rfl`, where the core has a term of Lean.
The object of every functor, type constructor, and curried functor at a type closes by `rfl` but
that of the functor of the exponents, whose morphism of the category of types the core takes for a
function, while Mathlib wraps the function in a structure of one field, `TypeCat.Hom`, and a
bundled structure, a class of functors, and a function have no term of Lean that the core gives,
each for its reason.

The body of every function that the reading reads is printed back into Lean as a function of its
parameters and closed against the definition it was read from, by `rfl` or else by the congruence
of the unfold that both apply, at steps that differ by an option mapped by the pair of the
components of every pair, the identity by the eta rule of pairs, which `Option.map_id'` closes. The
bodies of the stream and the resumption coalgebras, the combinators of a Mealy machine, the steps
and the map of the outputs of a sequence coalgebra, and the map of the outputs and the Mealy
machine of a deterministic automaton close by `rfl`, and the behavior of a sequence coalgebra by the
congruence, as its step gives a record within an option, which the translation maps to a pair. The
map of the inputs of a deterministic automaton reads but does not elaborate, as its morphism lies
within a pair, where the printing takes it for a function, as it takes a function for a morphism
only where the function leads a field. Every other function has no body that the reading reads, as
its body takes the head of a stream, which a target takes only by an effect.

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
info: [("Falkara.Simulation.Coalgebra", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.Functor", "a class of functors is a declaration of fields"),
  ("Falkara.Simulation.Functor.id", "rfl"), ("Falkara.Simulation.Functor.comp", "rfl"),
  ("Falkara.Simulation.Functor.const", "rfl"), ("Falkara.Simulation.binaryProductFunctor", "rfl"),
  ("Falkara.Simulation.exponentFunctor", "`((exponent : Exponent) → target)` differs"),
  ("Falkara.Simulation.MealyMachine", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.MealyMachine.behavior", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.steps", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.mapOutput", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.mapInput", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.series", "a function unbundles its systems"),
  ("Falkara.Simulation.MealyMachine.parallel", "a function unbundles its systems"),
  ("Falkara.Simulation.DeterministicAutomaton", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.DeterministicAutomaton.behavior", "a function unbundles its systems"),
  ("Falkara.Simulation.DeterministicAutomaton.mapOutput", "a function unbundles its systems"),
  ("Falkara.Simulation.DeterministicAutomaton.mapInput", "a function unbundles its systems"),
  ("Falkara.Simulation.DeterministicAutomaton.toMealyMachine", "a function unbundles its systems"),
  ("Falkara.Simulation.SequenceCoalgebra", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.SequenceCoalgebra.behavior", "a function unbundles its systems"),
  ("Falkara.Simulation.SequenceCoalgebra.steps", "a function unbundles its systems"),
  ("Falkara.Simulation.SequenceCoalgebra.mapOutput", "a function unbundles its systems"),
  ("Falkara.Simulation.binaryCoproductFunctor", "rfl"),
  ("Falkara.Simulation.ResumptionCoalgebra", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra", "a function unbundles its systems"),
  ("Falkara.Simulation.ResumptionCoalgebra.behavior", "a function unbundles its systems"),
  ("Falkara.Simulation.ResumptionCoalgebra.steps", "a function unbundles its systems"),
  ("Falkara.Simulation.StreamCoalgebra", "a bundled structure is a declaration of fields"),
  ("Falkara.Simulation.StreamCoalgebra.behavior", "a function unbundles its systems"),
  ("Falkara.Simulation.StreamCoalgebra.steps", "a function unbundles its systems"),
  ("Falkara.Simulation.StreamCoalgebra.mapOutput", "a function unbundles its systems"),
  ("Falkara.Simulation.StreamCoalgebra.toMealyMachine", "a function unbundles its systems"),
  ("Falkara.Simulation.EffectFunctor", "rfl")]
-/
#guard_msgs in
#eval show Lean.Elab.TermElabM (List (String × String)) from do
  let rules ← rulesOf
  let environment ← Lean.getEnv
  let modules := environment.header.moduleNames.toList.filter (`Falkara.Simulation).isPrefixOf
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

/--
info: [("Falkara.Simulation.MealyMachine.behavior", "the body has no term of the core"),
  ("Falkara.Simulation.MealyMachine.steps", "the body has no term of the core"),
  ("Falkara.Simulation.MealyMachine.mapOutput", "rfl"), ("Falkara.Simulation.MealyMachine.mapInput", "rfl"),
  ("Falkara.Simulation.MealyMachine.series", "rfl"), ("Falkara.Simulation.MealyMachine.parallel", "rfl"),
  ("Falkara.Simulation.DeterministicAutomaton.behavior", "the body has no term of the core"),
  ("Falkara.Simulation.DeterministicAutomaton.mapOutput", "rfl"),
  ("Falkara.Simulation.DeterministicAutomaton.mapInput", "the text does not elaborate"),
  ("Falkara.Simulation.DeterministicAutomaton.toMealyMachine", "rfl"),
  ("Falkara.Simulation.SequenceCoalgebra.behavior", "a congruence"),
  ("Falkara.Simulation.SequenceCoalgebra.steps", "rfl"), ("Falkara.Simulation.SequenceCoalgebra.mapOutput", "rfl"),
  ("Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra", "rfl"),
  ("Falkara.Simulation.ResumptionCoalgebra.behavior", "rfl"), ("Falkara.Simulation.ResumptionCoalgebra.steps", "rfl"),
  ("Falkara.Simulation.StreamCoalgebra.behavior", "rfl"), ("Falkara.Simulation.StreamCoalgebra.steps", "rfl"),
  ("Falkara.Simulation.StreamCoalgebra.mapOutput", "rfl"), ("Falkara.Simulation.StreamCoalgebra.toMealyMachine", "rfl")]
-/
#guard_msgs in
#eval show Lean.Elab.TermElabM (List (String × String)) from do
  let rules ← rulesOf
  let environment ← Lean.getEnv
  let modules := environment.header.moduleNames.toList.filter (`Falkara.Simulation).isPrefixOf
  let names ← (modules.flatMap fun module ↦ (Source.moduleOf environment module).declarations)
    |>.filterM fun name ↦ return (← kindOf name) matches .function
  let context : Elaborate.TermContext :=
    { rules, streams := [], unavailable := Target.unavailableOf Effect.rule }
  -- The fields of the core take the names that the attribute `counterpart` gives them: the
  -- structure of a coalgebra and the output and the next state of the product of a step.
  let fields := [("structure", "str"), ("output", "1"), ("next", "2")]
  -- The elaboration of a printed body adds the matchers of its patterns to the environment, which
  -- the check leaves as it found it.
  names.mapM fun name ↦ Lean.withoutModifyingEnv do
    let result ← match ← bodyOf context `Falkara.Simulation name with
      | .error _ => pure "the body has no term of the core"
      | .ok body =>
        parametersOf rules (← Lean.getConstInfo name) fun _ rest value? ↦ do
          let some value := value? | return "the function has no value"
          Lean.Meta.lambdaBoundedTelescope value rest.getForallArity fun parameters _ ↦ do
            -- A type parameter of a carrier is the carrier of its parameter, such as `first.V`.
            let carriers ← (← carriersOf parameters.toList).mapM fun (projection, name) ↦ do
              return (name, toString (← Lean.Meta.ppExpr projection))
            let printing : LeanTarget.TermContext :=
              { rules, functors := [], target := "target", parameters := carriers, fields }
            let .ok text := LeanTarget.Term.toLean printing (fuelOf value) body.term
              | return "the core has no term of Lean"
            let binders := " ".intercalate body.parameters
            let .ok parsed := Lean.Parser.runParserCategory (← Lean.getEnv) `term
                s!"fun {binders} ↦ {text}"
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
    return (name.toString, result)

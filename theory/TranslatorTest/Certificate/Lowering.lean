module

meta import TranslatorTest.Certificate.Lowering.Certification
import TranslatorTest.Certificate.Lowering.Fragment
public meta import Lean.Elab.Term
meta import Palette.Operations
meta import Translator.Lean.Body
meta import Translator.Translate
import Binding.Effect.Cli.Filename
import Binding.Effect.Model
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
import all Falkara.Cli.Filename
import all Falkara.Presentation.Colorimetry.Chromaticity
import all Falkara.Presentation.Colorimetry.Tristimulus
import all Falkara.Simulation.Coalgebra
import all Falkara.Simulation.Coalgebra.DeterministicAutomaton
import all Falkara.Simulation.Coalgebra.MealyMachine
import all Falkara.Simulation.Coalgebra.ResumptionCoalgebra
import all Falkara.Simulation.Coalgebra.SequenceCoalgebra
import all Falkara.Simulation.Coalgebra.StreamCoalgebra
import all Falkara.Simulation.Functor
import all Falkara.Simulation.Functor.BinaryCoproductFunctor
import all Falkara.Simulation.Functor.BinaryProductFunctor
import all Falkara.Simulation.Functor.ExponentFunctor
import all Workspace.Box.Bool.If
import all Workspace.Box.BooleanAlgebra.And
import all Workspace.Box.BooleanAlgebra.Difference
import all Workspace.Box.BooleanAlgebra.Equivalent
import all Workspace.Box.BooleanAlgebra.ExclusiveOr
import all Workspace.Box.BooleanAlgebra.Implies
import all Workspace.Box.BooleanAlgebra.Not
import all Workspace.Box.BooleanAlgebra.Or
import all Workspace.Box.Field.Add
import all Workspace.Box.Field.Divide
import all Workspace.Box.Field.Multiply
import all Workspace.Box.Field.Subtract
import all Workspace.Box.LinearOrder.AtMost
import all Workspace.Box.LinearOrder.Equal
import all Workspace.Box.LinearOrder.LessThan
import all Workspace.Box.LinearOrder.Maximum
import all Workspace.Box.LinearOrder.Minimum

/-!
# Lowering

The module defines the check that the certificate of the declaration applies to the functions of the
theory that the translator writes: for every function of Falkara Presentation, Falkara Cli, and
Falkara Simulation that the reading reads, at its monad and at the identity monad, the kernel of
Lean checks the theorem that the declaration that the implementation of the function is, wherever it
is one, gives, in an environment of its module, a value that, called with a value for every
parameter, gives a value that represents the definition applied to the values of the arguments, for
every type of every type parameter and carrier and every monad where the monad is a parameter, given
the assumptions that the model of JavaScript does not prove of the primitives that the body applies,
the representation of the declarations of the theory and of the structures that the body names, and
the value that the declaration of the primitive constructor that the translator writes gives every
bundled structure, in the environment alone, the certificate proving that the value represents the
bundled structure. Of a dual function and of a function that a stream pipes into, the
theorem claims as well that the value, called with a value for every parameter but the one that a
pipe gives, gives a function that, called with a value for that parameter, gives a value that
represents the definition applied to the values of the arguments, wherever the environment binds
the name of the declaration to a value that represents the definition. The check lists, for every
function, the form of its declaration, the assumptions and the declarations that the theorem rests
on, and the primitive constructors that the body builds by, and for every function that it leaves
out, the reason.

## Implementation Notes

The check compares the result with its expected value by {lit}`#guard_msgs` on {lit}`#eval`, as
{lit}`#guard` emits no message on success, which the linter {option}`linter.hashCommand` of
Mathlib refuses.
-/

open Translator Translator.Lean

/--
info: [("Falkara.Presentation.Tristimulus.add",
    "certified as a dual function with and without the first argument by the assumptions [rationalAdd] and the declarations []"),
  ("Falkara.Presentation.Tristimulus.scale",
    "certified as a dual function with and without the first argument by the assumptions [rationalMultiply] and the declarations []"),
  ("Falkara.Presentation.Chromaticity.z",
    "certified as an arrow function by the assumptions [rationalSubtract, rationalLiteral] and the declarations []"),
  ("Falkara.Presentation.Chromaticity.ofTristimulus",
    "certified as an arrow function by the assumptions [rationalAdd, optionMap₂, rationalDivide] and the declarations []"),
  ("Falkara.Cli.isPortableFilenameCharacter",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Cli.portableFilenameCharacters/0]"),
  ("Falkara.Cli.isPortableFilename",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Cli.maximumFilenameLength/0, Falkara.Cli.isPortableFilenameCharacter/1]"),
  ("Falkara.Cli.hasLeadingHyphenMinus",
    "certified as an arrow function by the assumptions [optionAny, arrayHead] and the declarations []"),
  ("Falkara.Cli.hasTrailingPeriod",
    "certified as an arrow function by the assumptions [optionAny, arrayLast] and the declarations []"),
  ("Falkara.Cli.isReservedName",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Cli.reservedNames/0]"),
  ("Falkara.Cli.isFilename",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Cli.isPortableFilename/1, Falkara.Cli.hasLeadingHyphenMinus/1, Falkara.Cli.hasTrailingPeriod/1, Falkara.Cli.isReservedName/1]")]
-/
#guard_msgs in
#eval show Lean.Elab.TermElabM (List (String × String)) from
  certifyPackages [`Falkara.Presentation, `Falkara.Cli]

/--
info: [("Falkara.Simulation.MealyMachine.behavior",
    "certified as a function that a stream pipes into with and without the stream by the assumptions [streamMapAccum] and the declarations []"),
  ("Falkara.Simulation.MealyMachine.steps",
    "certified as a function that a stream pipes into with and without the stream by the assumptions [streamMapAccum] and the declarations []"),
  ("Falkara.Simulation.MealyMachine.mapOutput",
    "certified as a dual function with and without the first argument by the assumptions [monadMap] and the declarations [], building by the primitive constructors [Falkara.Simulation.MealyMachine]"),
  ("Falkara.Simulation.MealyMachine.mapOutput at the identity monad",
    "certified as a dual function with and without the first argument by the assumptions [] and the declarations [], building by the primitive constructors [Falkara.Simulation.MealyMachine]"),
  ("Falkara.Simulation.MealyMachine.mapInput",
    "certified as a dual function with and without the first argument by the assumptions [] and the declarations [], building by the primitive constructors [Falkara.Simulation.MealyMachine]"),
  ("Falkara.Simulation.MealyMachine.series",
    "certified as a dual function with and without the first argument by the assumptions [monadBind, monadMap] and the declarations [], building by the primitive constructors [Falkara.Simulation.MealyMachine]"),
  ("Falkara.Simulation.MealyMachine.series at the identity monad",
    "certified as a dual function with and without the first argument by the assumptions [] and the declarations [], building by the primitive constructors [Falkara.Simulation.MealyMachine]"),
  ("Falkara.Simulation.MealyMachine.parallel",
    "certified as a dual function with and without the first argument by the assumptions [monadMap₂] and the declarations [], building by the primitive constructors [Falkara.Simulation.MealyMachine]"),
  ("Falkara.Simulation.MealyMachine.parallel at the identity monad",
    "certified as a dual function with and without the first argument by the assumptions [] and the declarations [], building by the primitive constructors [Falkara.Simulation.MealyMachine]"),
  ("Falkara.Simulation.MealyMachine.ofFunction",
    "certified as an arrow function by the assumptions [monadPure] and the declarations [], building by the primitive constructors [Falkara.Simulation.MealyMachine]"),
  ("Falkara.Simulation.MealyMachine.ofFunction at the identity monad",
    "certified as an arrow function by the assumptions [] and the declarations [], building by the primitive constructors [Falkara.Simulation.MealyMachine]"),
  ("Falkara.Simulation.MealyMachine.identity",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Simulation.MealyMachine.ofFunction/1]"),
  ("Falkara.Simulation.MealyMachine.identity at the identity monad",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Simulation.MealyMachine.ofFunction/1]"),
  ("Falkara.Simulation.MealyMachine.feedback",
    "certified as an arrow function by the assumptions [monadMap] and the declarations [], building by the primitive constructors [Falkara.Simulation.MealyMachine]"),
  ("Falkara.Simulation.MealyMachine.feedback at the identity monad",
    "certified as an arrow function by the assumptions [] and the declarations [], building by the primitive constructors [Falkara.Simulation.MealyMachine]"),
  ("Falkara.Simulation.MealyMachine.behaviorM",
    "certified as a function that a stream pipes into with and without the stream by the assumptions [monadicStreamMapAccum, monadMap] and the declarations []"),
  ("Falkara.Simulation.MealyMachine.stepsM",
    "certified as a function that a stream pipes into with and without the stream by the assumptions [monadicStreamMapAccum, monadMap] and the declarations []"),
  ("Falkara.Simulation.DeterministicAutomaton.behavior",
    "certified as a function that a stream pipes into with and without the stream by the assumptions [streamMap, streamScan] and the declarations []"),
  ("Falkara.Simulation.DeterministicAutomaton.mapOutput",
    "certified as a dual function with and without the first argument by the assumptions [] and the declarations [], building by the primitive constructors [Falkara.Simulation.DeterministicAutomaton]"),
  ("Falkara.Simulation.DeterministicAutomaton.mapInput",
    "certified as a dual function with and without the first argument by the assumptions [] and the declarations [], building by the primitive constructors [Falkara.Simulation.DeterministicAutomaton]"),
  ("Falkara.Simulation.DeterministicAutomaton.toMealyMachine",
    "certified as an arrow function by the assumptions [monadMap] and the declarations [], building by the primitive constructors [Falkara.Simulation.MealyMachine]"),
  ("Falkara.Simulation.DeterministicAutomaton.toMealyMachine at the identity monad",
    "certified as an arrow function by the assumptions [] and the declarations [], building by the primitive constructors [Falkara.Simulation.MealyMachine]"),
  ("Falkara.Simulation.DeterministicAutomaton.behaviorM",
    "certified as a function that a stream pipes into with and without the stream by the assumptions [monadicStreamMap, monadicStreamScan] and the declarations []"),
  ("Falkara.Simulation.SequenceCoalgebra.behavior",
    "certified as an arrow function by the assumptions [sequenceUnfold, optionMap] and the declarations [], its meaning by a congruence"),
  ("Falkara.Simulation.SequenceCoalgebra.steps",
    "certified as an arrow function by the assumptions [sequenceUnfold, optionMap] and the declarations []"),
  ("Falkara.Simulation.SequenceCoalgebra.mapOutput",
    "certified as a dual function with and without the first argument by the assumptions [monadMap, optionMap] and the declarations [], building by the primitive constructors [Falkara.Simulation.SequenceCoalgebra]"),
  ("Falkara.Simulation.SequenceCoalgebra.mapOutput at the identity monad",
    "certified as a dual function with and without the first argument by the assumptions [optionMap] and the declarations [], building by the primitive constructors [Falkara.Simulation.SequenceCoalgebra]"),
  ("Falkara.Simulation.SequenceCoalgebra.behaviorM",
    "certified as an arrow function by the assumptions [monadicStreamUnfoldOption, monadMap, optionMap] and the declarations []"),
  ("Falkara.Simulation.SequenceCoalgebra.stepsM",
    "certified as an arrow function by the assumptions [monadicStreamUnfoldOption, monadMap, optionMap] and the declarations []"),
  ("Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra",
    "certified as an arrow function by the assumptions [monadMap, sumGetRight] and the declarations [], building by the primitive constructors [Falkara.Simulation.SequenceCoalgebra]"),
  ("Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra at the identity monad",
    "certified as an arrow function by the assumptions [sumGetRight] and the declarations [], building by the primitive constructors [Falkara.Simulation.SequenceCoalgebra]"),
  ("Falkara.Simulation.ResumptionCoalgebra.behavior",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Simulation.SequenceCoalgebra.behavior/2, Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra/1]"),
  ("Falkara.Simulation.ResumptionCoalgebra.steps",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Simulation.SequenceCoalgebra.steps/2, Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra/1]"),
  ("Falkara.Simulation.ResumptionCoalgebra.behaviorM",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Simulation.SequenceCoalgebra.behaviorM/2, Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra/1]"),
  ("Falkara.Simulation.ResumptionCoalgebra.stepsM",
    "certified as an arrow function by the assumptions [] and the declarations [Falkara.Simulation.SequenceCoalgebra.stepsM/2, Falkara.Simulation.ResumptionCoalgebra.toSequenceCoalgebra/1]"),
  ("Falkara.Simulation.ResumptionCoalgebra.channel",
    "certified as an arrow function by the assumptions [resumptionUnfold, sumMap] and the declarations []"),
  ("Falkara.Simulation.ResumptionCoalgebra.channelM",
    "certified as an arrow function by the assumptions [monadicResumptionUnfold, monadMap, sumMap] and the declarations []"),
  ("Falkara.Simulation.StreamCoalgebra.behavior",
    "certified as an arrow function by the assumptions [streamUnfold] and the declarations []"),
  ("Falkara.Simulation.StreamCoalgebra.steps",
    "certified as an arrow function by the assumptions [streamUnfold] and the declarations []"),
  ("Falkara.Simulation.StreamCoalgebra.mapOutput",
    "certified as a dual function with and without the first argument by the assumptions [monadMap] and the declarations [], building by the primitive constructors [Falkara.Simulation.StreamCoalgebra]"),
  ("Falkara.Simulation.StreamCoalgebra.mapOutput at the identity monad",
    "certified as a dual function with and without the first argument by the assumptions [] and the declarations [], building by the primitive constructors [Falkara.Simulation.StreamCoalgebra]"),
  ("Falkara.Simulation.StreamCoalgebra.toMealyMachine",
    "certified as an arrow function by the assumptions [] and the declarations [], building by the primitive constructors [Falkara.Simulation.MealyMachine]"),
  ("Falkara.Simulation.StreamCoalgebra.behaviorM",
    "certified as an arrow function by the assumptions [monadicStreamUnfold, monadMap] and the declarations []"),
  ("Falkara.Simulation.StreamCoalgebra.stepsM",
    "certified as an arrow function by the assumptions [monadicStreamUnfold, monadMap] and the declarations []")]
-/
#guard_msgs in
#eval show Lean.Elab.TermElabM (List (String × String)) from certifyPackages [`Falkara.Simulation]

/--
info: [("Workspace.Box.Field.add", "certified as an arrow function by the assumptions [rationalAdd] and the declarations []"),
  ("Workspace.Box.Field.subtract",
    "certified as an arrow function by the assumptions [rationalSubtract] and the declarations []"),
  ("Workspace.Box.Field.multiply",
    "certified as an arrow function by the assumptions [rationalMultiply] and the declarations []"),
  ("Workspace.Box.Field.divide",
    "certified as an arrow function by the assumptions [optionGetD, rationalDivide, rationalLiteral] and the declarations []"),
  ("Workspace.Box.LinearOrder.minimum",
    "certified as an arrow function by the assumptions [rationalMinimum] and the declarations []"),
  ("Workspace.Box.LinearOrder.maximum",
    "certified as an arrow function by the assumptions [rationalMaximum] and the declarations []"),
  ("Workspace.Box.LinearOrder.lessThan",
    "certified as an arrow function by the assumptions [rationalLessThan] and the declarations []"),
  ("Workspace.Box.LinearOrder.atMost",
    "certified as an arrow function by the assumptions [rationalLessEqual] and the declarations []"),
  ("Workspace.Box.LinearOrder.equal",
    "certified as an arrow function by the assumptions [rationalEquals] and the declarations []"),
  ("Workspace.Box.BooleanAlgebra.and", "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Workspace.Box.BooleanAlgebra.or", "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Workspace.Box.BooleanAlgebra.not", "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Workspace.Box.BooleanAlgebra.implies",
    "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Workspace.Box.BooleanAlgebra.exclusiveOr",
    "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Workspace.Box.BooleanAlgebra.equivalent",
    "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Workspace.Box.BooleanAlgebra.difference",
    "certified as an arrow function by the assumptions [] and the declarations []"),
  ("Workspace.Box.Bool.if", "certified as an arrow function by the assumptions [] and the declarations []")]
-/
#guard_msgs in
#eval show Lean.MetaM (List (String × String)) from do
  let rules ← rulesOf
  let rational := Lean.mkConst ``Rat
  let boolean := Lean.mkConst ``Bool
  let toSemantic : Palette.Operand → Core.SemanticType
    | .rational => .rational
    | .boolean => .boolean
  (← Palette.operations).mapM fun operation ↦ do
    let (_, term) ← operation.coreTermOf rules rational boolean
    let body : Core.Body := { parameters := operation.ports.map (·.1), term }
    let types := operation.ports.map (toSemantic ·.2)
    let result := toSemantic operation.value
    let meaning := Lean.mkLambda `values .default (Lean.mkConst ``Unit) (Lean.mkConst operation.box)
    let certificate :=
      certifyPalette (Lean.mkConst ``calledInterpretation) body types result meaning
    return (operation.box.toString, match ← Lean.withoutModifyingEnv certificate with
      | .ok outcome | .error outcome => outcome)


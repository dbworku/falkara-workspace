/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Falkara.Simulation.Functor
public import Falkara.Simulation.Functor.BinaryProductFunctor
public import Falkara.Simulation.Functor.ExponentFunctor
public import Falkara.Simulation.MonadicStream
public import Mathlib.CategoryTheory.Endofunctor.Algebra

import Citation.Counterpart
import Falkara.Linter
import Falkara.References

/-!
# Mealy Machine

The module defines the Mealy machines, the coalgebras of the functions from a type of inputs into
the binary products with a type of outputs, their behavior, which maps a stream of inputs to the
stream of the outputs, their steps, which keep the next state beside every output, the machines
that a machine maps into or that two machines compose into, the machine of a function, the identity
machine, and the machine that feeds a part of every output of a machine back into its next input.

## Implementation Notes

The product takes the output before the state, as {lit}`StreamCoalgebra` does, whereas the exercise
that names the Mealy machines takes the state first. The two products are isomorphic.

The behavior takes its name from the behavior map of Jacobs, as that of a stream coalgebra does,
and gives a function from the streams of inputs to the streams of outputs, which is causal, as the
exercise describes the final Mealy machine: the output at every position depends on the inputs up
to that position alone, which {lit}`take_behavior_append` states upon every stream that opens with
a list. The behavior and the steps are the accumulating map of the step of the machine,
{name}`Stream'.mapAccum`.

The behavior and the steps in a monad, {lit}`behaviorM` and {lit}`stepsM`, are the accumulating map
of the step of the machine in the monad, a stream in the monad by its prefixes, which in the
identity monad are the prefixes of the behavior and of the steps. The laws of the maps of the
outputs and of the inputs hold in every lawful monad as well.

The machine gives its step upon an input in a lawful monad, the identity monad {name}`Id` unless a
monad is given, as {lit}`StreamCoalgebra` does, so that a step may take an effect, and the machines
in the identity monad are those of the exercise.

The machines that a machine maps into and that two machines compose into keep the state spaces of
their machines, a pair of them where two machines compose, so that a step of a composed machine is
taken on demand as one of any other. The names of the two compositions are those of circuits, which
a machine in series feeds and a machine in parallel runs beside another.

The machines that a machine maps into and that two machines compose into are stated for every
lawful monad, by {name}`pure`, `<$>`, `>>=`, and the binary map {name}`Applicative.map₂` alone, and
those in the identity monad are the machines of the exercise, as the operations of the identity
monad are the value, the application, the binding, and the application to two values. The composed
machines run the step of the first machine before the step of the second, so the effects of the
steps run in the order of the machines. Two machines in series bind the step of the second to the
output of the first, which it reads, and two machines side by side take the binary map of their
steps, as neither reads the other. The behavior of two machines in series or side by side is the
composite of their behaviors in every commutative lawful monad, of which the identity monad is one,
while in another monad the composed machine runs the effects of the two machines input by input and
the composite of their behaviors runs every effect of the first machine before those of the second,
so the two fail with different failures in the monad of the results that may fail, which is not
commutative.

The machine of a function, the identity machine, the two compositions, and the feedback are the
operations of the category of the circuits of Katis, Sabadini, and Walters, whose arrows over the
category of sets are the Mealy machines up to an isomorphism of their state spaces, as Example 3.14
of the third version of the paper of Di Lavore, Gianola, Román, Sabadini, and Sobociński states,
and the theory states them over the category of types. The theory takes no quotient: its machines
keep their state spaces, and its laws are equations of the behaviors from given states, which is
what a user of a machine observes. The machine of a function keeps the one state it is given rather
than the unit, and the identity machine is the machine of the identity function.

The operations are those that the classes of Haskell name: the map of the outputs and the map of
the inputs are {lit}`rmap` and {lit}`lmap` of a profunctor, the machines in series and the identity
machine the composition and the identity of a category, the machine of a function {lit}`arr` of an
arrow, the machines side by side `***`, and the feedback {lit}`loop` through a delay, while
{lit}`first` and {lit}`second` are a machine side by side with the identity machine. Their laws are
the theorems below, among them that the map of the outputs is the series with the machine of the
function after the machine and the map of the inputs the series with it before, at the identity
monad and in every lawful monad. Mathlib has no class of a profunctor, a strong profunctor, an
arrow, or a category of such a form, as its profunctors are functors on a category and its
categories hold their laws as equations of morphisms, so the theory declares no instance and states
the laws of the operations themselves.

The machines of the sum of a pair of rational numbers and of the product with a factor are machines
of functions as well, the leaves that a diagram of signals takes without a text of Lean, as every
parameter of theirs is a value.

The feedback takes a machine whose inputs and outputs are pairs, with the value fed back second,
and keeps the value fed back in its state, beside the state of the machine, whereas Katis, Sabadini,
and Walters write the state of the value fed back first. The two products are isomorphic. The value
that a step reads is the one that the step before fed back, and the first one is a part of the
state that the behavior starts from, so a feedback always passes through a delay of one step with
an initial value, and no feedback without a delay can be written. The behavior of the feedback is
stated by the stream of the values fed back, which opens with the first value and goes on with the
second parts of the outputs of the machine upon the inputs paired with it, an equation of streams
with exactly one solution, and the steps of the feedback are those of the machine upon the inputs
paired with the solution.

The laws of the machine of a function, of the identity machine, and of the grouping of machines in
series hold in every lawful monad, as their machines step alike, state for state, without an effect
of their own, while the laws of the feedback are stated in the identity monad alone, where a stream
of the values fed back is a value.
-/

@[expose] public section

namespace Falkara.Simulation

open Falkara.References

universe u

/-- A Mealy machine, which gives from every state upon every input an output and the next state in a
monad.

{cite "jacobs2017introduction"}[Exercise 2.3.2] -/
@[counterpart Jacobs.introductionToCoalgebra "Exercise 2.3.2"]
abbrev MealyMachine (Input Output : Type u) (m : Type u → Type u := Id) [Monad m]
    [LawfulMonad m] :=
  CategoryTheory.Endofunctor.Coalgebra
    (Functor.comp (Functor.comp (binaryProductFunctor.obj Output)
      (CategoryTheory.ofTypeFunctor m)) (exponentFunctor.obj (Opposite.op Input)))

/-- The behavior of a Mealy machine, which gives from every state upon a stream of inputs the stream
of the outputs that the machine gives upon the inputs one after another.

{cite "jacobs2017introduction"}[Definition 2.3.1] -/
@[counterpart Jacobs.introductionToCoalgebra "Definition 2.3.1"]
def MealyMachine.behavior {Input Output : Type u} (machine : MealyMachine Input Output)
    (state : machine.V) (inputs : Stream' Input) : Stream' Output :=
  Stream'.mapAccum
    (fun current input ↦
      let step : Input ⟶ Output × machine.V := machine.str current
      let result : Output × machine.V := step input
      (result.1, result.2))
    state inputs

/-- The steps of a Mealy machine, which gives from every state upon a stream of inputs the stream of
the steps that the machine takes upon the inputs one after another, each an output with the next
state, the behavior of the machine whose output is the whole step.

{cite "jacobs2017introduction"}[generalizes Definition 2.3.1] -/
@[counterpart Jacobs.introductionToCoalgebra "generalizes Definition 2.3.1"]
def MealyMachine.steps {Input Output : Type u} (machine : MealyMachine Input Output)
    (state : machine.V) (inputs : Stream' Input) :
    Stream' ((binaryProductFunctor.obj Output).obj machine.V) :=
  Stream'.mapAccum
    (fun current input ↦
      let step : Input ⟶ Output × machine.V := machine.str current
      let result : Output × machine.V := step input
      (result, result.2))
    state inputs

/-- The machine that maps every output of a Mealy machine by a function, upon the state space of
the machine.

{name}`CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans` -/
@[counterpart Mathlib.library CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans]
def MealyMachine.mapOutput {Input Output MappedOutput : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (machine : MealyMachine Input Output m) (f : (output : Output) → MappedOutput) :
    MealyMachine Input MappedOutput m where
  V := machine.V
  str := TypeCat.ofHom fun state ↦
    let step : Input ⟶ m (Output × machine.V) := machine.str state
    (TypeCat.ofHom fun input ↦
      (fun (result : Output × machine.V) ↦ (f result.1, result.2)) <$> step input :
      Input ⟶ m (MappedOutput × machine.V))

/-- The machine that maps every input by a function before a Mealy machine takes it, upon the state
space of the machine.

{name}`CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans` -/
@[counterpart Mathlib.library CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans]
def MealyMachine.mapInput {Input MappedInput Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (machine : MealyMachine Input Output m) (f : (input : MappedInput) → Input) :
    MealyMachine MappedInput Output m where
  V := machine.V
  str := TypeCat.ofHom fun state ↦
    let step : Input ⟶ m (Output × machine.V) := machine.str state
    (TypeCat.ofHom fun input ↦ step (f input) : MappedInput ⟶ m (Output × machine.V))

/-- The machine that feeds every output of a Mealy machine into another as its input, upon the pairs
of the states of the two machines.

{cite "katis2002feedback"}[Definition 2.4] -/
@[counterpart Katis.feedbackTraceFixedPointSemantics "Definition 2.4"]
def MealyMachine.series {Input Middle Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (first : MealyMachine Input Middle m) (second : MealyMachine Middle Output m) :
    MealyMachine Input Output m where
  V := first.V × second.V
  str := TypeCat.ofHom fun (firstState, secondState) ↦
    let firstStep : Input ⟶ m (Middle × first.V) := first.str firstState
    let secondStep : Middle ⟶ m (Output × second.V) := second.str secondState
    (TypeCat.ofHom fun input ↦
      firstStep input >>= fun (firstResult : Middle × first.V) ↦
        (fun (secondResult : Output × second.V) ↦
          (secondResult.1, firstResult.2, secondResult.2)) <$> secondStep firstResult.1 :
      Input ⟶ m (Output × first.V × second.V))

/-- The machine that runs two Mealy machines side by side, each upon its part of every input, upon
the pairs of the states of the two machines.

{cite "katis2002feedback"}[Definition 2.4] -/
@[counterpart Katis.feedbackTraceFixedPointSemantics "Definition 2.4"]
def MealyMachine.parallel {FirstInput FirstOutput SecondInput SecondOutput : Type u}
    {m : Type u → Type u} [Monad m] [LawfulMonad m]
    (first : MealyMachine FirstInput FirstOutput m)
    (second : MealyMachine SecondInput SecondOutput m) :
    MealyMachine (FirstInput × SecondInput) (FirstOutput × SecondOutput) m where
  V := first.V × second.V
  str := TypeCat.ofHom fun (firstState, secondState) ↦
    let firstStep : FirstInput ⟶ m (FirstOutput × first.V) := first.str firstState
    let secondStep : SecondInput ⟶ m (SecondOutput × second.V) := second.str secondState
    (TypeCat.ofHom fun (firstInput, secondInput) ↦
      Applicative.map₂
        (fun (firstResult : FirstOutput × first.V) (secondResult : SecondOutput × second.V) ↦
          ((firstResult.1, secondResult.1), firstResult.2, secondResult.2))
        (firstStep firstInput) (secondStep secondInput) :
      FirstInput × SecondInput ⟶ m ((FirstOutput × SecondOutput) × first.V × second.V))

/-- The machine of a function, which gives upon every input the value of the function at the input,
upon the type of one state.

{cite "katis2002feedback"}[Section 2.2] -/
@[counterpart Katis.feedbackTraceFixedPointSemantics "Section 2.2"]
def MealyMachine.ofFunction {Input Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (f : (input : Input) → Output) : MealyMachine Input Output m where
  V := PUnit
  str := TypeCat.ofHom fun state ↦
    (TypeCat.ofHom fun input ↦ pure (f input, state) : Input ⟶ m (Output × PUnit))

/-- The identity machine, which gives every input as its output, the machine of the identity
function.

{cite "katis2002feedback"}[Definition 2.4] -/
@[counterpart Katis.feedbackTraceFixedPointSemantics "Definition 2.4"]
def MealyMachine.identity {Value : Type u} {m : Type u → Type u} [Monad m] [LawfulMonad m] :
    MealyMachine Value Value m :=
  MealyMachine.ofFunction fun value ↦ value

/-- The machine that adds the two components of every input, the machine of the sum. -/
@[counterpart none "a machine of a function that a diagram of signals takes as a leaf",
  nolint sourced]
def MealyMachine.add {m : Type → Type} [Monad m] [LawfulMonad m] :
    MealyMachine (Rat × Rat) Rat m :=
  MealyMachine.ofFunction fun pair ↦ pair.1 + pair.2

/-- The machine that multiplies every input by a factor, the machine of the product with the
factor. -/
@[counterpart none "a machine of a function that a diagram of signals takes as a leaf",
  nolint sourced]
def MealyMachine.scale {m : Type → Type} [Monad m] [LawfulMonad m] (factor : Rat) :
    MealyMachine Rat Rat m :=
  MealyMachine.ofFunction fun value ↦ value * factor

/-- The machine that feeds the second part of every output of a Mealy machine back as the second
part of its next input, upon the pairs of a state of the machine and the value fed back.

{cite "katis2002feedback"}[Proposition 2.5] -/
@[counterpart Katis.feedbackTraceFixedPointSemantics "Proposition 2.5"]
def MealyMachine.feedback {Input Output Loop : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (machine : MealyMachine (Input × Loop) (Output × Loop) m) :
    MealyMachine Input Output m where
  V := machine.V × Loop
  str := TypeCat.ofHom fun (state, loop) ↦
    let step : Input × Loop ⟶ m ((Output × Loop) × machine.V) := machine.str state
    (TypeCat.ofHom fun input ↦
      (fun (result : (Output × Loop) × machine.V) ↦ (result.1.1, result.2, result.1.2)) <$>
        step (input, loop) :
      Input ⟶ m (Output × machine.V × Loop))

/-- The behavior of a Mealy machine in a monad, which gives from every state upon a stream of inputs
the stream in the monad of the outputs that the machine gives upon the inputs one after another.

{cite "jacobs2017introduction"}[generalizes Definition 2.3.1] -/
@[counterpart Jacobs.introductionToCoalgebra "generalizes Definition 2.3.1"]
def MealyMachine.behaviorM {Input Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (machine : MealyMachine Input Output m) (state : machine.V)
    (inputs : Stream' Input) : MonadicStream m Output :=
  MonadicStream.mapAccum
    (fun current input ↦
      let step : Input ⟶ m (Output × machine.V) := machine.str current
      (fun (result : Output × machine.V) ↦ (result.1, result.2)) <$> step input)
    state inputs

/-- The steps of a Mealy machine in a monad, which gives from every state upon a stream of inputs
the stream in the monad of the steps that the machine takes upon the inputs one after another, each
an output with the next state.

{cite "jacobs2017introduction"}[generalizes Definition 2.3.1] -/
@[counterpart Jacobs.introductionToCoalgebra "generalizes Definition 2.3.1"]
def MealyMachine.stepsM {Input Output : Type u} {m : Type u → Type u} [Monad m] [LawfulMonad m]
    (machine : MealyMachine Input Output m) (state : machine.V) (inputs : Stream' Input) :
    MonadicStream m ((binaryProductFunctor.obj Output).obj machine.V) :=
  MonadicStream.mapAccum
    (fun current input ↦
      let step : Input ⟶ m (Output × machine.V) := machine.str current
      (fun (result : Output × machine.V) ↦ (result, result.2)) <$> step input)
    state inputs

namespace MealyMachine

/-- The machine that maps every output of a Mealy machine by a function is the image of the machine
under the functor of coalgebras of the natural transformation that maps every output by the
function.

{name}`CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans` -/
@[counterpart Mathlib.library CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans]
theorem mapOutput_eq_functorOfNatTrans_obj {Input Output MappedOutput : Type u}
    {m : Type u → Type u} [Monad m] [LawfulMonad m] (machine : MealyMachine Input Output m)
    (f : (output : Output) → MappedOutput) :
    machine.mapOutput f = (CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans
      (CategoryTheory.Functor.whiskerRight
        (CategoryTheory.Functor.whiskerRight (binaryProductFunctor.map (TypeCat.ofHom f))
          (CategoryTheory.ofTypeFunctor m))
        (exponentFunctor.obj (Opposite.op Input)))).obj machine :=
  rfl

/-- The machine that maps every input by a function before a Mealy machine takes it is the image of
the machine under the functor of coalgebras of the natural transformation that maps every input by
the function.

{name}`CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans` -/
@[counterpart Mathlib.library CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans]
theorem mapInput_eq_functorOfNatTrans_obj {Input MappedInput Output : Type u}
    {m : Type u → Type u} [Monad m] [LawfulMonad m] (machine : MealyMachine Input Output m)
    (f : (input : MappedInput) → Input) :
    machine.mapInput f = (CategoryTheory.Endofunctor.Coalgebra.functorOfNatTrans
      (CategoryTheory.Functor.whiskerLeft
        (Functor.comp (binaryProductFunctor.obj Output) (CategoryTheory.ofTypeFunctor m))
        (exponentFunctor.map (TypeCat.ofHom f).op))).obj machine :=
  rfl

/-- In the identity monad, every prefix of the behavior of a Mealy machine in a monad is the prefix
of its behavior. -/
theorem behaviorM_take {Input Output : Type u} (machine : MealyMachine Input Output)
    (state : machine.V) (inputs : Stream' Input) (count : ℕ) :
    machine.behaviorM state inputs count = (machine.behavior state inputs).take count :=
  MonadicStream.mapAccum_id _ _ _ _

/-- In the identity monad, every prefix of the steps of a Mealy machine in a monad is the prefix of
its steps. -/
theorem stepsM_take {Input Output : Type u} (machine : MealyMachine Input Output)
    (state : machine.V) (inputs : Stream' Input) (count : ℕ) :
    machine.stepsM state inputs count = (machine.steps state inputs).take count :=
  MonadicStream.mapAccum_id _ _ _ _

/-- In every lawful monad, the behavior of a Mealy machine upon a stream of inputs is the stream of
the outputs of its steps. -/
theorem behaviorM_eq_map_stepsM {Input Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (machine : MealyMachine Input Output m) (state : machine.V)
    (inputs : Stream' Input) (count : ℕ) :
    machine.behaviorM state inputs count =
      MonadicStream.map (fun (step : Output × machine.V) ↦ step.1) (machine.stepsM state inputs)
        count := by
  -- The two maps meet on the computation of the pair, which a step of the machine is.
  have h (step : m (Output × machine.V)) :
      (fun (step : Output × machine.V) ↦ (step.1, step.2)) <$> step =
      (fun (result : (Output × machine.V) × machine.V) ↦ (result.1.1, result.2)) <$>
        (fun (step : Output × machine.V) ↦ (step, step.2)) <$> step := by
    rw [Functor.map_map]
  exact (congrArg (MonadicStream.mapAccum · state inputs count)
    (funext fun _ ↦ funext fun _ ↦ h _)).trans (MonadicStream.mapAccum_map _ _ state inputs count)

/-- In every lawful monad, the behavior of the machine that maps every output of a Mealy machine
maps every output of the behavior of the machine. -/
theorem behaviorM_mapOutput {Input Output MappedOutput : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (machine : MealyMachine Input Output m)
    (f : (output : Output) → MappedOutput) (state : machine.V) (inputs : Stream' Input)
    (count : ℕ) :
    (machine.mapOutput f).behaviorM state inputs count =
      MonadicStream.map f (machine.behaviorM state inputs) count := by
  -- The two maps meet on the computation of the pair, which a step of the machine is.
  have h (step : m (Output × machine.V)) :
      (fun (step : MappedOutput × machine.V) ↦ (step.1, step.2)) <$>
        (fun (step : Output × machine.V) ↦ (f step.1, step.2)) <$> step =
      (fun (result : Output × machine.V) ↦ (f result.1, result.2)) <$>
        (fun (step : Output × machine.V) ↦ (step.1, step.2)) <$> step := by
    rw [Functor.map_map, Functor.map_map]
  exact (congrArg (MonadicStream.mapAccum · state inputs count)
    (funext fun _ ↦ funext fun _ ↦ h _)).trans (MonadicStream.mapAccum_map _ f state inputs count)

/-- In every lawful monad, the behavior of the machine that maps every input of a Mealy machine is
the behavior of the machine upon the mapped inputs. -/
theorem behaviorM_mapInput {Input MappedInput Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (machine : MealyMachine Input Output m)
    (f : (input : MappedInput) → Input) (state : machine.V) (inputs : Stream' MappedInput)
    (count : ℕ) :
    (machine.mapInput f).behaviorM state inputs count =
      machine.behaviorM state (inputs.map f) count :=
  MonadicStream.mapAccum_inputs_map (fun current input ↦
    let step : Input ⟶ m (Output × machine.V) := machine.str current
    (fun (result : Output × machine.V) ↦ (result.1, result.2)) <$> step input) f state inputs
    count

/-- In every lawful monad, the behavior of the machine of a function maps every input by the
function and takes no effect. -/
theorem behaviorM_ofFunction {Input Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (f : (input : Input) → Output) (state : PUnit) (inputs : Stream' Input)
    (count : ℕ) :
    (ofFunction (m := m) f).behaviorM state inputs count = pure ((inputs.map f).take count) := by
  induction count generalizing state inputs with
  | zero => rfl
  | succ count ih =>
    refine (MonadicStream.mapAccum_succ _ _ _ _).trans ?_
    -- The step of the machine of a function is the value of the function in the monad.
    change (fun (result : Output × PUnit) ↦ (result.1, result.2)) <$>
      (pure (f inputs.head, state) : m (Output × PUnit)) >>= _ = _
    rw [map_pure]
    exact (pure_bind _ _).trans ((congrArg _ (ih _ _)).trans (by simp [Stream'.take_succ]))

/-- In every lawful monad, the behavior of the identity machine gives the inputs as they are and
takes no effect. -/
theorem behaviorM_identity {Value : Type u} {m : Type u → Type u} [Monad m] [LawfulMonad m]
    (state : PUnit) (inputs : Stream' Value) (count : ℕ) :
    (identity (m := m)).behaviorM state inputs count = pure (inputs.take count) :=
  behaviorM_ofFunction _ state inputs count

/-- In every lawful monad, the behavior of the machine of a function in series with a Mealy machine
is the behavior of the machine that maps every input by the function before the machine takes it.
-/
theorem behaviorM_ofFunction_series {Input MappedInput Output : Type u} {m : Type u → Type u}
    [Monad m] [LawfulMonad m] (machine : MealyMachine Input Output m)
    (f : (input : MappedInput) → Input) (functionState : PUnit) (state : machine.V)
    (inputs : Stream' MappedInput) (count : ℕ) :
    ((ofFunction f).series machine).behaviorM (functionState, state) inputs count =
      (machine.mapInput f).behaviorM state inputs count := by
  -- The step of the machine of the function gives its value in the monad, which the binding
  -- passes on.
  have h (step : Input → m (Output × machine.V)) (input : MappedInput) :
      (fun (result : Output × PUnit × machine.V) ↦ (result.1, result.2)) <$>
        ((pure (f input, functionState) : m (Input × PUnit)) >>= fun firstResult ↦
          (fun (secondResult : Output × machine.V) ↦
            (secondResult.1, firstResult.2, secondResult.2)) <$> step firstResult.1) =
      (fun (result : Output × machine.V) ↦ (result.1, functionState, result.2)) <$>
        (fun (result : Output × machine.V) ↦ (result.1, result.2)) <$> step (f input) := by
    simp [Functor.map_map]
  exact MonadicStream.mapAccum_eq_of_map_state _ _ (fun state ↦ (functionState, state))
    (fun _ _ ↦ h _ _) state inputs count

/-- In every lawful monad, the behavior of a Mealy machine in series with the machine of a function
is the behavior of the machine that maps every output of the machine by the function. -/
theorem behaviorM_series_ofFunction {Input Output MappedOutput : Type u} {m : Type u → Type u}
    [Monad m] [LawfulMonad m] (machine : MealyMachine Input Output m)
    (f : (output : Output) → MappedOutput) (state : machine.V) (functionState : PUnit)
    (inputs : Stream' Input) (count : ℕ) :
    (machine.series (ofFunction f)).behaviorM (state, functionState) inputs count =
      (machine.mapOutput f).behaviorM state inputs count := by
  -- The step of the machine of the function gives its value in the monad, which the map passes
  -- on.
  have h (step : m (Output × machine.V)) :
      (fun (result : MappedOutput × machine.V × PUnit) ↦ (result.1, result.2)) <$>
        (step >>= fun firstResult ↦
          (fun (secondResult : MappedOutput × PUnit) ↦
            (secondResult.1, firstResult.2, secondResult.2)) <$>
            (pure (f firstResult.1, functionState) : m (MappedOutput × PUnit))) =
      (fun (result : MappedOutput × machine.V) ↦ (result.1, result.2, functionState)) <$>
        (fun (result : MappedOutput × machine.V) ↦ (result.1, result.2)) <$>
          (fun (result : Output × machine.V) ↦ (f result.1, result.2)) <$> step := by
    simp [Functor.map_map]
  exact MonadicStream.mapAccum_eq_of_map_state _ _ (fun state ↦ (state, functionState))
    (fun _ _ ↦ h _) state inputs count

/-- In every lawful monad, the behavior of the identity machine in series with a Mealy machine is
the behavior of the machine. -/
theorem behaviorM_identity_series {Input Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (machine : MealyMachine Input Output m) (identityState : PUnit)
    (state : machine.V) (inputs : Stream' Input) (count : ℕ) :
    (identity.series machine).behaviorM (identityState, state) inputs count =
      machine.behaviorM state inputs count :=
  behaviorM_ofFunction_series machine _ identityState state inputs count

/-- In every lawful monad, the behavior of a Mealy machine in series with the identity machine is
the behavior of the machine. -/
theorem behaviorM_series_identity {Input Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (machine : MealyMachine Input Output m) (state : machine.V)
    (identityState : PUnit) (inputs : Stream' Input) (count : ℕ) :
    (machine.series identity).behaviorM (state, identityState) inputs count =
      machine.behaviorM state inputs count := by
  -- The step of the identity gives its input in the monad, which the map passes on.
  have h (step : m (Output × machine.V)) :
      (fun (result : Output × machine.V × PUnit) ↦ (result.1, result.2)) <$>
        (step >>= fun firstResult ↦
          (fun (secondResult : Output × PUnit) ↦
            (secondResult.1, firstResult.2, secondResult.2)) <$>
            (pure (firstResult.1, identityState) : m (Output × PUnit))) =
      (fun (result : Output × machine.V) ↦ (result.1, result.2, identityState)) <$>
        (fun (result : Output × machine.V) ↦ (result.1, result.2)) <$> step := by
    simp [Functor.map_map]
  exact MonadicStream.mapAccum_eq_of_map_state _ _ (fun state ↦ (state, identityState))
    (fun _ _ ↦ h _) state inputs count

/-- In every lawful monad, the behavior of three Mealy machines in series is the same whichever two
of them compose first. -/
theorem behaviorM_series_assoc {Input FirstMiddle SecondMiddle Output : Type u}
    {m : Type u → Type u} [Monad m] [LawfulMonad m] (first : MealyMachine Input FirstMiddle m)
    (second : MealyMachine FirstMiddle SecondMiddle m) (third : MealyMachine SecondMiddle Output m)
    (firstState : first.V) (secondState : second.V) (thirdState : third.V)
    (inputs : Stream' Input) (count : ℕ) :
    ((first.series second).series third).behaviorM ((firstState, secondState), thirdState) inputs
      count =
      (first.series (second.series third)).behaviorM (firstState, secondState, thirdState) inputs
        count := by
  -- The steps of the three machines run in one order under either grouping, as binding is
  -- associative.
  have h (firstStep : m (FirstMiddle × first.V))
      (secondStep : FirstMiddle → m (SecondMiddle × second.V))
      (thirdStep : SecondMiddle → m (Output × third.V)) :
      (fun (result : Output × (first.V × second.V) × third.V) ↦ (result.1, result.2)) <$>
        ((firstStep >>= fun (firstResult : FirstMiddle × first.V) ↦
          (fun (secondResult : SecondMiddle × second.V) ↦
            (secondResult.1, firstResult.2, secondResult.2)) <$> secondStep firstResult.1) >>=
          fun (firstResult : SecondMiddle × first.V × second.V) ↦
            (fun (secondResult : Output × third.V) ↦
              (secondResult.1, firstResult.2, secondResult.2)) <$> thirdStep firstResult.1) =
      (fun (result : Output × first.V × second.V × third.V) ↦
          (result.1, (result.2.1, result.2.2.1), result.2.2.2)) <$>
        (fun (result : Output × first.V × second.V × third.V) ↦ (result.1, result.2)) <$>
          (firstStep >>= fun (firstResult : FirstMiddle × first.V) ↦
            (fun (secondResult : Output × second.V × third.V) ↦
              (secondResult.1, firstResult.2, secondResult.2)) <$>
              (secondStep firstResult.1 >>= fun (secondResult : SecondMiddle × second.V) ↦
                (fun (thirdResult : Output × third.V) ↦
                  (thirdResult.1, secondResult.2, thirdResult.2)) <$>
                  thirdStep secondResult.1)) := by
    simp [map_bind, bind_assoc, bind_map_left, Functor.map_map]
  exact MonadicStream.mapAccum_eq_of_map_state (m := m) _ _
    (fun (state : first.V × second.V × third.V) ↦ ((state.1, state.2.1), state.2.2))
    (fun _ _ ↦ h _ _ _) (firstState, secondState, thirdState) inputs count

/-- The behavior of a Mealy machine at a state upon a stream of inputs opens with the output that
the machine gives upon the first input and goes on with the behavior at the next state upon the rest
of the inputs.

{cite "jacobs2017introduction"}[Exercise 2.3.2.3] -/
@[counterpart Jacobs.introductionToCoalgebra "Exercise 2.3.2.3"]
theorem behavior_eq {Input Output : Type u} (machine : MealyMachine Input Output)
    (state : machine.V) (inputs : Stream' Input) :
    let step : Input ⟶ Output × machine.V := machine.str state
    machine.behavior state inputs =
      Stream'.cons (step inputs.head).1 (machine.behavior (step inputs.head).2 inputs.tail) :=
  Stream'.mapAccum_eq _ _ _

/-- The steps of a Mealy machine at a state upon a stream of inputs open with the step that the
machine takes upon the first input and go on with the steps from the next state upon the rest of
the inputs. -/
theorem steps_eq {Input Output : Type u} (machine : MealyMachine Input Output)
    (state : machine.V) (inputs : Stream' Input) :
    let step : Input ⟶ Output × machine.V := machine.str state
    machine.steps state inputs =
      Stream'.cons (step inputs.head) (machine.steps (step inputs.head).2 inputs.tail) :=
  Stream'.mapAccum_eq _ _ _

/-- The behavior of a Mealy machine at a state upon a stream of inputs is the stream of the outputs
of its steps. -/
theorem behavior_eq_map_steps {Input Output : Type u}
    (machine : MealyMachine Input Output) (state : machine.V) (inputs : Stream' Input) :
    machine.behavior state inputs = (machine.steps state inputs).map Prod.fst :=
  rfl

/-- The behavior of the machine that maps every output of a Mealy machine maps every output of the
behavior of the machine. -/
theorem behavior_mapOutput {Input Output MappedOutput : Type u}
    (machine : MealyMachine Input Output) (f : (output : Output) → MappedOutput)
    (state : machine.V) (inputs : Stream' Input) :
    (machine.mapOutput f).behavior state inputs = (machine.behavior state inputs).map f := by
  refine Stream'.eq_of_bisim (fun first second ↦ ∃ current rest,
    first = (machine.mapOutput f).behavior current rest ∧
      second = (machine.behavior current rest).map f) ?_ ⟨state, inputs, rfl, rfl⟩
  rintro _ _ ⟨current, rest, rfl, rfl⟩
  refine ⟨rfl, _, rest.tail, congrArg Stream'.tail (MealyMachine.behavior_eq _ _ _), ?_⟩
  -- The state of the mapped machine is one of the machine, which a rewrite finds by unfolding.
  erw [MealyMachine.behavior_eq machine current rest, Stream'.map_cons]
  rfl

/-- The behavior of the machine that maps every input before a Mealy machine takes it is the
behavior of the machine upon the mapped inputs. -/
theorem behavior_mapInput {Input MappedInput Output : Type u}
    (machine : MealyMachine Input Output) (f : (input : MappedInput) → Input)
    (state : machine.V) (inputs : Stream' MappedInput) :
    (machine.mapInput f).behavior state inputs = machine.behavior state (inputs.map f) := by
  refine Stream'.eq_of_bisim (fun first second ↦ ∃ current rest,
    first = (machine.mapInput f).behavior current rest ∧
      second = machine.behavior current (rest.map f)) ?_ ⟨state, inputs, rfl, rfl⟩
  rintro _ _ ⟨current, rest, rfl, rfl⟩
  refine ⟨rfl, _, rest.tail, congrArg Stream'.tail (MealyMachine.behavior_eq _ _ _), ?_⟩
  -- The state of the mapped machine is one of the machine, which a rewrite finds by unfolding.
  erw [MealyMachine.behavior_eq machine current (rest.map f)]
  rfl

/-- The behavior of two Mealy machines in series is the behavior of the second upon the behavior of
the first. -/
theorem behavior_series {Input Middle Output : Type u}
    (first : MealyMachine Input Middle) (second : MealyMachine Middle Output)
    (firstState : first.V) (secondState : second.V) (inputs : Stream' Input) :
    (first.series second).behavior (firstState, secondState) inputs =
      second.behavior secondState (first.behavior firstState inputs) := by
  refine Stream'.eq_of_bisim (fun left right ↦ ∃ firstCurrent secondCurrent rest,
    left = (first.series second).behavior (firstCurrent, secondCurrent) rest ∧
      right = second.behavior secondCurrent (first.behavior firstCurrent rest)) ?_
    ⟨firstState, secondState, inputs, rfl, rfl⟩
  rintro _ _ ⟨firstCurrent, secondCurrent, rest, rfl, rfl⟩
  refine ⟨rfl, _, _, rest.tail, congrArg Stream'.tail (MealyMachine.behavior_eq _ _ _), ?_⟩
  -- The state of the composed machine is a pair of states of the machines, which a rewrite finds
  -- by unfolding.
  erw [MealyMachine.behavior_eq first firstCurrent rest,
    MealyMachine.behavior_eq second secondCurrent _]
  rfl

/-- The behavior of two Mealy machines side by side pairs the behavior of the first upon the first
parts of the inputs with the behavior of the second upon the second parts. -/
theorem behavior_parallel {FirstInput FirstOutput SecondInput SecondOutput : Type u}
    (first : MealyMachine FirstInput FirstOutput) (second : MealyMachine SecondInput SecondOutput)
    (firstState : first.V) (secondState : second.V)
    (inputs : Stream' (FirstInput × SecondInput)) :
    (first.parallel second).behavior (firstState, secondState) inputs =
      Stream'.zip Prod.mk (first.behavior firstState (inputs.map Prod.fst))
        (second.behavior secondState (inputs.map Prod.snd)) := by
  refine Stream'.eq_of_bisim (fun left right ↦ ∃ firstCurrent secondCurrent rest,
    left = (first.parallel second).behavior (firstCurrent, secondCurrent) rest ∧
      right = Stream'.zip Prod.mk (first.behavior firstCurrent (rest.map Prod.fst))
        (second.behavior secondCurrent (rest.map Prod.snd))) ?_
    ⟨firstState, secondState, inputs, rfl, rfl⟩
  rintro _ _ ⟨firstCurrent, secondCurrent, rest, rfl, rfl⟩
  refine ⟨rfl, _, _, rest.tail, congrArg Stream'.tail (MealyMachine.behavior_eq _ _ _), ?_⟩
  -- The state of the composed machine is a pair of states of the machines, which a rewrite finds
  -- by unfolding.
  erw [MealyMachine.behavior_eq first firstCurrent _,
    MealyMachine.behavior_eq second secondCurrent _, Stream'.tail_zip]
  rfl

/-- The behavior of the machine of a function maps every input by the function. -/
theorem behavior_ofFunction {Input Output : Type u} (f : (input : Input) → Output)
    (state : PUnit) (inputs : Stream' Input) :
    (ofFunction f).behavior state inputs = inputs.map f := by
  refine Stream'.eq_of_bisim (fun left right ↦ ∃ current rest,
    left = (ofFunction f).behavior current rest ∧ right = rest.map f) ?_ ⟨state, inputs, rfl, rfl⟩
  rintro _ _ ⟨current, rest, rfl, rfl⟩
  exact ⟨rfl, _, rest.tail, congrArg Stream'.tail (MealyMachine.behavior_eq _ _ _), rfl⟩

/-- The behavior of the identity machine gives the inputs as they are. -/
theorem behavior_identity {Value : Type u} (state : PUnit) (inputs : Stream' Value) :
    (identity : MealyMachine Value Value).behavior state inputs = inputs :=
  behavior_ofFunction _ state inputs

/-- The behavior of the machine of the sum gives the sum of the two components of every input. -/
theorem behavior_add (state : PUnit) (inputs : Stream' (Rat × Rat)) :
    (add : MealyMachine (Rat × Rat) Rat).behavior state inputs =
      inputs.map fun pair ↦ pair.1 + pair.2 :=
  behavior_ofFunction _ state inputs

/-- The behavior of the machine of the product with a factor gives every input times the factor. -/
theorem behavior_scale (factor : Rat) (state : PUnit) (inputs : Stream' Rat) :
    (scale factor : MealyMachine Rat Rat).behavior state inputs =
      inputs.map fun value ↦ value * factor :=
  behavior_ofFunction _ state inputs

/-- The behavior of the identity machine in series with a Mealy machine is the behavior of the
machine.

{cite "katis2002feedback"}[Definition 2.4 for behaviors rather than up to an isomorphism of the
state spaces] -/
@[counterpart Katis.feedbackTraceFixedPointSemantics
    "Definition 2.4 for behaviors rather than up to an isomorphism of the state spaces"]
theorem behavior_identity_series {Input Output : Type u} (machine : MealyMachine Input Output)
    (identityState : PUnit) (state : machine.V) (inputs : Stream' Input) :
    (identity.series machine).behavior (identityState, state) inputs =
      machine.behavior state inputs :=
  (behavior_series _ _ _ _ _).trans (congrArg _ (behavior_identity _ _))

/-- The behavior of a Mealy machine in series with the identity machine is the behavior of the
machine.

{cite "katis2002feedback"}[Definition 2.4 for behaviors rather than up to an isomorphism of the
state spaces] -/
@[counterpart Katis.feedbackTraceFixedPointSemantics
    "Definition 2.4 for behaviors rather than up to an isomorphism of the state spaces"]
theorem behavior_series_identity {Input Output : Type u} (machine : MealyMachine Input Output)
    (state : machine.V) (identityState : PUnit) (inputs : Stream' Input) :
    (machine.series identity).behavior (state, identityState) inputs =
      machine.behavior state inputs :=
  (behavior_series _ _ _ _ _).trans (behavior_identity _ _)

/-- The behavior of the machine of a function in series with a Mealy machine is the behavior of the
machine that maps every input by the function before the machine takes it. -/
theorem behavior_ofFunction_series {Input MappedInput Output : Type u}
    (machine : MealyMachine Input Output) (f : (input : MappedInput) → Input)
    (functionState : PUnit) (state : machine.V) (inputs : Stream' MappedInput) :
    ((ofFunction f).series machine).behavior (functionState, state) inputs =
      (machine.mapInput f).behavior state inputs :=
  ((behavior_series _ _ _ _ _).trans (congrArg _ (behavior_ofFunction _ _ _))).trans
    (behavior_mapInput _ _ _ _).symm

/-- The behavior of a Mealy machine in series with the machine of a function is the behavior of the
machine that maps every output of the machine by the function. -/
theorem behavior_series_ofFunction {Input Output MappedOutput : Type u}
    (machine : MealyMachine Input Output) (f : (output : Output) → MappedOutput)
    (state : machine.V) (functionState : PUnit) (inputs : Stream' Input) :
    (machine.series (ofFunction f)).behavior (state, functionState) inputs =
      (machine.mapOutput f).behavior state inputs :=
  ((behavior_series _ _ _ _ _).trans (behavior_ofFunction _ _ _)).trans
    (behavior_mapOutput _ _ _ _).symm

/-- The behavior of three Mealy machines in series is the same whichever two of them compose
first.

{cite "dilavore2022span"}[Proposition 3.10 for behaviors rather than up to an isomorphism of the
state spaces] -/
@[counterpart DiLavore.spanGraph
    "Proposition 3.10 for behaviors rather than up to an isomorphism of the state spaces"]
theorem behavior_series_assoc {Input FirstMiddle SecondMiddle Output : Type u}
    (first : MealyMachine Input FirstMiddle) (second : MealyMachine FirstMiddle SecondMiddle)
    (third : MealyMachine SecondMiddle Output) (firstState : first.V) (secondState : second.V)
    (thirdState : third.V) (inputs : Stream' Input) :
    ((first.series second).series third).behavior ((firstState, secondState), thirdState) inputs =
      (first.series (second.series third)).behavior (firstState, secondState, thirdState)
        inputs :=
  ((behavior_series _ _ _ _ _).trans (congrArg _ (behavior_series _ _ _ _ _))).trans
    ((behavior_series _ _ _ _ _).trans (behavior_series _ _ _ _ _)).symm

/-- The steps of a Mealy machine upon the inputs paired with the values that the machine with
feedback feeds back, the first value first, are the steps of the machine with feedback, each with
the value that it feeds back beside its output. -/
theorem steps_feedback {Input Output Loop : Type u}
    (machine : MealyMachine (Input × Loop) (Output × Loop)) (state : machine.V) (loop : Loop)
    (inputs : Stream' Input) :
    machine.steps state (Stream'.zip Prod.mk inputs (Stream'.cons loop
      ((machine.feedback.steps (state, loop) inputs).map fun step ↦ step.2.2))) =
      (machine.feedback.steps (state, loop) inputs).map
        fun step ↦ ((step.1, step.2.2), step.2.1) := by
  refine Stream'.eq_of_bisim (fun left right ↦ ∃ current loop rest,
    left = machine.steps current (Stream'.zip Prod.mk rest (Stream'.cons loop
      ((machine.feedback.steps (current, loop) rest).map fun step ↦ step.2.2))) ∧
      right = (machine.feedback.steps (current, loop) rest).map
        fun step ↦ ((step.1, step.2.2), step.2.1)) ?_ ⟨state, loop, inputs, rfl, rfl⟩
  rintro _ _ ⟨current, loop, rest, rfl, rfl⟩
  refine ⟨rfl, _, _, rest.tail, ?_,
    congrArg Stream'.tail (congrArg (Stream'.map _) (MealyMachine.steps_eq _ _ _))⟩
  -- The values that the machine with feedback feeds back open with the one of its first step.
  rw [← Stream'.eta ((machine.feedback.steps (current, loop) rest).map fun step ↦ step.2.2)]
  erw [MealyMachine.steps_eq machine current, MealyMachine.steps_eq machine.feedback]
  rfl

/-- Upon every state of a Mealy machine, first value fed back, and stream of inputs, exactly one
stream of the values fed back opens with the first value and goes on with the second parts of the
outputs that the machine gives upon the inputs paired with the stream. -/
theorem existsUnique_loops_feedback {Input Output Loop : Type u}
    (machine : MealyMachine (Input × Loop) (Output × Loop)) (state : machine.V)
    (initial : Loop) (inputs : Stream' Input) :
    ∃! loops : Stream' Loop, loops = Stream'.cons initial
      ((machine.behavior state (Stream'.zip Prod.mk inputs loops)).map Prod.snd) := by
  -- The values that the machine with feedback feeds back are one, as its steps are those of the
  -- machine upon the inputs paired with them.
  have stored : Stream'.cons initial
      ((machine.feedback.steps (state, initial) inputs).map fun step ↦ step.2.2) =
      Stream'.cons initial ((machine.behavior state (Stream'.zip Prod.mk inputs (Stream'.cons
        initial ((machine.feedback.steps (state, initial) inputs).map fun step ↦ step.2.2)))).map
          Prod.snd) := by
    rw [behavior_eq_map_steps, steps_feedback, Stream'.map_map, Stream'.map_map]
    rfl
  refine ⟨_, stored, fun loops h ↦ Stream'.eq_of_bisim (fun first second ↦ ∃ current loop rest,
    first = Stream'.cons loop
      ((machine.behavior current (Stream'.zip Prod.mk rest first)).map Prod.snd) ∧
    second = Stream'.cons loop
      ((machine.behavior current (Stream'.zip Prod.mk rest second)).map Prod.snd)) ?_
    ⟨state, initial, inputs, h, stored⟩⟩
  rintro first second ⟨current, loop, rest, hFirst, hSecond⟩
  -- Every such stream opens with the first value and goes on with such a stream from the next
  -- state, the value fed back, and the rest of the inputs.
  have next (loops : Stream' Loop) (h : loops = Stream'.cons loop
      ((machine.behavior current (Stream'.zip Prod.mk rest loops)).map Prod.snd)) :
      let step : Input × Loop ⟶ (Output × Loop) × machine.V := machine.str current
      loops.head = loop ∧ loops.tail = Stream'.cons (step (rest.head, loop)).1.2
        ((machine.behavior (step (rest.head, loop)).2
          (Stream'.zip Prod.mk rest.tail loops.tail)).map Prod.snd) := by
    have head : loops.head = loop := by rw [h]; rfl
    refine ⟨head, ?_⟩
    conv_lhs => rw [h]
    erw [Stream'.tail_cons, MealyMachine.behavior_eq, Stream'.map_cons, Stream'.head_zip,
      Stream'.tail_zip, head]
  exact ⟨(next first hFirst).1.trans (next second hSecond).1.symm, _, _, _, (next first hFirst).2,
    (next second hSecond).2⟩

/-- The behavior of the machine that feeds back the second part of every output of a Mealy machine
gives the first parts of the outputs that the machine gives upon the inputs paired with the stream
of the values fed back, the stream that opens with the first value and goes on with the second
parts of those outputs. -/
theorem behavior_feedback_of_eq {Input Output Loop : Type u}
    (machine : MealyMachine (Input × Loop) (Output × Loop)) (state : machine.V)
    (initial : Loop) (inputs : Stream' Input) (loops : Stream' Loop)
    (h : loops = Stream'.cons initial
      ((machine.behavior state (Stream'.zip Prod.mk inputs loops)).map Prod.snd)) :
    machine.feedback.behavior (state, initial) inputs =
      (machine.behavior state (Stream'.zip Prod.mk inputs loops)).map Prod.fst := by
  -- The stream is the one of the values that the machine with feedback feeds back.
  have stored : Stream'.cons initial
      ((machine.feedback.steps (state, initial) inputs).map fun step ↦ step.2.2) =
      Stream'.cons initial ((machine.behavior state (Stream'.zip Prod.mk inputs (Stream'.cons
        initial ((machine.feedback.steps (state, initial) inputs).map fun step ↦ step.2.2)))).map
          Prod.snd) := by
    rw [behavior_eq_map_steps, steps_feedback, Stream'.map_map, Stream'.map_map]
    rfl
  rw [(existsUnique_loops_feedback machine state initial inputs).unique h stored,
    behavior_eq_map_steps, steps_feedback, Stream'.map_map, Stream'.map_map]
  rfl

/-- Upon inputs that open with a list, the behavior of a Mealy machine opens with as many outputs
as the list, the same whatever follows the list.

{cite "jacobs2017introduction"}[Exercise 2.3.2.3] -/
@[counterpart Jacobs.introductionToCoalgebra "Exercise 2.3.2.3"]
theorem take_behavior_append {Input Output : Type u} (machine : MealyMachine Input Output)
    (state : machine.V) (inputs : List Input) (rest other : Stream' Input) :
    (machine.behavior state (inputs ++ₛ rest)).take inputs.length =
      (machine.behavior state (inputs ++ₛ other)).take inputs.length :=
  Stream'.take_mapAccum_append _ state inputs rest other

/-- In a commutative lawful monad, the behavior of two Mealy machines in series is the behavior of
the second upon the behavior of the first, whatever follows it. -/
theorem behaviorM_series {Input Middle Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] [CommApplicative m] (first : MealyMachine Input Middle m)
    (second : MealyMachine Middle Output m) (firstState : first.V) (secondState : second.V)
    (inputs : Stream' Input) (rest : Stream' Middle) (count : ℕ) :
    (first.series second).behaviorM (firstState, secondState) inputs count =
      first.behaviorM firstState inputs count >>= fun middles ↦
        second.behaviorM secondState (middles ++ₛ rest) count := by
  -- The maps of the pairs of a step are the identity, which the law of the combinator leaves out.
  have h (firstStep : m (Middle × first.V)) (secondStep : Middle → m (Output × second.V)) :
      (fun (result : Output × first.V × second.V) ↦ (result.1, result.2)) <$>
        (firstStep >>= fun (firstResult : Middle × first.V) ↦
          (fun (secondResult : Output × second.V) ↦
            (secondResult.1, firstResult.2, secondResult.2)) <$> secondStep firstResult.1) =
      ((fun (result : Middle × first.V) ↦ (result.1, result.2)) <$> firstStep) >>=
        fun firstResult ↦
          (fun (secondResult : Output × second.V) ↦
            (secondResult.1, firstResult.2, secondResult.2)) <$>
            (fun (result : Output × second.V) ↦ (result.1, result.2)) <$>
              secondStep firstResult.1 := by
    simp [map_bind, Functor.map_map]
  exact (congrArg (MonadicStream.mapAccum · (firstState, secondState) inputs count)
    (funext fun current ↦ funext fun input ↦ h _ _)).trans
    (MonadicStream.mapAccum_series
      (fun current input ↦
        let step : Input ⟶ m (Middle × first.V) := first.str current
        (fun (result : Middle × first.V) ↦ (result.1, result.2)) <$> step input)
      (fun current input ↦
        let step : Middle ⟶ m (Output × second.V) := second.str current
        (fun (result : Output × second.V) ↦ (result.1, result.2)) <$> step input)
      firstState secondState inputs rest count)

/-- In a commutative lawful monad, the behavior of two Mealy machines side by side pairs their
behaviors upon the parts of the inputs. -/
theorem behaviorM_parallel {FirstInput FirstOutput SecondInput SecondOutput : Type u}
    {m : Type u → Type u} [Monad m] [LawfulMonad m] [CommApplicative m]
    (first : MealyMachine FirstInput FirstOutput m)
    (second : MealyMachine SecondInput SecondOutput m) (firstState : first.V)
    (secondState : second.V) (inputs : Stream' (FirstInput × SecondInput)) (count : ℕ) :
    (first.parallel second).behaviorM (firstState, secondState) inputs count =
      Applicative.map₂ List.zip (first.behaviorM firstState (inputs.map Prod.fst) count)
        (second.behaviorM secondState (inputs.map Prod.snd) count) := by
  -- The maps of the pairs of a step are the identity, which the law of the combinator leaves out.
  have h (firstStep : m (FirstOutput × first.V)) (secondStep : m (SecondOutput × second.V)) :
      (fun (result : (FirstOutput × SecondOutput) × first.V × second.V) ↦
          (result.1, result.2)) <$>
        Applicative.map₂
          (fun (firstResult : FirstOutput × first.V) (secondResult : SecondOutput × second.V) ↦
            ((firstResult.1, secondResult.1), firstResult.2, secondResult.2))
          firstStep secondStep =
      Applicative.map₂
        (fun (firstResult : FirstOutput × first.V) (secondResult : SecondOutput × second.V) ↦
          ((firstResult.1, secondResult.1), firstResult.2, secondResult.2))
        ((fun (result : FirstOutput × first.V) ↦ (result.1, result.2)) <$> firstStep)
        ((fun (result : SecondOutput × second.V) ↦ (result.1, result.2)) <$> secondStep) := by
    simp [Applicative.map₂_eq_bind, map_bind, Functor.map_map]
  exact (congrArg (MonadicStream.mapAccum · (firstState, secondState) inputs count)
    (funext fun current ↦ funext fun input ↦ h _ _)).trans
    (MonadicStream.mapAccum_parallel
      (fun current input ↦
        let step : FirstInput ⟶ m (FirstOutput × first.V) := first.str current
        (fun (result : FirstOutput × first.V) ↦ (result.1, result.2)) <$> step input)
      (fun current input ↦
        let step : SecondInput ⟶ m (SecondOutput × second.V) := second.str current
        (fun (result : SecondOutput × second.V) ↦ (result.1, result.2)) <$> step input)
      firstState secondState inputs count)

end MealyMachine

end Falkara.Simulation

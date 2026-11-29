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

import Falkara.Counterpart
import Falkara.References

/-!
# Mealy Machine

The module defines the Mealy machines, the coalgebras of the functions from a type of inputs into
the binary products with a type of outputs, their behavior, which maps a stream of inputs to the
stream of the outputs, their steps, which keep the next state beside every output, and the machines
that a machine maps into or that two machines compose into.

## Implementation Notes

The product takes the output before the state, as `StreamCoalgebra` does, whereas the exercise that
names the Mealy machines takes the state first. The two products are isomorphic.

The behavior takes its name from the behavior map of Jacobs, as that of a stream coalgebra does,
and gives a function from the streams of inputs to the streams of outputs, which is causal, as the
exercise describes the final Mealy machine: the output at every position depends on the inputs up
to that position alone, which `take_behavior_append` states upon every stream that opens with a
list. TypeScript writes both streams as streams of Effect, which takes a stream of inputs that may
fail or need services and passes both on to the outputs. The behavior and the steps are the
accumulating map of the step of the machine, `Stream'.mapAccum`, which TypeScript writes by the
accumulating map of Effect. A stream of Effect may end, and the translator assumes that the
accumulating map of Effect gives upon inputs that end the outputs that the behavior opens with upon
every stream that opens with them, as many as the inputs, and ends after them, which no test of a
rule checks, as no test draws inputs that fail or need services.

The behavior and the steps in a monad, `behaviorM` and `stepsM`, are the accumulating map of the
step of the machine in the monad, a stream in the monad by its prefixes, which in the identity
monad are the prefixes of the behavior and of the steps, and which TypeScript writes at the monad
of `EffectFunctor` alone, by the accumulating map of Effect whose step is an effect. The laws of
the maps of the outputs and of the inputs hold in every lawful monad as well.

The machine gives its step upon an input in a lawful monad, the identity monad `Id` unless a monad
is given, as `StreamCoalgebra` does, so that a step may take an effect, such as one of
`EffectFunctor`, and the machines in the identity monad are those of the exercise.

The machines that a machine maps into and that two machines compose into keep the state spaces of
their machines, a pair of them where two machines compose, so that a step of a composed machine is
taken on demand as one of any other. The names of the two compositions are those of circuits, which
a machine in series feeds and a machine in parallel runs beside another. TypeScript takes every one
of them as well with its machine last, so that a machine pipes into it.

The machines that a machine maps into and that two machines compose into are stated for every
lawful monad, by `pure`, `<$>`, `>>=`, and the binary map `Applicative.map₂` alone, and those in the
identity monad are the machines of the exercise, as the operations of the identity monad are the
value, the application, the binding, and the application to two values. The composed machines run
the step of the first machine before the step of the second, so the effects of the steps run in the
order of the machines. Two machines in series bind the step of the second to the output of the
first, which it reads, and two machines side by side take the binary map of their steps, as neither
reads the other. The translator writes every
one of them at the identity monad and at the monad of `EffectFunctor`, and the map of the inputs,
which applies no operation of the monad, for every monad. The behavior of two machines in series or
side by side is the composite of their behaviors in every commutative lawful monad, of which the
identity monad is one, while in another monad the composed machine runs the effects of the two
machines input by input and the composite of their behaviors runs every effect of the first machine
before those of the second, so the two fail with different failures in the monad of the results
that may fail, which is not commutative.
-/

@[expose] public section

namespace Falkara.Simulation

universe u

/-- A Mealy machine, which gives from every state upon every input an output and the next state in a
monad. -/
@[counterpart Jacobs.introductionToCoalgebra "Exercise 2.3.2"
  typescript
    r"A Mealy machine, which gives from every state upon every input an output and the next state in
    a monad."
    (m → "Monad")
    constructor
      r"Creates a Mealy machine from the function that gives from every state upon every input an
      output and the next state."
    effectConstructor
      r"Creates a Mealy machine whose every step is an effect from the function that gives from
      every state upon every input the effect of an output and the next state, taking its types
      from the annotations of the parameters of the function and from the effects it gives."]
abbrev MealyMachine (Input Output : Type u) (m : Type u → Type u := Id) [Monad m]
    [LawfulMonad m] :=
  CategoryTheory.Endofunctor.Coalgebra
    (Functor.comp (Functor.comp (binaryProductFunctor.obj Output)
      (CategoryTheory.ofTypeFunctor m)) (exponentFunctor.obj (Opposite.op Input)))

/-- The behavior of a Mealy machine, which gives from every state upon a stream of inputs the stream
of the outputs that the machine gives upon the inputs one after another. -/
@[counterpart Jacobs.introductionToCoalgebra "Definition 2.3.1"
  typescript
    r"The behavior of a Mealy machine, which gives from every state upon a stream of inputs the
    stream of the outputs that the machine gives upon the inputs one after another."]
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
state, the behavior of the machine whose output is the whole step. -/
@[counterpart Jacobs.introductionToCoalgebra "Definition 2.3.1"
  typescript
    r"The steps of a Mealy machine, which gives from every state upon a stream of inputs the stream
    of the steps that the machine takes upon the inputs one after another, each an output with the
    next state, the behavior of the machine whose output is the whole step."]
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
the machine. -/
@[counterpart
  typescript
    r"The machine that maps every output of a Mealy machine by a function, upon the state space of
    the machine."
    effect
      r"The machine that maps every output of a Mealy machine whose every step is an effect by a
      function, upon the state space of the machine."]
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
space of the machine. -/
@[counterpart
  typescript
    r"The machine that maps every input by a function before a Mealy machine takes it, upon the
    state space of the machine."
    (m → "Monad")]
def MealyMachine.mapInput {Input MappedInput Output : Type u} {m : Type u → Type u} [Monad m]
    [LawfulMonad m] (machine : MealyMachine Input Output m) (f : (input : MappedInput) → Input) :
    MealyMachine MappedInput Output m where
  V := machine.V
  str := TypeCat.ofHom fun state ↦
    let step : Input ⟶ m (Output × machine.V) := machine.str state
    (TypeCat.ofHom fun input ↦ step (f input) : MappedInput ⟶ m (Output × machine.V))

/-- The machine that feeds every output of a Mealy machine into another as its input, upon the pairs
of the states of the two machines. -/
@[counterpart
  typescript
    r"The machine that feeds every output of a Mealy machine into another as its input, upon the
    pairs of the states of the two machines."
    effect
      r"The machine that feeds every output of a Mealy machine whose every step is an effect into
      another as its input, upon the pairs of the states of the two machines, running the effect of
      the first machine before the effect of the second."]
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
the pairs of the states of the two machines. -/
@[counterpart
  typescript
    r"The machine that runs two Mealy machines side by side, each upon its part of every input, upon
    the pairs of the states of the two machines."
    effect
      r"The machine that runs two Mealy machines whose every step is an effect side by side, each
      upon its part of every input, upon the pairs of the states of the two machines, running the
      effect of the first machine before the effect of the second."]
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

/-- The behavior of a Mealy machine in a monad, which gives from every state upon a stream of inputs
the stream in the monad of the outputs that the machine gives upon the inputs one after another. -/
@[counterpart Jacobs.introductionToCoalgebra "Definition 2.3.1"
  typescript
    r"The behavior of a Mealy machine in a monad, which gives from every state upon a stream of
    inputs the stream in the monad of the outputs that the machine gives upon the inputs one after
    another."
    effect
      r"The behavior of a Mealy machine whose every step is an effect, which gives from every state
      upon a stream of inputs the stream of the outputs that the machine gives upon the inputs one
      after another, and fails where a step or the inputs fail."]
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
an output with the next state. -/
@[counterpart Jacobs.introductionToCoalgebra "Definition 2.3.1"
  typescript
    r"The steps of a Mealy machine in a monad, which gives from every state upon a stream of inputs
    the stream in the monad of the steps that the machine takes upon the inputs one after another,
    each an output with the next state."
    effect
      r"The steps of a Mealy machine whose every step is an effect, which gives from every state
      upon a stream of inputs the stream of the steps that the machine takes upon the inputs one
      after another, each an output with the next state, and fails where a step or the inputs
      fail."]
def MealyMachine.stepsM {Input Output : Type u} {m : Type u → Type u} [Monad m] [LawfulMonad m]
    (machine : MealyMachine Input Output m) (state : machine.V) (inputs : Stream' Input) :
    MonadicStream m ((binaryProductFunctor.obj Output).obj machine.V) :=
  MonadicStream.mapAccum
    (fun current input ↦
      let step : Input ⟶ m (Output × machine.V) := machine.str current
      (fun (result : Output × machine.V) ↦ (result, result.2)) <$> step input)
    state inputs

namespace MealyMachine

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
@[counterpart
  typescript
    r"Running a Mealy machine whose every step is an effect gives the outputs of its steps, and the
    same failure."]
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
@[counterpart
  typescript
    r"Running a Mealy machine whose every step is an effect with mapped outputs gives the outputs
    of running it, mapped, and the same failure."]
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
@[counterpart
  typescript
    r"Running a Mealy machine whose every step is an effect with mapped inputs gives what running
    it upon the mapped inputs gives, and the same failure."]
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

/-- The behavior of a Mealy machine at a state upon a stream of inputs opens with the output that
the machine gives upon the first input and goes on with the behavior at the next state upon the rest
of the inputs. -/
@[counterpart
  typescript
    r"Running a Mealy machine upon inputs gives first its output upon the first input and then what
    running it from the next state gives upon the rest of the inputs."]
theorem behavior_eq {Input Output : Type u} (machine : MealyMachine Input Output)
    (state : machine.V) (inputs : Stream' Input) :
    let step : Input ⟶ Output × machine.V := machine.str state
    machine.behavior state inputs =
      Stream'.cons (step inputs.head).1 (machine.behavior (step inputs.head).2 inputs.tail) :=
  Stream'.mapAccum_eq _ _ _

/-- The steps of a Mealy machine at a state upon a stream of inputs open with the step that the
machine takes upon the first input and go on with the steps from the next state upon the rest of
the inputs. -/
@[counterpart
  typescript
    r"Running the steps of a Mealy machine upon inputs gives first its step upon the first input
    and then what running them from the next state gives upon the rest of the inputs."]
theorem steps_eq {Input Output : Type u} (machine : MealyMachine Input Output)
    (state : machine.V) (inputs : Stream' Input) :
    let step : Input ⟶ Output × machine.V := machine.str state
    machine.steps state inputs =
      Stream'.cons (step inputs.head) (machine.steps (step inputs.head).2 inputs.tail) :=
  Stream'.mapAccum_eq _ _ _

/-- The behavior of a Mealy machine at a state upon a stream of inputs is the stream of the outputs
of its steps. -/
@[counterpart
  typescript
    r"Running a Mealy machine gives the outputs of its steps."]
theorem behavior_eq_map_steps {Input Output : Type u}
    (machine : MealyMachine Input Output) (state : machine.V) (inputs : Stream' Input) :
    machine.behavior state inputs = (machine.steps state inputs).map Prod.fst :=
  rfl

/-- The behavior of the machine that maps every output of a Mealy machine maps every output of the
behavior of the machine. -/
@[counterpart
  typescript
    r"Running a Mealy machine with mapped outputs gives the outputs of running it, mapped."]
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
@[counterpart
  typescript
    r"Running a Mealy machine with mapped inputs gives what running it upon the mapped inputs
    gives."]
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
@[counterpart
  typescript
    r"Running two Mealy machines in series gives what running the second upon the outputs of the
    first gives."]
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
@[counterpart
  typescript
    r"Running two Mealy machines side by side gives the pairs of what each gives upon its part of
    the inputs."]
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

/-- Upon inputs that open with a list, the behavior of a Mealy machine opens with as many outputs
as the list, the same whatever follows the list. -/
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

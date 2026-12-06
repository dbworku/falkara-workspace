/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Vocabulary
public import Lean.EnvExtension

/-!
# Rule

The module defines the rules by which a translator reads the constants of Lean that the theory
builds on, such as {name}`Rat`, {name}`Prod.mk`, or {lit}`CategoryTheory.Functor.obj`, and the
record of every rule, which the command {lit}`translation_rule` of {lit}`Translation.Command` fills
while a module compiles and a translator reads when it runs. A rule names a constant, the number of
arguments that an application of it takes, where it holds: at every type, at the type that its first
argument names, such as the sum of rational numbers, or at a type constructor that is a parameter,
such as the map of a monad that a function takes, and its action, a value of a vocabulary of the
core, {module}`Core.Vocabulary`: a former of a type of the core, such as the rational numbers or the
options, a structural part of a term or a type, such as a pair or the object of a functor, a
primitive of a target, an operation of a library that a target implements by a rule of its own, such
as the sum of two rational numbers, a combinator of the wiring of machines, a function of the theory
that the compiler of a diagram of signals applies, such as two machines in series, the erasure of
the application to one of its arguments, or the unfolding of the definition of the constant, such as
{name}`GE.ge`, which is {name}`LE.le` of its arguments in turn. A vector gives a primitive a closed
declaration of the theory whose value the kernel of Lean computes, against which a target checks the
rule that implements the primitive, and a vector of a function gives a function of the theory such a
declaration that applies it, against which a target checks the function that it writes from the
definition. The equation of an instance gives a functor that the theory gives an instance the
theorem that states its action on a morphism at a value, which a translator reads as the body of the
instance, and the sample of a functor that takes functors gives it a declaration that applies it to
functors with instances, at which a translator tests the laws of its instance. The equation of a
value gives a closed declaration the theorem that states its value as a closed term, which the
kernel of Lean checks once, as the theory builds, and a translator reads in place of the reduction
of the declaration.

## Implementation Notes

The record lies apart from the command, as a translator reads it when it runs and the command fills
it while a module compiles, so the record is ordinary code and the command a metaprogram, which
imports this module at both phases.

The vocabularies of the actions lie in the core rather than here, as every reading of Lean
produces them and every target interprets them, while the record holds the rules of this theory.
The record names no target, as a rule and a vector hold for every target alike, and the rule by
which a target implements a primitive lies in the binding of the target.

The rules lie in an extension of the environment, looked up in the entries of every module rather
than in a state of the extension, as a translator imports the theory without the states of the
extensions, as {lit}`Binding.Effect.Export` looks an export up.

A rule at a type constructor that is a parameter holds where the monad of a function is its type
parameter, and a constant without a rule at every type has no rule at any other type, so the map of
a monad that a function takes is never read as the map of the options.

A combinator names a function of the theory by its role, so that the compiler of a diagram names
the function by a rule that the build checks, and leaves the reading of the function as it is, so
the rule of an application is never a combinator, and a reading reads the function of a combinator
as every other function of the theory.
-/

public section

namespace Falkara.Translation

/-- The action of a rule: what a translator reads an application of its constant as. -/
inductive Action where
  /-- A former of a type of the core. -/
  | type (former : Translator.Core.Former)
  /-- A structural part of a type or a term. -/
  | structural (part : Translator.Core.Structural)
  /-- A primitive of a target, applied to the explicit arguments of the application. -/
  | primitive (primitive : Translator.Core.Primitive)
  /-- A combinator of the wiring of machines, which the compiler of a diagram applies and every
  reading reads as the function of the theory that it is. -/
  | combinator (combinator : Translator.Core.Combinator)
  /-- The argument of the application at an index, which the application stands for. -/
  | erase (kept : Nat)
  /-- The definition of the constant unfolded at the arguments, which the application stands
  for. -/
  | unfold
  deriving Repr, DecidableEq

/-- Where a rule holds, by the first argument of an application of its constant. -/
inductive Domain where
  /-- At every first argument. -/
  | every
  /-- At a first argument that a constant names, applied or not. -/
  | constant (name : Lean.Name)
  /-- At a first argument that is a parameter, such as the monad of a function. -/
  | parameter
  deriving Repr, DecidableEq

/-- A rule of a translator: a constant of Lean, the number of arguments that an application of it
takes, where it holds, and its action. -/
structure Rule where
  /-- The constant of Lean. -/
  constant : Lean.Name
  /-- The number of arguments that an application of the constant takes. -/
  arity : Nat
  /-- Where the rule holds. -/
  domain : Domain
  /-- The action of the rule. -/
  action : Action
  deriving Repr, DecidableEq

/-- A vector of a primitive: a closed declaration of the theory that applies the primitive, whose
value the kernel of Lean computes, against which a target checks the rule that implements the
primitive. -/
structure Vector where
  /-- The primitive. -/
  primitive : Translator.Core.Primitive
  /-- The closed declaration. -/
  declaration : Lean.Name
  deriving Repr, DecidableEq

/-- A vector of a function of the theory: a closed declaration of the theory that applies the
function, whose value the kernel of Lean computes, against which a target checks the function that
it writes from the definition. -/
structure FunctionVector where
  /-- The function. -/
  function : Lean.Name
  /-- The closed declaration. -/
  declaration : Lean.Name
  deriving Repr, DecidableEq

/-- The action on morphisms of a functor that the theory gives an instance, as a theorem that
states it at a value: the functor and the theorem. -/
structure InstanceEquation where
  /-- The declaration of the functor. -/
  functor : Lean.Name
  /-- The theorem that states the action of the functor on a morphism at a value. -/
  equation : Lean.Name
  deriving Repr, DecidableEq

/-- A functor that the theory gives an instance and that takes functors, at which a test checks the
laws of the instance: the functor and a declaration of the theory that applies it to functors with
instances, at type parameters of the declaration. -/
structure InstanceSample where
  /-- The declaration of the functor. -/
  functor : Lean.Name
  /-- The declaration that applies the functor to functors with instances. -/
  sample : Lean.Name
  deriving Repr, DecidableEq

/-- The value of a closed declaration of the theory as a theorem that states it, an equation of the
declaration and a closed term, which the kernel of Lean checks once: the value and the theorem. -/
structure ValueEquation where
  /-- The declaration of the value. -/
  value : Lean.Name
  /-- The theorem that states the value. -/
  equation : Lean.Name
  deriving Repr, DecidableEq

/-- An entry of the record: a rule, a vector of a primitive or of a function, the equation of an
instance, the sample of a functor that takes functors, or the equation of a value. -/
inductive Entry where
  /-- A rule of a translator. -/
  | rule (rule : Rule)
  /-- A vector of a primitive. -/
  | vector (vector : Vector)
  /-- A vector of a function of the theory. -/
  | functionVector (vector : FunctionVector)
  /-- The equation of the instance of a functor. -/
  | instanceEquation (equation : InstanceEquation)
  /-- The sample of a functor that takes functors. -/
  | instanceSample (sample : InstanceSample)
  /-- The equation of a value. -/
  | valueEquation (equation : ValueEquation)
  deriving Repr, DecidableEq

/-- The record of the rules and the vectors of a translator. -/
initialize translationExtension : Lean.SimplePersistentEnvExtension Entry Unit ←
  Lean.registerSimplePersistentEnvExtension {
    addEntryFn := fun _ _ ↦ ()
    addImportedFn := fun _ ↦ ()
  }

/-- Gives every entry of the record, those of the imported modules and those of the current one, in
the order of the commands that give them. -/
def entriesOf (environment : Lean.Environment) : List Entry :=
  (List.range environment.header.moduleNames.size).flatMap (fun index ↦
    (translationExtension.getModuleEntries environment index).toList) ++
    -- The extension keeps the entries of the current module with the latest first.
    (translationExtension.getEntries environment).reverse

/-- Gives every rule of the record, in the order of their entries. -/
def rulesOf (environment : Lean.Environment) : List Rule :=
  (entriesOf environment).filterMap fun
    | .rule rule => some rule
    | _ => none

/-- Gives every vector of a primitive, in the order of their entries. -/
def vectorsOf (environment : Lean.Environment) (primitive : Translator.Core.Primitive) :
    List Vector :=
  (entriesOf environment).filterMap fun
    | .vector vector => if vector.primitive == primitive then some vector else none
    | _ => none

/-- Gives every vector of a function of the theory, in the order of their entries. -/
def functionVectorsOf (environment : Lean.Environment) (function : Lean.Name) :
    List FunctionVector :=
  (entriesOf environment).filterMap fun
    | .functionVector vector => if vector.function == function then some vector else none
    | _ => none

/-- Gives the theorem that states the action on morphisms of a functor at a value, where the record
holds one. -/
def instanceEquationOf? (environment : Lean.Environment) (functor : Lean.Name) :
    Option Lean.Name :=
  (entriesOf environment).findSome? fun
    | .instanceEquation equation =>
      if equation.functor == functor then some equation.equation else none
    | _ => none

/-- Gives the declaration that applies a functor that takes functors to functors with instances,
where the record holds one. -/
def instanceSampleOf? (environment : Lean.Environment) (functor : Lean.Name) :
    Option Lean.Name :=
  (entriesOf environment).findSome? fun
    | .instanceSample sample => if sample.functor == functor then some sample.sample else none
    | _ => none

/-- Gives the theorem that states the value of a closed declaration, where the record holds one. -/
def valueEquationOf? (environment : Lean.Environment) (value : Lean.Name) : Option Lean.Name :=
  (entriesOf environment).findSome? fun
    | .valueEquation equation => if equation.value == value then some equation.equation else none
    | _ => none

/-- Gives the rule of an application of a constant to a number of arguments, at the domain of its
first argument, where a rule holds there: a rule at the domain of the first argument before a rule
at every first argument, and never a combinator, which leaves the reading of its function as it
is. -/
def ruleOf? (rules : List Rule) (constant : Lean.Name) (arity : Nat) (domain : Domain) :
    Option Rule :=
  let candidates := rules.filter fun rule ↦ rule.constant == constant && rule.arity == arity &&
    !(rule.action matches .combinator _)
  (candidates.find? fun rule ↦ rule.domain != .every && rule.domain == domain) <|>
    candidates.find? (·.domain == .every)

/-- Gives the constants whose rules take an action, in the order of their rules. -/
def constantsOf (rules : List Rule) (action : Action) : List Lean.Name :=
  (rules.filter (·.action == action)).map (·.constant)

/-- Gives the former of a type of the core that a constant takes, where a rule gives it one,
whatever the arity of the rule. -/
def formerOf? (rules : List Rule) (constant : Lean.Name) : Option Translator.Core.Former :=
  rules.findSome? fun rule ↦
    match rule.action with
    | .type former => if rule.constant == constant then some former else none
    | _ => none

/-- Tells whether a constant takes a structural part by a rule, whatever the arity of the rule. -/
def isStructural (rules : List Rule) (part : Translator.Core.Structural) (constant : Lean.Name) :
    Bool :=
  rules.any fun rule ↦ rule.constant == constant && rule.action == .structural part

end Falkara.Translation

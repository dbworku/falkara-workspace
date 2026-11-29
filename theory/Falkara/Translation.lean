/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Lean.EnvExtension

/-!
# Translation

The module defines the rules by which a translator reads the constants of Lean that the theory
builds on, such as `Rat`, `Prod.mk`, or `CategoryTheory.Functor.obj`, and the record of every
rule, which the command `translation_rule` of `Falkara.TranslationRule` fills while a module
compiles and a translator reads when it runs. A rule names a constant, the number of arguments that
an application of it takes, where it holds: at every type, at the type that its first argument
names, such as the sum of rational numbers, or at a type constructor that is a parameter, such as
the map of a monad that a function takes, and its action: a former of a type of the core, such as
the rational numbers or the options, a structural part of a term or a type, such as a pair or the
object of a functor, a primitive of a target, an operation of a library that a target implements by
a rule of its own, such as the sum of two rational numbers, or the erasure of the application to
one of its arguments. A vector gives a primitive a closed declaration of the theory whose value the
kernel of Lean computes, against which a target checks the rule that implements the primitive. The
equation of an instance gives a functor that the theory gives an instance the theorem that states
its action on a morphism at a value, which a translator reads as the body of the instance, and the
sample of a functor that takes functors gives it a declaration that applies it to functors with
instances, at which a translator tests the laws of its instance. The equation of a value gives a
closed declaration the theorem that states its value as a closed term, which the kernel of Lean
checks once, as the theory builds, and a translator reads in place of the reduction of the
declaration.

## Implementation Notes

The record lies apart from the command, as a translator reads it when it runs and the command fills
it while a module compiles, so the record is ordinary code and the command a metaprogram, which
imports this module at both phases.

A rule names its action by a word, as the command reads it, and every vocabulary lists its values
once, so the words and the values stay one to one.

The rules lie in an extension of the environment, looked up in the entries of every module rather
than in a state of the extension, as a translator imports the theory without the states of the
extensions, as `Falkara.ExportTypeScript` looks an export up.

A former, a structural part, and a primitive are kinds of their own, as a translator reads a former
into a type of the core, takes a structural part apart by its own reading, and passes a primitive
to the rule of its target alone.

A rule at a type constructor that is a parameter holds where the monad of a function is its type
parameter, and a constant without a rule at every type has no rule at any other type, so the map of
a monad that a function takes is never read as the map of the options.
-/

public section

namespace Falkara.Translation

/-- A former of a type of the core that a constant of Lean takes. -/
inductive Former where
  /-- The rational numbers. -/
  | rational
  /-- The strings. -/
  | string
  /-- The booleans. -/
  | boolean
  /-- The type of one value. -/
  | unit
  /-- The options of a type. -/
  | option
  /-- The finite arrays of a type. -/
  | array
  /-- The infinite streams of a type. -/
  | stream
  /-- The sequences of a type, which may end. -/
  | sequence
  /-- The product of two types. -/
  | product
  /-- The binary sum of two types. -/
  | sum
  /-- A computation that reads requirements and gives a result that may fail. -/
  | reader
  /-- A result that may fail. -/
  | except
  /-- The identity monad. -/
  | identity
  /-- The streams in a monad of a type, whose elements come one computation after another. -/
  | monadicStream
  /-- The resumptions of a type of outputs and a type of results, which end in a result where they
  end. -/
  | resumption
  /-- The resumptions in a monad of a type of outputs and a type of results, whose steps come one
  computation after another. -/
  | monadicResumption
  /-- The characters, the code points of Unicode. -/
  | character
  /-- The natural numbers. -/
  | natural
  deriving Repr, DecidableEq

/-- Every former, in the order of its declaration. -/
def Former.all : List Former :=
  [.rational, .string, .boolean, .unit, .option, .array, .stream, .sequence, .product, .sum,
    .reader, .except, .identity, .monadicStream, .resumption, .monadicResumption, .character,
    .natural]

/-- Gives the word that names a former in the command `translation_rule`. -/
def Former.word : Former → String
  | .rational => "rational"
  | .string => "string"
  | .boolean => "boolean"
  | .unit => "unit"
  | .option => "option"
  | .array => "array"
  | .stream => "stream"
  | .sequence => "sequence"
  | .product => "product"
  | .sum => "sum"
  | .reader => "reader"
  | .except => "except"
  | .identity => "identity"
  | .monadicStream => "monadicStream"
  | .resumption => "resumption"
  | .monadicResumption => "monadicResumption"
  | .character => "character"
  | .natural => "natural"

/-- A structural part of a type or a term that a translator takes apart by a reading of its own. -/
inductive Structural where
  /-- The type of the functors between two categories. -/
  | functor
  /-- The object of a functor at an object. -/
  | functorObject
  /-- The morphism of a functor at a morphism. -/
  | functorMap
  /-- The prefunctor that a functor extends. -/
  | toPrefunctor
  /-- The object of a prefunctor at an object. -/
  | prefunctorObject
  /-- The class of the categories. -/
  | category
  /-- The category of types. -/
  | types
  /-- The functor on types of a type constructor. -/
  | typeFunctor
  /-- The identity functor of a category. -/
  | identityFunctor
  /-- The identity morphism of an object. -/
  | identityMorphism
  /-- The composite of two morphisms. -/
  | composition
  /-- The type of the morphisms between two objects of a category. -/
  | hom
  /-- The type of the morphisms between two types. -/
  | typeHom
  /-- The opposite of a type. -/
  | opposite
  /-- The object of the opposite that an object gives. -/
  | toOpposite
  /-- The object that an object of the opposite gives. -/
  | fromOpposite
  /-- The pair of two values. -/
  | pair
  /-- The first component of a pair. -/
  | first
  /-- The second component of a pair. -/
  | second
  /-- The function that a value of a type of functions gives, applied to an argument. -/
  | coercion
  /-- The first element of a stream. -/
  | head
  /-- The morphism of the category of types that a function gives. -/
  | morphism
  /-- The prefix of a resumption at a count of steps, the outputs and the result where it is
  reached, which an evaluation of a vector reads. -/
  | resumptionPrefix
  /-- The character of a code point literal. -/
  | characterLiteral
  /-- The natural number of a literal. -/
  | naturalLiteral
  /-- The list of an element followed by a list. -/
  | arrayCons
  /-- The list without elements. -/
  | arrayNil
  deriving Repr, DecidableEq

/-- Every structural part, in the order of its declaration. -/
def Structural.all : List Structural :=
  [.functor, .functorObject, .functorMap, .toPrefunctor, .prefunctorObject, .category, .types,
    .typeFunctor, .identityFunctor, .identityMorphism, .composition, .hom, .typeHom, .opposite, .toOpposite,
    .fromOpposite, .pair, .first, .second, .coercion, .head, .morphism, .resumptionPrefix,
    .characterLiteral, .naturalLiteral, .arrayCons, .arrayNil]

/-- Gives the word that names a structural part in the command `translation_rule`. -/
def Structural.word : Structural → String
  | .functor => "functor"
  | .functorObject => "functorObject"
  | .functorMap => "functorMap"
  | .toPrefunctor => "toPrefunctor"
  | .prefunctorObject => "prefunctorObject"
  | .category => "category"
  | .types => "types"
  | .typeFunctor => "typeFunctor"
  | .identityFunctor => "identityFunctor"
  | .identityMorphism => "identityMorphism"
  | .composition => "composition"
  | .hom => "hom"
  | .typeHom => "typeHom"
  | .opposite => "opposite"
  | .toOpposite => "toOpposite"
  | .fromOpposite => "fromOpposite"
  | .pair => "pair"
  | .first => "first"
  | .second => "second"
  | .coercion => "coercion"
  | .head => "head"
  | .morphism => "morphism"
  | .resumptionPrefix => "resumptionPrefix"
  | .characterLiteral => "characterLiteral"
  | .naturalLiteral => "naturalLiteral"
  | .arrayCons => "arrayCons"
  | .arrayNil => "arrayNil"

/-- An operation of a library that a target implements by a rule of its own. -/
inductive Primitive where
  /-- A rational number of a natural number literal. -/
  | rationalLiteral
  /-- The negation of a rational number. -/
  | rationalNegate
  /-- The sum of two rational numbers. -/
  | rationalAdd
  /-- The difference of two rational numbers. -/
  | rationalSubtract
  /-- The product of two rational numbers. -/
  | rationalMultiply
  /-- The option that holds a value. -/
  | optionSome
  /-- The option that holds no value. -/
  | optionNone
  /-- The stream of the values that a function gives at the elements of a stream. -/
  | streamMap
  /-- The sequence of the values that a function gives at the elements of a sequence. -/
  | sequenceMap
  /-- The stream of the values that a function gives at the elements of two streams, pairwise. -/
  | streamZip
  /-- The stream of an element followed by a stream. -/
  | streamCons
  /-- The stream after its first element. -/
  | streamTail
  /-- The first element and the rest of a sequence, where it has a first element. -/
  | sequenceDestruct
  /-- The stream that repeats a value. -/
  | streamConst
  /-- The sequence without elements. -/
  | sequenceNil
  /-- The sequence of an element followed by a sequence. -/
  | sequenceCons
  /-- The option of the value that a function gives at the value of an option. -/
  | optionMap
  /-- The stream of the first components of the pairs that a step gives from a seed on, each from
  the second component of the pair before. -/
  | streamUnfold
  /-- The sequence of the first components of the pairs that a step gives from a seed on, each from
  the second component of the pair before, until the step gives none. -/
  | sequenceUnfold
  /-- The right summand of a sum as an option, none where the sum is its left summand. -/
  | sumGetRight
  /-- The sum that is its right summand. -/
  | sumRight
  /-- The stream of the outputs that a step gives from a state upon the elements of a stream one
  after another, each from the state that the step before gives. -/
  | streamMapAccum
  /-- The stream of a state and of every state that a step gives upon the elements of a stream one
  after another. -/
  | streamScan
  /-- The computation of a monad that gives a value. -/
  | monadPure
  /-- The computation of a monad that gives the value that a function gives at the value of a
  computation. -/
  | monadMap
  /-- The computation of a monad that runs a computation and then the computation that a function
  gives at its value. -/
  | monadBind
  /-- The computation that fails with a value. -/
  | computationFail
  /-- The stream in a monad of the first components of the pairs that a step in the monad gives
  from a seed on, each from the second component of the pair before. -/
  | monadicStreamUnfold
  /-- The stream in a monad of the first components of the pairs that a step in the monad gives
  from a seed on, each from the second component of the pair before, until the step gives none. -/
  | monadicStreamUnfoldOption
  /-- The stream in a monad of the outputs that a step in the monad gives from a state upon the
  elements of a stream one after another, each from the state that the step before gives. -/
  | monadicStreamMapAccum
  /-- The stream in a monad of a state and of every state that a step in the monad gives upon the
  elements of a stream one after another. -/
  | monadicStreamScan
  /-- The stream in a monad of the values that a function gives at the elements of a stream in
  the monad. -/
  | monadicStreamMap
  /-- The value that an option holds, and a default where it holds none. -/
  | optionGetD
  /-- The sum whose right summand a function maps, and whose left summand stays as it is. -/
  | sumMap
  /-- The sum that is its left summand. -/
  | sumLeft
  /-- The resumption of the outputs that a step gives from a seed on, each from the state that the
  step before gives, which ends with the result that a step gives. -/
  | resumptionUnfold
  /-- The resumption in a monad of the outputs that a step in the monad gives from a seed on, each
  from the state that the step before gives, which ends with the result that a step gives. -/
  | monadicResumptionUnfold
  /-- The quotient of two rational numbers, and none where the divisor is 0. -/
  | rationalDivide
  /-- The option of the value that a function gives at the values of two options, and none where
  either holds none. -/
  | optionMap₂
  /-- The computation of a monad that runs two computations one after another and gives the value
  that a function gives at their values. -/
  | monadMap₂
  /-- The sequence of the outputs of a resumption, which forgets its result. -/
  | resumptionOutputs
  /-- The stream in a monad of the outputs of a resumption in the monad, which forgets its
  result. -/
  | monadicResumptionOutputs
  /-- The boolean that holds. -/
  | booleanTrue
  /-- The boolean that does not hold. -/
  | booleanFalse
  /-- The list of the characters of a string, one for every code point. -/
  | stringCharacters
  /-- The string of a list of characters. -/
  | stringOfCharacters
  /-- The number of the elements of a list. -/
  | arrayLength
  /-- Whether a natural number is at most another. -/
  | naturalLessEqual
  /-- Whether two booleans both hold. -/
  | booleanAnd
  /-- Whether a boolean does not hold. -/
  | booleanNot
  /-- Whether a predicate holds of every element of a list. -/
  | arrayEvery
  /-- Whether a value is an element of a list. -/
  | arrayContains
  /-- The option of the first element of a list, which holds none where the list is empty. -/
  | arrayHead
  /-- The option of the last element of a list, which holds none where the list is empty. -/
  | arrayLast
  /-- Whether an option holds a value of which a predicate holds. -/
  | optionAny
  /-- The elements of a list before the first of which a predicate does not hold. -/
  | arrayTakeWhile
  /-- The list of the values that a function gives at the elements of a list. -/
  | arrayMap
  /-- The capital of a letter from `a` to `z`, and every other character as it is. -/
  | characterToUpper
  /-- Whether two characters are one. -/
  | characterEquals
  /-- Whether two characters differ. -/
  | characterNotEquals
  deriving Repr, DecidableEq

/-- Every primitive, in the order of its declaration. -/
def Primitive.all : List Primitive :=
  [.rationalLiteral, .rationalNegate, .rationalAdd, .rationalSubtract, .rationalMultiply,
    .optionSome, .optionNone, .streamMap, .sequenceMap, .streamZip, .streamCons, .streamTail,
    .sequenceDestruct, .streamConst, .sequenceNil, .sequenceCons, .optionMap, .streamUnfold,
    .sequenceUnfold, .sumGetRight, .sumRight, .streamMapAccum, .streamScan, .monadPure, .monadMap,
    .monadBind, .computationFail, .monadicStreamUnfold, .monadicStreamUnfoldOption,
    .monadicStreamMapAccum, .monadicStreamScan, .monadicStreamMap, .optionGetD, .sumMap, .sumLeft,
    .resumptionUnfold, .monadicResumptionUnfold, .rationalDivide, .optionMap₂, .monadMap₂,
    .resumptionOutputs, .monadicResumptionOutputs, .booleanTrue, .booleanFalse,
    .stringCharacters, .stringOfCharacters, .arrayLength, .naturalLessEqual, .booleanAnd,
    .booleanNot, .arrayEvery, .arrayContains, .arrayHead, .arrayLast, .optionAny, .arrayTakeWhile,
    .arrayMap, .characterToUpper, .characterEquals, .characterNotEquals]

/-- Gives the word that names a primitive in the command `translation_rule`. -/
def Primitive.word : Primitive → String
  | .rationalLiteral => "rationalLiteral"
  | .rationalNegate => "rationalNegate"
  | .rationalAdd => "rationalAdd"
  | .rationalSubtract => "rationalSubtract"
  | .rationalMultiply => "rationalMultiply"
  | .optionSome => "optionSome"
  | .optionNone => "optionNone"
  | .streamMap => "streamMap"
  | .sequenceMap => "sequenceMap"
  | .streamZip => "streamZip"
  | .streamCons => "streamCons"
  | .streamTail => "streamTail"
  | .sequenceDestruct => "sequenceDestruct"
  | .streamConst => "streamConst"
  | .sequenceNil => "sequenceNil"
  | .sequenceCons => "sequenceCons"
  | .optionMap => "optionMap"
  | .streamUnfold => "streamUnfold"
  | .sequenceUnfold => "sequenceUnfold"
  | .sumGetRight => "sumGetRight"
  | .sumRight => "sumRight"
  | .streamMapAccum => "streamMapAccum"
  | .streamScan => "streamScan"
  | .monadPure => "monadPure"
  | .monadMap => "monadMap"
  | .monadBind => "monadBind"
  | .computationFail => "computationFail"
  | .monadicStreamUnfold => "monadicStreamUnfold"
  | .monadicStreamUnfoldOption => "monadicStreamUnfoldOption"
  | .monadicStreamMapAccum => "monadicStreamMapAccum"
  | .monadicStreamScan => "monadicStreamScan"
  | .monadicStreamMap => "monadicStreamMap"
  | .optionGetD => "optionGetD"
  | .sumMap => "sumMap"
  | .sumLeft => "sumLeft"
  | .resumptionUnfold => "resumptionUnfold"
  | .monadicResumptionUnfold => "monadicResumptionUnfold"
  | .rationalDivide => "rationalDivide"
  | .optionMap₂ => "optionMap₂"
  | .monadMap₂ => "monadMap₂"
  | .resumptionOutputs => "resumptionOutputs"
  | .monadicResumptionOutputs => "monadicResumptionOutputs"
  | .booleanTrue => "booleanTrue"
  | .booleanFalse => "booleanFalse"
  | .stringCharacters => "stringCharacters"
  | .stringOfCharacters => "stringOfCharacters"
  | .arrayLength => "arrayLength"
  | .naturalLessEqual => "naturalLessEqual"
  | .booleanAnd => "booleanAnd"
  | .booleanNot => "booleanNot"
  | .arrayEvery => "arrayEvery"
  | .arrayContains => "arrayContains"
  | .arrayHead => "arrayHead"
  | .arrayLast => "arrayLast"
  | .optionAny => "optionAny"
  | .arrayTakeWhile => "arrayTakeWhile"
  | .arrayMap => "arrayMap"
  | .characterToUpper => "characterToUpper"
  | .characterEquals => "characterEquals"
  | .characterNotEquals => "characterNotEquals"

/-- The action of a rule: what a translator reads an application of its constant as. -/
inductive Action where
  /-- A former of a type of the core. -/
  | type (former : Former)
  /-- A structural part of a type or a term. -/
  | structural (part : Structural)
  /-- A primitive of a target, applied to the explicit arguments of the application. -/
  | primitive (primitive : Primitive)
  /-- The argument of the application at an index, which the application stands for. -/
  | erase (kept : Nat)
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
  primitive : Primitive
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

/-- An entry of the record: a rule, a vector, the equation of an instance, the sample of a functor
that takes functors, or the equation of a value. -/
inductive Entry where
  /-- A rule of a translator. -/
  | rule (rule : Rule)
  /-- A vector of a primitive. -/
  | vector (vector : Vector)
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
def vectorsOf (environment : Lean.Environment) (primitive : Primitive) : List Vector :=
  (entriesOf environment).filterMap fun
    | .vector vector => if vector.primitive == primitive then some vector else none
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
at every first argument. -/
def ruleOf? (rules : List Rule) (constant : Lean.Name) (arity : Nat) (domain : Domain) :
    Option Rule :=
  let candidates := rules.filter fun rule ↦ rule.constant == constant && rule.arity == arity
  (candidates.find? fun rule ↦ rule.domain != .every && rule.domain == domain) <|>
    candidates.find? (·.domain == .every)

/-- Gives the constants whose rules take an action, in the order of their rules. -/
def constantsOf (rules : List Rule) (action : Action) : List Lean.Name :=
  (rules.filter (·.action == action)).map (·.constant)

/-- Gives the former of a type of the core that a constant takes, where a rule gives it one,
whatever the arity of the rule. -/
def formerOf? (rules : List Rule) (constant : Lean.Name) : Option Former :=
  rules.findSome? fun rule ↦
    match rule.action with
    | .type former => if rule.constant == constant then some former else none
    | _ => none

/-- Tells whether a constant takes a structural part by a rule, whatever the arity of the rule. -/
def isStructural (rules : List Rule) (part : Structural) (constant : Lean.Name) : Bool :=
  rules.any fun rule ↦ rule.constant == constant && rule.action == .structural part

end Falkara.Translation

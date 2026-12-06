/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Declaration

/-!
# Specification

The module defines a theorem as a declarative test: the data that the test draws for every variable,
the hypotheses whose breaking values it skips, the values that the leading {lit}`have`s of the
conclusion bind, the two sides of the conclusion, and the way it compares them. It defines as well
a law of the class of functors as a test of an instance: the instance at its type arguments, the
data of the morphisms of the law and of a value of the functor, which the predicate of the law
takes.

## Implementation Notes

A test draws a type variable and the state space of a system at three values, a function from a
type variable as the table of its three values, a stream as a prefix of it, and a system as the
table of its structure, so a draw names the form of the data rather than a schema of a target.

Two streams compare by a prefix of each, as long as the one stream that the test draws or of a fixed
length where it draws none, and an infinite stream has every element of its prefix, which a
sequence need not have.

A test of a law takes every type parameter of the instance at the three values, but the
requirements of a computation, which a test runs without providing any, and an instance of a
functor that takes functors at the instances of a sample of the theory.
-/

public section

namespace Translator.Core

/-- The data that a test draws for a value. -/
inductive Draw where
  /-- One of three values, {lean}`0`, {lean}`1`, and {lean}`2`, for a type variable or a state
  space. -/
  | values
  /-- The value of the type of one value. -/
  | unit
  /-- A rational number. -/
  | rational
  /-- A value of a structure of data of the theory, by its schema. -/
  | schema (reference : Reference)
  /-- An option of the data of its element. -/
  | option (element : Draw)
  /-- A pair of the data of its components, as a tuple. -/
  | tuple (first second : Draw)
  /-- A value of a binary sum, of the data of its left or its right summand. -/
  | result (left right : Draw)
  /-- A record of the data of its fields, by their names. -/
  | record (fields : List (String × Draw))
  /-- The table of a function from type variables, the data of its value at each tuple of three
  values, which the function reads under the names of its parameters. -/
  | table (parameters : List String) (result : Draw)
  /-- A computation that reads requirements and may fail, as the result of the data of the value
  that it fails with or of the value that it gives. -/
  | computation (failure value : Draw)
  /-- A count of the elements of a prefix, one of the counts that the vectors take. -/
  | count
  deriving Repr, BEq

mutual

/-- Tells whether the data that a draw gives differ from the value they stand for, as the table of a
function, or a record with such a field, does. -/
def Draw.reads : Draw → Bool
  | .table .. | .computation .. => true
  | .record fields => Draw.fieldsRead fields
  | .values | .unit | .rational | .schema _ | .option _ | .tuple .. | .result .. | .count => false

/-- Tells whether the data that a draw gives one of the fields of a record differ from its value. -/
def Draw.fieldsRead : List (String × Draw) → Bool
  | [] => false
  | (_, draw) :: rest => draw.reads || Draw.fieldsRead rest

end

/-- Tells whether two values of the data that a draw gives compare in a target: data, a function
whose values compare at each of the three values, and a computation of data by its result. -/
def Draw.compares : Draw → Bool
  | .table _ image => image.compares
  | .computation _ value => !value.reads
  | draw => !draw.reads

/-- A type argument of an instance that a test of a law of the class of functors calls. -/
inductive InstanceArgument where
  /-- The type of the three values that the test draws. -/
  | values
  /-- The requirements of a computation, of which a test provides none. -/
  | requirements
  deriving Repr, DecidableEq

/-- An instance of the class of functors that a test of a law calls: the declaration of its functor,
its type arguments, and the instances of the functors that it takes. -/
inductive LawInstance where
  /-- An instance by the declaration of its functor, its type arguments, and its instances. -/
  | mk (functor : Reference) (typeArguments : List InstanceArgument)
      (instances : List LawInstance)
  deriving Repr, BEq

/-- A law of the class of functors as a test of an instance: the documentation of the law, the
instance, the name of the law, the data that the test draws for every morphism of the law, and the
data of a value of the functor. -/
structure InstanceLaw where
  /-- The documentation of the law. -/
  documentation : Documentation
  /-- The instance. -/
  «instance» : LawInstance
  /-- The name of the law, the field of the class that states it. -/
  law : String
  /-- The data of every morphism of the law, by its name. -/
  morphisms : List (String × Draw)
  /-- The data of a value of the functor. -/
  value : Draw
  deriving Repr, BEq

/-- A variable of a theorem that a test draws. -/
inductive Variable where
  /-- A value by its name and the data that the test draws for it. -/
  | value (name : String) (draw : Draw)
  /-- A stream by its name, drawn as a prefix of the data of its elements, with a first element
  where the theorem takes the first element of the stream. -/
  | stream (name : String) (element : Draw) (headed : Bool)
  /-- A system by its name, drawn as the table of its structure, the one field of the declaration
  of its kind, with whether its every step is a computation. -/
  | system (name : String) (declaration : Reference) (field : String) (table : Draw)
      (computation : Bool)
  deriving Repr, BEq

/-- A hypothesis of a theorem, an equation or the negation of one, whose breaking values a test
skips. -/
structure Hypothesis where
  /-- Whether the hypothesis is an equation rather than its negation. -/
  equal : Bool
  /-- The left side. -/
  left : Term
  /-- The right side. -/
  right : Term
  deriving Repr, BEq

/-- The way a test compares the two sides of a conclusion. -/
inductive Comparison where
  /-- As values. -/
  | values
  /-- By a prefix of each, as long as the stream of the name where the test draws one and of a
  fixed length otherwise, requiring of an infinite stream that its prefix has every element. -/
  | prefix (stream : Option String) (infinite : Bool)
  /-- Two streams of computations by the result of a prefix of each, as long as the count of the
  name and at most as long as the stream of the name where the test draws one. -/
  | computation (count : String) (stream : Option String)
  deriving Repr, BEq

/-- A theorem as a declarative test. -/
structure Specification where
  /-- The name of the test. -/
  name : String
  /-- The documentation of the test. -/
  documentation : Documentation
  /-- The variables that the test draws, in the order of the theorem. -/
  variables : List Variable
  /-- The hypotheses, in the order of the theorem. -/
  hypotheses : List Hypothesis
  /-- The values that the leading {lit}`have`s of the conclusion bind, by their names. -/
  haves : List (String × Term)
  /-- The left side of the conclusion. -/
  left : Term
  /-- The right side of the conclusion. -/
  right : Term
  /-- The way the test compares the two sides. -/
  comparison : Comparison
  /-- Whether the theorem holds in every lawful monad, which the test takes at the monad of the
  computations that read requirements and may fail. -/
  computation : Bool := false
  deriving Repr, BEq

/-- The value that the kernel of Lean computes for a vector: a value, the values of the first
elements of a stream or a sequence, or the result of a computation, the value that it fails with
or the value that it gives, as the left and the right summand of a sum. -/
inductive Expected where
  /-- A value. -/
  | value (value : Value)
  /-- The values of the first elements of a stream or a sequence. -/
  | prefix (values : List Value)
  /-- The result of a computation, the value that it fails with or the value that it gives. -/
  | result (result : Value ⊕ Value)
  /-- The results of the computations of the prefixes of a stream in a monad at every count from
  0 on, each the value that it fails with or the prefix that it gives. -/
  | prefixes (results : List (Value ⊕ Value))
  /-- The prefixes of a resumption, or the results of the computations of the prefixes of a
  resumption in a monad, at every count of steps from 0 on, each the value that it fails with, or
  the outputs and the result where it is reached. -/
  | resumptionPrefixes (results : List (Value ⊕ (List Value × Option Value)))
  deriving Repr, BEq

/-- A vector of a primitive as a check of the rule of a target: the term that applies the
primitive and the value that the kernel of Lean computes for it. -/
structure Vector where
  /-- The primitive. -/
  primitive : Primitive
  /-- The term that applies the primitive. -/
  term : Term
  /-- The value that the kernel of Lean computes for the term. -/
  expected : Expected
  deriving Repr, BEq

/-- A vector of a function of the theory as a check of the function that a target writes from its
definition: the name of the test, its documentation, the term that applies the function, the value
that the kernel of Lean computes for it, and whether the term computes in the monad of the
computations that read requirements and may fail, at which it calls every function in a monad. -/
structure FunctionVector where
  /-- The name of the test. -/
  name : String
  /-- The documentation of the test. -/
  documentation : Documentation
  /-- The term that applies the function. -/
  term : Term
  /-- The value that the kernel of Lean computes for the term. -/
  expected : Expected
  /-- Whether the term computes in the monad of the computations. -/
  computation : Bool
  deriving Repr, BEq

end Translator.Core

/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Semantics.Interpretation
public import Translator.Target.Effect.Declaration.Name

import all Translator.Target.Effect.Declaration
import all Translator.Target.Effect.Term

/-!
# Fragment

The module defines the covered fragment of the core, the primitives that a term applies, the
declarations of the theory that it names with the number of their arguments, the names that it
binds, and the names that the expression of a declaration it names may read, of which a term free
of capture binds none.

## Implementation Notes

The fragment covers a variable, a natural number below $`2^{53}`, a character, a string of fewer
than $`2^{32}` code points, a list of fewer than $`2^{32}` elements, an element of a pair, a field
of a structure, of a pair that names its fields, and of a record, a pair, one that names its fields
by two distinct names among them, an application of a function and of a morphism, a function by a
pattern without names of fields, the morphism that a function gives, a structure and a bundled
structure of distinct fields, a declaration of the theory, and a primitive, the natural number of a
rational literal as the argument of the literal alone, and the one value of the type of one value,
which the lowering writes as the literal {lit}`undefined`. It covers as well a positional
function of several parameters by patterns without names of fields and the call of a function with
all of its arguments at once, but for the one value of the type of one value alone, which the
lowering writes as a call without arguments, whose value the host may give apart from the call with
{lit}`undefined`, alongside the call without arguments of a declaration that takes type parameters
alone, which the module writes as a function without parameters and whose representation states the
call. In the place of the body of a function, it covers as well a binding, of a value in the place
of an expression, and a choice of which a branch binds a value, the choice between two blocks, which
evaluates the condition that the rule of the choice writes to the value of the branch that it
chooses, so it keeps the meaning that the assumption of the rule gives. In the place of an
expression it leaves both out, as the lowering writes their statements before the expression, in the
block around it, with the statements that follow in each block of a choice. The proofs take a block
as the call of an arrow function without parameters whose body is the block, which gives what the
block gives, though the lowering writes no such call. It leaves out a pattern that names its
fields, as the lowering writes it as a pattern of an object, which the model takes apart only on a
literal object. The meaning leaves out every other term, the integer of a rational literal outside
the literal among them, which means nothing there.
-/

@[expose] public section

namespace Translator.Core

/-- Tells whether a pattern takes no pair apart by the names of its fields. -/
def Pattern.covered : Pattern → Bool
  | .name _ | .unit => true
  | .pair none first second => first.covered && second.covered
  | .pair (some _) _ _ => false

mutual

/-- Tells whether a term lies in the fragment that the certificate covers, in the place of the body
of a function where {lit}`block` holds, which takes a block, and in the place of an expression
otherwise. -/
def Term.covered : Term → (block : Bool) → Bool
  | .bound _, _ | .character _, _ | .unit, _ => true
  | .text value, _ => decide (value.toList.length < 2 ^ 32)
  | .number value, _ => decide (value < 2 ^ 53)
  | .array elements, _ => decide (elements.length < 2 ^ 32) && Term.coveredAll elements
  | .element term _, _ | .field term _, _ | .morphism term, _ => term.covered false
  | .pair none first second, _ | .applyMorphism first second, _ =>
    first.covered false && second.covered false
  | .bind _ value body, block => block && value.covered false && body.covered true
  | .pair (some (firstName, secondName)) first second, _ =>
    firstName != secondName && first.covered false && second.covered false
  | .lambda binders body _, _ => binders.all (·.pattern.covered) && body.covered true
  | .construct _ _ fields, _ => decide (fields.map (·.1)).Nodup && Term.coveredFields fields
  | .global _ arguments, _ => Term.coveredAll arguments
  | .call (.global _ []) [], _ => true
  | .call function (first :: rest), _ =>
    function.covered false && Term.coveredAll (first :: rest)
  | .primitive .booleanCond [condition, whenTrue, whenFalse], block =>
    condition.covered false && whenTrue.covered block && whenFalse.covered block
  | .primitive .rationalLiteral [.natural _], _ => true
  | .primitive .rationalLiteral _, _ => false
  | .primitive _ arguments, _ => Term.coveredAll arguments
  | _, _ => false

/-- Tells whether every term of a list lies in the fragment that the certificate covers. -/
def Term.coveredAll : List Term → Bool
  | [] => true
  | term :: rest => term.covered false && Term.coveredAll rest

/-- Tells whether the value of every field lies in the fragment that the certificate covers. -/
def Term.coveredFields : List (String × Term) → Bool
  | [] => true
  | (_, term) :: rest => term.covered false && Term.coveredFields rest

end

mutual

/-- Gives every primitive that a term applies, in order. -/
def Term.primitives : Term → List Primitive
  | .array terms | .global _ terms => Term.primitivesAll terms
  | .element term _ | .field term _ | .morphism term | .functorMap _ term | .lambda _ term _ =>
    term.primitives
  | .pair _ first second | .applyMorphism first second
  | .bind _ first second => first.primitives ++ second.primitives
  | .call function arguments => function.primitives ++ Term.primitivesAll arguments
  | .construct _ _ fields => Term.primitivesFields fields
  | .primitive applied arguments => applied :: Term.primitivesAll arguments
  | .bound _ | .sample _ | .natural _ | .number _ | .numeral .. | .character _ | .text _ | .unit =>
    []

/-- Gives every primitive that the terms of a list apply, in order. -/
def Term.primitivesAll : List Term → List Primitive
  | [] => []
  | term :: rest => term.primitives ++ Term.primitivesAll rest

/-- Gives every primitive that the values of the fields apply, in order. -/
def Term.primitivesFields : List (String × Term) → List Primitive
  | [] => []
  | (_, term) :: rest => term.primitives ++ Term.primitivesFields rest

end

mutual

/-- Gives every declaration of the theory that a term names, with the number of the arguments
that the term calls it with at once, or none where the term names it without a call, in order. -/
def Term.globals : Term → List (Reference × Option ℕ)
  | .array terms | .primitive _ terms => Term.globalsAll terms
  | .element term _ | .field term _ | .morphism term | .functorMap _ term | .lambda _ term _ =>
    term.globals
  | .pair _ first second | .applyMorphism first second
  | .bind _ first second => first.globals ++ second.globals
  | .call (.global reference []) [] => [(reference, some 0)]
  | .call function arguments => function.globals ++ Term.globalsAll arguments
  | .construct _ _ fields => Term.globalsFields fields
  | .global reference arguments =>
    (reference, if arguments.isEmpty then none else some arguments.length) ::
      Term.globalsAll arguments
  | .bound _ | .sample _ | .natural _ | .number _ | .numeral .. | .character _ | .text _ | .unit =>
    []

/-- Gives every declaration of the theory that the terms of a list name, with the number of their
arguments, in order. -/
def Term.globalsAll : List Term → List (Reference × Option ℕ)
  | [] => []
  | term :: rest => term.globals ++ Term.globalsAll rest

/-- Gives every declaration of the theory that the values of the fields name, with the number of
their arguments, in order. -/
def Term.globalsFields : List (String × Term) → List (Reference × Option ℕ)
  | [] => []
  | (_, term) :: rest => term.globals ++ Term.globalsFields rest

end

mutual

/-- Gives every name that a function or a binding of a term binds, in order. -/
def Term.boundNames : Term → List String
  | .array terms | .global _ terms | .primitive _ terms => Term.boundNamesAll terms
  | .element term _ | .field term _ | .morphism term | .functorMap _ term => term.boundNames
  | .pair _ first second | .applyMorphism first second =>
    first.boundNames ++ second.boundNames
  | .call function arguments => function.boundNames ++ Term.boundNamesAll arguments
  | .lambda binders body _ =>
    (binders.flatMap fun binder ↦ binder.pattern.names) ++ body.boundNames
  | .bind name value body => name :: (value.boundNames ++ body.boundNames)
  | .construct _ _ fields => Term.boundNamesFields fields
  | .bound _ | .sample _ | .natural _ | .number _ | .numeral .. | .character _ | .text _ | .unit =>
    []

/-- Gives every name that the terms of a list bind, in order. -/
def Term.boundNamesAll : List Term → List String
  | [] => []
  | term :: rest => term.boundNames ++ Term.boundNamesAll rest

/-- Gives every name that the values of the fields bind, in order. -/
def Term.boundNamesFields : List (String × Term) → List String
  | [] => []
  | (_, term) :: rest => term.boundNames ++ Term.boundNamesFields rest

end

/-- Gives every name that the expression of a declaration of the theory may read in the module of
the declaration, at every monad that a function is written at. -/
def Reference.valueNames (reference : Reference) : List String :=
  [Effect.valueNameOf reference,
    Effect.valueNameOf (Effect.functionReferenceOf (some (.computation "" "")) reference)]

/-- Gives every name that the constructor of a structure of the theory, or the primitive constructor
of a bundled structure, may read in the module of the structure. -/
def Reference.constructorNames (reference : Reference) : List String :=
  [Effect.constructorNameOf reference, Effect.primitiveNameOf reference]

/-- Gives every name that the expression of a declaration of the theory that a term names, or the
constructor of a structure or of a bundled structure of an interpretation, may read in the module
that the term is written in, where it is written in one, as a declaration of another module is a
name that the file imports. -/
def Term.readNames (interpretation : Interpretation) (module : Option Lean.Name) (term : Term) :
    List String :=
  let inModule := fun reference : Reference ↦ module.any fun written ↦
    @decide (reference.module = written) (nameDecEq _ _)
  ((term.globals.map (·.1)).filter inModule).flatMap Reference.valueNames ++
    ((interpretation.structures.map (·.1) ++ interpretation.bundles.map (·.1)).filter
      inModule).flatMap Reference.constructorNames

/-- Tells whether no name that a term binds is a name that the expression of a declaration of the
theory that the term names, or the constructor of a structure or of a bundled structure of an
interpretation, may read in the module that the term is written in, so that no binding of the term
captures one. -/
def Term.captureFree (interpretation : Interpretation) (module : Option Lean.Name) (term : Term) :
    Bool :=
  term.boundNames.all fun name ↦ !(term.readNames interpretation module).contains name

end Translator.Core

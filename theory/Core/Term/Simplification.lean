/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Term

import all Core.Term

/-!
# Simplification

The module defines the simplification of a term before a target lowers it: a function applied at
once becomes its body under bindings of its arguments, a projection of a whole built from its
components becomes the component, a binding of an atomic value or of a value that its body never
reads disappears, and the call of a function of the theory becomes its term where an argument is a
structure or the caller reads the result through projections alone.

## Implementation Notes

The simplification takes fuel beside, as it simplifies again what it rewrites, and gives the term as
it stands where the fuel runs out.

A term has no effect, so the simplification drops the value of a binding that no term reads, copies
a value to several places, and evaluates it in another order. It copies only an atomic value, a
projection of one, a function, or a value that the body reads once outside every function, so that
each value is computed at most as often as before, save a condition that a projection through a
choice repeats. It inlines only a function of the same module whose term names neither a type nor
the function itself, and inlines nothing into a function written at the monad of the computations.
Inside the inlined term of a function, it inlines the function no further, so that inlining ends. It
rewrites only where no binder captures a variable that a copied term reads.
-/

public section

namespace Translator.Core

/-- Tells whether a term is a variable, a literal, or a value of the theory, which a simplification
copies to every place that reads it. -/
def Term.atomic : Term → Bool
  | .bound _ | .sample _ | .natural _ | .number _ | .numeral .. | .character _ | .text _ | .unit
  | .global _ [] => true
  | _ => false

/-- Tells whether a term is atomic or a projection of a copyable term, which a simplification copies
to every place that reads it where it binds the parameter of a function to it. -/
def Term.copyable : Term → Bool
  | .field term _ | .element term _ => term.copyable
  | term => term.atomic

/-- Gives the term of a field of a structure or of a pair that names its fields, or of an element of
a tuple, where the term builds the whole from its components. -/
@[expose] def Term.select? : Term → Option Term
  | .field (.construct _ _ fields) given => fields.lookup given
  | .field (.pair (some (first, second)) firstValue secondValue) given =>
    if first = given then some firstValue else if second = given then some secondValue else none
  | .element (.pair none first _) 0 => some first
  | .element (.pair none _ second) 1 => some second
  | _ => none

/-- Gives the term of the projection, a field or an element, of a whole whose components the whole
builds, through every choice between two such wholes, by the projection of a term in place of the
whole. -/
def Term.project? (whole projection : Term) : Option Term :=
  match whole with
  | .primitive .booleanCond [condition, whenTrue, whenFalse] => do
    return .primitive .booleanCond
      [condition, ← whenTrue.project? projection, ← whenFalse.project? projection]
  | whole => match projection with
    | .field _ given => (Term.field whole given).select?
    | .element _ index => (Term.element whole index).select?
    | _ => none
termination_by sizeOf whole

/-- Gives the first name after a base that a list of names leaves free: the base itself, or the
base after {lit}`_1`, {lit}`_2`, and so on. -/
def freshIn (taken : List String) (base : String) : String :=
  (((List.range (taken.length + 1)).map fun index ↦
    if index = 0 then base else s!"{base}_{index}").find? (!taken.contains ·)).getD base

/-- Gives the body of a function of binders that are names, or the one value of the type of one
value at that value, applied to its arguments at once: the body in which an argument replaces its
name where it is copyable or the body reads the name once outside every function, and that binds
it by a binding otherwise, to a name of its own where an argument reads the name, or none where a
binder of the body would capture a variable that an argument reads. -/
def Term.beta? (binders : List Binder) (body : Term) (arguments : List Term) : Option Term := do
  guard (binders.length == arguments.length)
  -- The one value of the type of one value binds no name, which the empty name stands for.
  let named ← (binders.zip arguments).mapM fun
    | (⟨.name given, _⟩, argument) => some (given, argument)
    | (⟨.unit, _⟩, .unit) => some ("", .unit)
    | _ => none
  -- Duplicate binder names would let an earlier argument shadow a later one in lookup order.
  guard (decide ((named.map (·.1)).filter (!·.isEmpty)).Nodup)
  -- A function of the body evaluates an argument that replaces its name at every call.
  let outside := (body.rewrite (fun _ sub ↦ if sub matches .lambda .. then some .unit else none)
    []).names true
  let bodyReads := body.names true
  let (copied, kept) := named.partition fun (name, argument) ↦ argument.copyable ||
    outside.count name == 1 && bodyReads.count name == 1
  guard ((body.names false).all fun name ↦ !copied.any (·.2.mentions name))
  let reads := arguments.flatMap (·.names true)
  let taken := reads ++ bodyReads ++ kept.map (·.1)
  let renamed := kept.foldl (init := []) fun renamed (name, value) ↦ renamed ++
    [(name, if reads.contains name then freshIn (taken ++ renamed.map (·.2.1)) name else name,
      value)]
  return renamed.foldr (fun (_, name, value) inner ↦ .bind name value inner)
    (body.substitute (copied ++ renamed.map fun (name, fresh, _) ↦ (name, .bound fresh)))

/-- What a simplification of a term knows beyond the term: the parameters and the term of every
function of the theory that it may inline, the functions that it inlines around the term, which it
inlines no further, and the variables around the term that bind a value of known components. -/
structure Simplification where
  /-- The parameters and the term of every function of the theory that the simplification may
  inline. -/
  functions : Reference → Option (List String × Term)
  /-- The functions that the simplification inlines around the term. -/
  inlining : List Reference := []
  /-- The value of known components of every variable around the term that binds one. -/
  known : List (String × Term) := []

/-- Gives the simplification under binders of names, which forgets every variable that the names
hide and every value that reads one. -/
def Simplification.under (simplification : Simplification) (bound : List String) :
    Simplification :=
  let visible := fun (entry : String × Term) ↦
    !bound.contains entry.1 && !bound.any entry.2.mentions
  { simplification with known := simplification.known.filter visible }

/-- Tells whether the body of a function mentions no type annotation, bundle carrier, functor map,
or recursive call to {lit}`reference`, and stays within {lit}`limit` nodes when a limit is given. -/
private def isInlinableBody (reference : Reference) (term : Term) (limit : Option Nat := none) :
    Bool :=
  let checked := term.collect (fun _ sub ↦ match sub with
    | .lambda binders _ result => [result.isSome || binders.any (·.type.isSome)]
    | .construct _ carrier _ => [carrier.isSome]
    | .functorMap .. => [true]
    | .global called _ => [called == reference]
    | _ => [false]) []
  limit.all (checked.length ≤ ·) && !checked.any id

/-- Gives the structure that a term is: the structure itself, the value of a variable bound to one,
or the term of a function of the theory without parameters that gives one. -/
def Simplification.structure? (simplification : Simplification) : Term → Option Term
  | .bound given => simplification.known.lookup given
  | .global reference [] | .call (.global reference []) [] =>
    if simplification.inlining.contains reference then none else
    match simplification.functions reference with
    | some ([], term@(.construct ..)) => if isInlinableBody reference term then some term else none
    | _ => none
  | term@(.construct ..) => some term
  | _ => none

/-- Gives the term that the call of a function of the theory is, its term applied to the arguments,
where the simplification may inline it: a function that it inlines nowhere around the call, whose
term is small, calls the function nowhere, and names neither a type nor a functor that is a type
parameter. -/
def Simplification.inline? (simplification : Simplification) (reference : Reference)
    (arguments : List Term) : Option Term := do
  let (parameters, term) ← simplification.functions reference
  guard (!simplification.inlining.contains reference && !arguments.isEmpty &&
    isInlinableBody reference term (some 256))
  Term.beta? (parameters.map (⟨.name ·, none⟩)) term arguments

/-- Gives the term of the projection, a field or an element, of a whole whose components the
simplification knows: of a variable, where the component is copyable or a function, and of a
structure, a pair, a choice between two such wholes, or the inlined call of a function of the
theory. -/
def Simplification.project? (simplification : Simplification) (projection : Term) :
    Term → Option Term
  | .bound given => do
    let component ← (← simplification.known.lookup given).project? projection
    guard (component.copyable || component matches .lambda ..)
    return component
  | .global reference arguments@(_ :: _) =>
    (simplification.inline? reference arguments).bind (·.project? projection)
  | whole => ((simplification.structure? whole).getD whole).project? projection

/-- Gives the simplification of a term, with fuel for every step: a binding of an atomic value
copies the value, a binding that its body leaves unread is dropped, the projection of a whole of
known components is the component, the function applied at once is its body, a choice between one
term twice is the term, and the call of a function of the theory with a structure among its
arguments is inlined. -/
def Term.simplify (simplification : Simplification) : Nat → Term → Term
  | 0, term => term
  | fuel + 1, term =>
    let again := fun (inner : Simplification) ↦ Term.simplify inner fuel
    match term with
    | .bind given value body =>
      let value := again simplification value
      if value.atomic && !(body.names false).any value.mentions then
        again simplification (body.substitute [(given, value)])
      else
        let inner := simplification.under [given]
        let known := ((simplification.structure? value).filter (!·.mentions given)).toList
        let body := again { inner with known := known.map (given, ·) ++ inner.known } body
        if body.mentions given then .bind given value body else body
    | term =>
      let term := term.descend fun bound sub _ ↦ again (simplification.under bound) sub
      match term with
      | .global reference arguments =>
        if arguments.any (simplification.structure? · |>.isSome) then
          match simplification.inline? reference arguments with
          | some inlined =>
            again { simplification with inlining := reference :: simplification.inlining } inlined
          | none => term
        else term
      | _ =>
        let simplified := match term with
          | .field whole _ | .element whole _ => simplification.project? term whole
          | .call (.lambda binders body _) arguments => Term.beta? binders body arguments
          | .primitive .booleanCond [_, whenTrue, whenFalse] =>
            if whenTrue == whenFalse then some whenTrue else none
          | _ => none
        (simplified.map (again simplification)).getD term

/-- One step discards a conditional's test when its branches compare equal. -/
theorem Term.simplify_booleanCond (rules : Simplification) (test yes no : Term) :
    (Term.primitive .booleanCond [test, yes, no]).simplify rules 1 =
      if yes == no then yes else .primitive .booleanCond [test, yes, no] := by
  change ((if yes == no then some yes else none : Option Term).map
    (Term.simplify rules 0)).getD _ = _
  cases yes == no <;> rfl

/-- Gives the simplification of a term until it holds still, for at most a number of rounds, given
the parameters and the term of every function of the theory that it may inline. -/
def Term.simplified (functions : Reference → Option (List String × Term)) :
    Nat → Term → Term
  | 0, term => term
  | rounds + 1, term =>
    let next := term.simplify { functions } 1024
    if next == term then term else Term.simplified functions rounds next

/-- Gives the term of the core that the body of a function in a monad takes at the identity monad,
the term whose operations of the monad the identity erases: a value that a function of one name
maps or binds as the binding of the name to the value, two values that a function of two names maps
as the bindings of the names to the values, any other map or bind as the application of the
function to the values, and a pure value as the value, or none where the fuel runs out. -/
def Term.atIdentity : Nat → Term → Option Term
  | 0, _ => none
  | fuel + 1, term =>
    let erase := Term.atIdentity fuel
    match term with
    | .primitive .monadPure [value] => erase value
    | .primitive .monadMap [function, value] | .primitive .monadBind [value, function] => do
      let value ← erase value
      match ← erase function with
      | function@(.lambda [{ pattern := .name given, .. }] body _) =>
        if value.mentions given then return .call function [value]
        else return .bind given value body
      | .lambda [{ pattern := .unit, .. }] body _ => return body
      | .global ref [] => return .global ref [value]
      | function => return .call function [value]
    | .primitive .monadMap₂ [function, first, second] => do
      let first ← erase first
      let second ← erase second
      -- The bindings stand in one block, so the two bind their names only where they differ and
      -- neither value mentions a name bound in the block before or at it.
      match ← erase function with
      | function@(.lambda [{ pattern := .name firstBound, .. },
          { pattern := .name secondBound, .. }] body _) =>
        if firstBound == secondBound || first.mentions firstBound ||
            second.mentions firstBound || second.mentions secondBound then
          return .call function [first, second]
        else return .bind firstBound first (.bind secondBound second body)
      | .global ref [] => return .global ref [first, second]
      | function => return .call function [first, second]
    | term => term.descendM fun _ sub _ ↦ erase sub

end Translator.Core

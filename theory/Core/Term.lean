/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon, Daniel Worku
-/
module

public import Core.Type

/-!
# Term

The module defines the terms of the core of the translator, which neither the theory nor a target
dictates: a variable, the data that a test draws for a variable, a natural number as the integer of
a rational literal and as a value of its own, a number of another type of numbers, a character, a
string, the one value of the type of one value, a list, an element of a tuple, a field of a record
or a structure, a pair, the application of a function or of a morphism of the category of types, a
function of parameters taken at once by the patterns that take their arguments apart, a value bound
to a name in a term, the construction of a structure of the theory from its fields, the call of a
function of the theory, and the application of a primitive of a target. It defines as well the
simplification of a term before a target lowers it: a function applied at once becomes its body
under bindings of its arguments, a projection of a whole built from its components becomes the
component, a binding of an atomic value or of a value that its body never reads disappears, and the
call of a function of the theory becomes its term where an argument is a structure or the caller
reads the result through projections alone.

## Implementation Notes

A pair holds the names of its fields where it is the object of a functor whose declaration names
them, as a pair that a functor gives and any other pair are one value in Lean but take two forms in
a target. A pattern of a pair holds them for the same reason.

A parameter and the carrier of a structure hold a type only where a target cannot infer it, as a
target infers both from the term in every other place.

The application of a morphism stays apart from the application of a function, as every target
applies a morphism as a function while Lean applies it by its function,
{lit}`ConcreteCategory.hom`, so that a target that is Lean, the round trip of the translator,
applies a morphism that a {lit}`let` binds, whose type Lean reads as the object of a functor rather
than as a morphism. The morphism that a function gives stays apart from the function for the same
reason, as Lean makes it by {lit}`TypeCat.ofHom` and every other target takes the function.

A character stays apart from a string of one character, as Lean tells {lean}`'a'` from
{lean}`"a"`, so that a target that is Lean writes each back as it was read, while every other
target writes a character as a string.

A variable that a test draws reads its value from the data of the test, while the data itself is a
term of its own, as the first element of a stream that a test draws is the first element of the
prefix that it draws.

The terms derive {name}`BEq` in place of {name}`DecidableEq`, as Lean derives no decidable
equality for an inductive type nested in a list.

The traversals of a term that no proof unfolds recurse through the immediate subterms that one map
gives, well founded by the size of the term, rather than through a function for a term, one for a
list of terms, and one for a list of fields each, so a traversal states once what it does at a term.
The simplification takes fuel beside, as it simplifies again what it rewrites, and gives the term as
it stands where the fuel runs out.

A term has no effect, so the simplification drops the value of a binding that no term reads, copies
a value to several places, and evaluates it in another order. It copies only an atomic value, a
projection of one, a function, or a value that the body reads once outside every function, so that
each value is computed at most as often as before, save a condition that a projection through a
choice repeats. It inlines only a function of the same module whose term names neither a type nor
the function itself, and inlines nothing into a function written at the monad of the computations.
Inside the inlined term of a function, it inlines the function no further, so that inlining ends.
It rewrites only where no binder captures a variable that a copied term reads.
-/

public section

namespace Translator.Core

/-- A pattern that a function or a binding takes its argument apart by. -/
inductive Pattern where
  /-- The whole argument by a name. -/
  | name (name : String)
  /-- A pair by a pattern of each component, with the names of its two fields where it has them. -/
  | pair (fields : Option (String × String)) (first second : Pattern)
  /-- The one value of the type of one value, which the function binds to no name. -/
  | unit
  deriving Repr, BEq

/-- The binder of a function: the pattern that takes its argument apart and the type of the
argument, where a target cannot infer it. -/
structure Binder where
  /-- The pattern that takes the argument apart. -/
  pattern : Pattern
  /-- The type of the argument, where a target cannot infer it. -/
  type : Option TypeTerm
  deriving Repr, BEq

/-- A term of the core. -/
inductive Term where
  /-- A variable that a theorem or a function binds, by its name. -/
  | bound (name : String)
  /-- The data that a test draws for a variable, by the name of the variable. -/
  | sample (name : String)
  /-- An integer of arbitrary size, the natural number of a rational literal, which a term holds as
  the argument of the primitive {name}`Primitive.rationalLiteral` alone and which means nothing
  elsewhere. -/
  | natural (value : Nat)
  /-- A natural number of the type of the natural numbers. -/
  | number (value : Nat)
  /-- A number of another type of numbers by its former, its digits, and the power of ten that
  scales them. -/
  | numeral (former : Former) (mantissa : Nat) (exponent : Int)
  /-- A character. -/
  | character (value : Char)
  /-- A string. -/
  | text (value : String)
  /-- The one value of the type of one value. -/
  | unit
  /-- A list by its elements. -/
  | array (elements : List Term)
  /-- An element of a tuple by its index. -/
  | element (term : Term) (index : Nat)
  /-- A field of a record or a structure by its name. -/
  | field (term : Term) (name : String)
  /-- A pair, a record with the names of its two fields where it has them and a tuple otherwise. -/
  | pair (fields : Option (String × String)) (first second : Term)
  /-- The call of a function with its arguments at once, or of a function of the theory without
  parameters, which a target calls with none. -/
  | call (function : Term) (arguments : List Term)
  /-- The morphism of the category of types that a function gives. -/
  | morphism (function : Term)
  /-- The application of a morphism of the category of types to an argument. -/
  | applyMorphism (morphism argument : Term)
  /-- A function of parameters taken at once by their binders, and the type of its value, where a
  target cannot infer it, as TypeScript infers the type of a literal itself, rather than of its
  type, in a tuple of constants. -/
  | lambda (binders : List Binder) (body : Term) (result : Option TypeTerm := none)
  /-- A value bound to a name in a body. -/
  | bind (name : String) (value body : Term)
  /-- A structure of the theory by its carrier, where a target cannot infer it, and the value of
  every other field. -/
  | construct (reference : Reference) (carrier : Option TypeTerm) (fields : List (String × Term))
  /-- The call of a function of the theory. -/
  | global (reference : Reference) (arguments : List Term)
  /-- The application of a primitive of a target. -/
  | primitive (primitive : Primitive) (arguments : List Term)
  /-- The action on a morphism of a functor that is a type parameter, by the name of the
  functor. -/
  | functorMap (functor : String) (morphism : Term)
  deriving Repr, BEq

mutual

/-- Tells whether a term of the core names a variable by a name anywhere, bound inside the term or
not. -/
@[expose] def Term.mentions (name : String) : Term → Bool
  | .bound given | .sample given => given == name
  | .natural _ | .number _ | .numeral .. | .character _ | .text _ | .unit => false
  | .array terms | .global _ terms | .primitive _ terms => Term.mentionsAll name terms
  | .element inner _ | .field inner _ | .morphism inner | .functorMap _ inner
  | .lambda _ inner _ => inner.mentions name
  | .pair _ first second | .applyMorphism first second =>
    first.mentions name || second.mentions name
  | .call function arguments => function.mentions name || Term.mentionsAll name arguments
  | .bind given value body => given == name || value.mentions name || body.mentions name
  | .construct _ _ fields => Term.mentionsFields name fields

/-- Tells whether any term of a list names a variable by a name. -/
@[expose] def Term.mentionsAll (name : String) : List Term → Bool
  | [] => false
  | term :: rest => term.mentions name || Term.mentionsAll name rest

/-- Tells whether the value of any field names a variable by a name. -/
@[expose] def Term.mentionsFields (name : String) : List (String × Term) → Bool
  | [] => false
  | (_, term) :: rest => term.mentions name || Term.mentionsFields name rest

end

/-- Gives the names that a pattern binds, in order. -/
@[expose] def Pattern.names : Pattern → List String
  | .name given => [given]
  | .pair _ first second => first.names ++ second.names
  | .unit => []

/-- Gives in a monad a term whose every immediate subterm a function maps, given the names that the
term binds around the subterm and that the subterm is smaller than the term. -/
def Term.descendM {m : Type → Type} [Monad m] (term : Term)
    (map : List String → (sub : Term) → sizeOf sub < sizeOf term → m Term) : m Term :=
  match term, map with
  | .array terms, map => .array <$> terms.attach.mapM fun sub ↦
    map [] sub.1 (by have := List.sizeOf_lt_of_mem sub.2; simp; omega)
  | .element inner index, map => (.element · index) <$> map [] inner (by simp; omega)
  | .field inner label, map => (.field · label) <$> map [] inner (by simp; omega)
  | .pair fields first second, map =>
    .pair fields <$> map [] first (by simp; omega) <*> map [] second (by simp; omega)
  | .call function arguments, map => .call <$> map [] function (by simp; omega) <*>
    arguments.attach.mapM fun sub ↦
      map [] sub.1 (by have := List.sizeOf_lt_of_mem sub.2; simp; omega)
  | .morphism inner, map => .morphism <$> map [] inner (by simp)
  | .applyMorphism first second, map =>
    .applyMorphism <$> map [] first (by simp; omega) <*> map [] second (by simp; omega)
  | .lambda binders body result, map =>
    (.lambda binders · result) <$> map (binders.flatMap (·.pattern.names)) body (by simp; omega)
  | .bind given value body, map =>
    .bind given <$> map [] value (by simp; omega) <*> map [given] body (by simp; omega)
  | .construct reference carrier fields, map => .construct reference carrier <$>
    fields.attach.mapM fun field ↦ (field.1.1, ·) <$> map [] field.1.2 (by
      have := List.sizeOf_lt_of_mem field.2
      obtain ⟨⟨_, _⟩, _⟩ := field
      simp_all; omega)
  | .global reference arguments, map => .global reference <$> arguments.attach.mapM fun sub ↦
    map [] sub.1 (by have := List.sizeOf_lt_of_mem sub.2; simp; omega)
  | .primitive applied arguments, map => .primitive applied <$> arguments.attach.mapM fun sub ↦
    map [] sub.1 (by have := List.sizeOf_lt_of_mem sub.2; simp; omega)
  | .functorMap functor inner, map => .functorMap functor <$> map [] inner (by simp; omega)
  | term, _ => pure term

/-- Gives a term whose every immediate subterm a function maps, given the names that the term binds
around the subterm and that the subterm is smaller than the term. -/
abbrev Term.descend (term : Term)
    (map : List String → (sub : Term) → sizeOf sub < sizeOf term → Term) : Term :=
  Id.run (term.descendM fun bound sub smaller ↦ pure (map bound sub smaller))

/-- Gives the values of a function at every subterm of a term, the term before its subterms, given
the names that the term binds around the subterm after a list of names. -/
def Term.collect {α : Type} (found : List String → Term → List α) (bound : List String)
    (term : Term) : List α :=
  found bound term ++ ((term.descendM (m := StateM (List α)) fun names sub _ ↦
    modifyGet fun earlier ↦ (sub, earlier ++ sub.collect found (names ++ bound))).run []).2
termination_by sizeOf term

/-- Gives a term whose every subterm that a function replaces, the outermost first, is replaced,
given the names that the term binds around the subterm after a list of names. -/
def Term.rewrite (replace : List String → Term → Option Term) (bound : List String)
    (term : Term) : Term :=
  (replace bound term).getD
    (term.descend fun names sub _ ↦ sub.rewrite replace (names ++ bound))
termination_by sizeOf term

/-- Gives a term whose every variable that it reads by a name of a list, outside a binder of the
name, is the term of the name. -/
def Term.substitute (terms : List (String × Term)) (term : Term) : Term :=
  term.rewrite (fun bound sub ↦ match sub with
    | .bound given => if bound.contains given then none else terms.lookup given
    | _ => none) []

/-- Gives every name that a term binds, by a binding or a binder of a function, and every name that
it reads where it is asked to. -/
def Term.names (reads : Bool) (term : Term) : List String :=
  term.collect (fun _ sub ↦ match sub with
    | .bind given .. => [given]
    | .lambda binders .. => binders.flatMap (·.pattern.names)
    | .bound given | .sample given => if reads then [given] else []
    | _ => []) []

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
  -- A function of the body evaluates an argument that replaces its name at every call.
  let outside := (body.rewrite (fun _ sub ↦ if sub matches .lambda .. then some .unit else none)
    []).names true
  let (copied, kept) := named.partition fun (name, argument) ↦ argument.copyable ||
    outside.count name == 1 && (body.names true).count name == 1
  guard ((body.names false).all fun name ↦ !copied.any (·.2.mentions name))
  let reads := arguments.flatMap (·.names true)
  let taken := reads ++ body.names true ++ kept.map (·.1)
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

/-- Gives the structure that a term is: the structure itself, the value of a variable bound to one,
or the term of a function of the theory without parameters that gives one. -/
def Simplification.structure? (simplification : Simplification) : Term → Option Term
  | .bound given => simplification.known.lookup given
  | .global reference [] | .call (.global reference []) [] =>
    match simplification.functions reference with
    | some ([], term@(.construct ..)) => some term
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
  guard (!simplification.inlining.contains reference && !arguments.isEmpty)
  let typed := term.collect (fun _ sub ↦ match sub with
    | .lambda binders _ result => [result.isSome || binders.any (·.type.isSome)]
    | .construct _ carrier _ => [carrier.isSome]
    | .functorMap .. => [true]
    | .global called _ => [called == reference]
    | _ => [false]) []
  guard (typed.length ≤ 256 && !typed.any id)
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
      let simplified := match term with
        | .field whole _ | .element whole _ => simplification.project? term whole
        | .call (.lambda binders body _) arguments => Term.beta? binders body arguments
        | .primitive .booleanCond [_, whenTrue, whenFalse] =>
          if whenTrue == whenFalse then some whenTrue else none
        | .global reference arguments =>
          if arguments.any (simplification.structure? · |>.isSome) then
            (simplification.inline? reference arguments).map
              (again { simplification with inlining := reference :: simplification.inlining })
          else none
        | _ => none
      (simplified.map (again simplification)).getD term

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

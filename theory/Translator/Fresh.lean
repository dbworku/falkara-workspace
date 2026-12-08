/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Daniel Worku
-/
module

public import Core.Declaration
import TypeScript.Name

/-!
# Fresh

The module gives every parameter of the body of a function and every binder of its term a name of
its own: a name that strict-mode JavaScript takes for a binding, that no other parameter of the same
function binds, and, for a binding, that no variable in scope and no name that the function keeps
for itself takes. A name keeps its spelling where it has one of its own already, and takes the
first free suffix {lit}`_1`, {lit}`_2`, and so on otherwise, so that {lit}`let s := s + 1` binds
{lit}`s_1`.

The lowering refuses a body whose names are not its own, as a constant that a block declares twice
is an error of syntax in JavaScript, and a constant that a term reads before the block declares it
is an error at run time. The pass is no part of the certificate: the round trip checks the body
that it gives against the definition of Lean that the body was read from.
-/

public section

namespace Translator.Core

/-- Replaces characters disallowed in an ASCII identifier of JavaScript with {lit}`_` and prefixes
{lit}`_` where the result does not open with a valid identifier start character. -/
private def sanitizeIdentifier (name : String) : String :=
  let cleaned := String.ofList (name.toList.map fun character ↦
    if character.isAlphanum || character == '_' || character == '$' then character else '_')
  match cleaned.toList with
  | first :: _ =>
    if first.isAlpha || first == '_' || first == '$' then cleaned else s!"_{cleaned}"
  | [] => "_"

/-- Gives the first of a valid base identifier and the base after {lit}`_1`, {lit}`_2`, and so on
that is no name of a list and that strict-mode JavaScript takes for a binding. -/
def freshName (used : List String) (name : String) : String :=
  let base := sanitizeIdentifier name
  let candidates := base :: (List.range (used.length + 1)).map fun index ↦ s!"{base}_{index + 1}"
  (candidates.find? fun candidate ↦
    !used.contains candidate && !TypeScript.isForbiddenBinder candidate).getD base

/-- Gives the first name of a list that is no name of another list and that strict-mode JavaScript
takes for a binding, and a fresh name after the first of the list where every one is taken, so a
binder that the translator makes reads as a word rather than as a numbered name. -/
def readableName (used : List String) (candidates : List String) : String :=
  (candidates.find? fun candidate ↦
    !used.contains candidate && !TypeScript.isForbiddenBinder candidate).getD
    (freshName used (candidates.headD "value"))

/-- Gives a name of its own for a parameter of a function, given the names in scope around the
function, and adds it to the names that the parameters before it bind: the name itself where no
parameter before it binds it and JavaScript takes it, as a parameter shadows a variable around the
function, and a name that is neither in scope nor bound before it otherwise. -/
def freshen (scope : List String) (name : String) : StateM (List String) String := do
  let earlier ← get
  let chosen := if earlier.contains name || TypeScript.isForbiddenBinder name then
      freshName (scope ++ earlier) name
    else name
  modify (chosen :: ·)
  return chosen

/-- Gives a pattern whose names are names of their own, with every name that it renames before the
name it renames it to, the last name of the pattern first. -/
def Pattern.freshen (scope : List String) :
    Pattern → StateM (List String) (Pattern × List (String × String))
  | .name given => do
    let chosen ← Core.freshen scope given
    return (.name chosen, [(given, chosen)])
  | .pair fields first second => do
    let (first, renamedFirst) ← first.freshen scope
    let (second, renamedSecond) ← second.freshen scope
    return (.pair fields first second, renamedSecond ++ renamedFirst)
  | .unit => return (.unit, [])

/-- Gives binders whose names are names of their own, with every name that they rename before the
name they rename it to, the last name of the binders first. -/
def Binder.freshenAll (scope : List String) :
    List Binder → StateM (List String) (List Binder × List (String × String))
  | [] => return ([], [])
  | binder :: rest => do
    let (pattern, renamed) ← binder.pattern.freshen scope
    let (rest, renamedRest) ← Binder.freshenAll scope rest
    return ({ binder with pattern } :: rest, renamedRest ++ renamed)

mutual

/-- Gives a term whose binders bind names of their own, given the names that the enclosing block
keeps for itself and the name in scope that every variable in scope is read by, the innermost
first, threading every constant hoisted in the current block through the state so sibling subterms
never declare the same constant. -/
def Term.freshenState (kept : List String) (names : List (String × String)) :
    Term → StateM (List String) Term
  | .bound given => return .bound ((names.lookup given).getD given)
  | .lambda binders body result => do
    let outer := kept ++ (← get)
    let (binders, renamed) := (Binder.freshenAll (outer ++ names.map (·.2)) binders).run' [] |>.run
    let body := (body.freshenState outer (renamed ++ names)).run' [] |>.run
    return .lambda binders body result
  | .bind given value body => do
    let value ← value.freshenState kept names
    let chosen := freshName (kept ++ (← get) ++ names.map (·.2)) given
    modify (chosen :: ·)
    return .bind chosen value (← body.freshenState kept ((given, chosen) :: names))
  | .array elements => return .array (← Term.freshenList kept names elements)
  | .element term index => return .element (← term.freshenState kept names) index
  | .field term name => return .field (← term.freshenState kept names) name
  | .pair fields first second =>
    return .pair fields (← first.freshenState kept names) (← second.freshenState kept names)
  | .morphism function => return .morphism (← function.freshenState kept names)
  | .functorMap functor arrow => return .functorMap functor (← arrow.freshenState kept names)
  | .applyMorphism function argument =>
    return .applyMorphism (← function.freshenState kept names) (← argument.freshenState kept names)
  | .call function arguments =>
    return .call (← function.freshenState kept names) (← Term.freshenList kept names arguments)
  | .construct reference carrier fields =>
    return .construct reference carrier (← Term.freshenFields kept names fields)
  | .global reference arguments =>
    return .global reference (← Term.freshenList kept names arguments)
  | .primitive prim arguments =>
    return .primitive prim (← Term.freshenList kept names arguments)
  | term => return term

/-- Gives terms whose binders bind names of their own, threading hoisted constants left to right. -/
def Term.freshenList (kept : List String) (names : List (String × String)) :
    List Term → StateM (List String) (List Term)
  | [] => return []
  | term :: rest => return (← term.freshenState kept names) :: (← Term.freshenList kept names rest)

/-- Gives fields whose values bind names of their own, threading hoisted constants left to right. -/
def Term.freshenFields (kept : List String) (names : List (String × String)) :
    List (String × Term) → StateM (List String) (List (String × Term))
  | [] => return []
  | (name, term) :: rest =>
    return (name, ← term.freshenState kept names) :: (← Term.freshenFields kept names rest)

end

/-- Gives a term whose binders bind names of their own, given the names that the function keeps for
itself and the name in scope that every variable in scope is read by, the innermost first: a binding
keeps its name where no name in scope or hoisted earlier takes it, and takes a fresh one otherwise.
-/
def Term.freshen (kept : List String) (names : List (String × String)) (term : Term) : Term :=
  (term.freshenState kept names).run' [] |>.run

/-- Gives a body whose parameters and binders bind names of their own and differ from every name
that the function keeps for itself. -/
def Body.freshen (kept : List String) (body : Body) : Body :=
  let parameters := (body.parameters.mapM (Core.freshen kept)).run' kept |>.run
  { parameters, term := body.term.freshen kept (body.parameters.zip parameters).reverse }

end Translator.Core

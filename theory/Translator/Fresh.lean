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
for itself takes. A name keeps its spelling
where it has one of its own already, and takes the first free suffix {lit}`_1`, {lit}`_2`, and so
on otherwise, so that {lit}`let s := s + 1` binds {lit}`s_1`.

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
  let base := if TypeScript.isValidIdentifier name then name else sanitizeIdentifier name
  let candidates := base :: (List.range (used.length + 1)).map fun index ↦ s!"{base}_{index + 1}"
  (candidates.find? fun candidate ↦
    !used.contains candidate && !TypeScript.isForbiddenBinder candidate).getD base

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

/-- Gives a term whose binders bind names of their own, given the names that the function keeps for
itself and the name in scope that every variable in scope is read by, the innermost first: a binding
keeps its name where no name in scope takes it, and takes a fresh one otherwise. -/
def Term.freshen (kept : List String) (names : List (String × String)) : Term → Term
  | .bound given => .bound ((names.lookup given).getD given)
  | .array elements => .array (Term.freshenAll kept names elements)
  | .element term index => .element (term.freshen kept names) index
  | .field term label => .field (term.freshen kept names) label
  | .pair fields first second => .pair fields (first.freshen kept names) (second.freshen kept names)
  | .call function arguments =>
    .call (function.freshen kept names) (Term.freshenAll kept names arguments)
  | .morphism function => .morphism (function.freshen kept names)
  | .applyMorphism applied argument =>
    .applyMorphism (applied.freshen kept names) (argument.freshen kept names)
  | .lambda binders body result =>
    let (binders, renamed) := (Binder.freshenAll (kept ++ names.map (·.2)) binders).run' [] |>.run
    .lambda binders (body.freshen kept (renamed ++ names)) result
  | .bind given value body =>
    let chosen := freshName (kept ++ names.map (·.2)) given
    .bind chosen (value.freshen kept names) (body.freshen kept ((given, chosen) :: names))
  | .construct reference carrier fields =>
    .construct reference carrier (Term.freshenFields kept names fields)
  | .global reference arguments => .global reference (Term.freshenAll kept names arguments)
  | .primitive operation arguments => .primitive operation (Term.freshenAll kept names arguments)
  | .functorMap functor mapped => .functorMap functor (mapped.freshen kept names)
  | term@(.sample _) | term@(.natural _) | term@(.number _) | term@(.character _)
  | term@(.text _) | term@.unit => term

/-- Gives terms whose binders bind names of their own. -/
def Term.freshenAll (kept : List String) (names : List (String × String)) : List Term → List Term
  | [] => []
  | term :: rest => term.freshen kept names :: Term.freshenAll kept names rest

/-- Gives the values of fields whose binders bind names of their own. -/
def Term.freshenFields (kept : List String) (names : List (String × String)) :
    List (String × Term) → List (String × Term)
  | [] => []
  | (label, term) :: rest => (label, term.freshen kept names) :: Term.freshenFields kept names rest

end

/-- Gives a body whose parameters and binders bind names of their own and differ from every name
that the function keeps for itself. -/
def Body.freshen (kept : List String) (body : Body) : Body :=
  let parameters := (body.parameters.mapM (Core.freshen kept)).run' kept |>.run
  { parameters, term := body.term.freshen kept (body.parameters.zip parameters).reverse }

end Translator.Core

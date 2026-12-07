/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Translation.Rule
public import Translator.Refusal -- shake: keep

import Lean.Meta.Instances

/-!
# Coverage

The module defines the coverage of the rules of the translator by the theories of packages and by
the records of the translation: a refusal for every rule that no expression that the translator
reads meets, and for every word of a vocabulary of the core that no rule gives a constant, so a
rule and a word that nothing uses are found and deleted rather than kept.

## Implementation Notes

The expressions that the translator reads are the type of every constant whose name extends the
name of a declaration or a theorem that the binding exports, or of a declaration that the records
of the translation name, a vector of a primitive or of a function, the sample of a functor, or the
equation of an instance or of a value, and the value of every such constant that is no theorem, as
the reading reads a body and no proof, and every expression that the reading reaches from them by
unfolding a constant: the value of a reducible definition and of an instance, as the reading
reduces a type through them, and the type of the constructor of an inductive type, as the reading
takes the fields of a structure, such as the laws of the class of functors. A rule meets an
expression as the reading looks it up: a former and a structural part at their constant, whatever
its arguments, as the reading looks them up by the constant alone, and a primitive and an erasure
at an application of their constant to their number of arguments whose first argument names the
constant of their domain, or a parameter for a domain that is a parameter. A combinator is met
where it is the first rule of its word, as the compiler of a diagram of signals looks every
combinator up by its word.

The coverage meets a rule wherever its constant stands in an expression that the reading may
reach, rather than where the reading looks it up, as the reading looks the rules up in pure
functions that keep no record of it, so it counts a rule as met where an expression holds its
constant in a part that the reading passes over, such as the type of a binder, and reports a rule
only where no reading can meet it.
-/

public section

namespace Translator.Lean

open Falkara

/-- Gives the expressions that the translator reads of the theories, of their binding, and of the
records of the translation: the type of every constant whose name extends the name of a declaration
or a theorem that the binding exports or of a declaration that the records name, the value of
every such constant that is no theorem, and every expression that unfolding reaches from them. -/
def readExpressionsOf (environment : Lean.Environment) : List Lean.Expr :=
  let roots : Std.HashSet Lean.Name := Std.HashSet.ofList
    ((ExportTypeScript.exportsOf environment).map (·.declaration) ++
      (Translation.entriesOf environment).flatMap fun
        | .vector vector => [vector.declaration]
        | .functionVector vector => [vector.declaration]
        | .instanceEquation equation => [equation.equation]
        | .instanceSample sample => [sample.sample]
        | .valueEquation equation => [equation.equation]
        | .rule _ => [])
  let read := environment.constants.map₁.toList.flatMap fun (name, information) ↦
    if (List.range name.getNumParts).any fun up ↦
        roots.contains (Nat.repeat Lean.Name.getPrefix up name) then
      information.type :: match information with
        | .thmInfo _ => []
        | _ => information.value?.toList
    else []
  -- Every constant that a step names is a step of its own, and a constant names at most every
  -- constant of the environment.
  read ++ unfold (environment.constants.map₁.size * environment.constants.map₁.size)
    (read.flatMap fun expression ↦ expression.getUsedConstants.toList) {} []
where
  /-- Gives the expressions that the reading reaches from constants by unfolding them: the value of
  a reducible definition and of an instance, and the type of the constructor of an inductive type,
  each once, a step of the fuel for every constant that a step names. -/
  unfold : Nat → List Lean.Name → Std.HashSet Lean.Name → List Lean.Expr → List Lean.Expr
    | 0, _, _, found => found
    | _ + 1, [], _, found => found
    | fuel + 1, name :: rest, seen, found =>
      if seen.contains name then unfold fuel rest seen found else
      let reached : List Lean.Expr := match environment.find? name with
        | some (.defnInfo information) =>
          if Lean.getReducibilityStatusCore environment name == .reducible ||
              Lean.Meta.isInstanceCore environment name then [information.value]
          else []
        | some (.inductInfo information) =>
          information.ctors.filterMap fun constructor ↦ (environment.find? constructor).map (·.type)
        | _ => []
      unfold fuel (reached.flatMap (·.getUsedConstants.toList) ++ rest) (seen.insert name)
        (reached ++ found)

/-- Gives a refusal for every rule of the translator that no expression that it reads meets, by the
text of its command, and for every word of a vocabulary of the core that no rule gives a constant,
given the rules and the expressions. -/
def coverageOf (rules : List Translation.Rule) (expressions : List Lean.Expr) : List Refusal :=
  let unread := rules.filter fun rule ↦
    match rule.action with
    | .combinator combinator =>
      (Translation.constantsOf rules (.combinator combinator)).head? != some rule.constant
    | .type _ | .structural _ =>
      !expressions.any fun expression ↦ (expression.find? (·.isConstOf rule.constant)).isSome
    | .primitive _ | .erase _ | .unfold =>
      !expressions.any fun expression ↦ (expression.find? fun expression ↦
        expression.getAppFn.isConstOf rule.constant && expression.getAppNumArgs == rule.arity &&
          match rule.domain, expression.getAppArgs[0]?.map Lean.Expr.getAppFn with
          | .every, _ => true
          | .constant domain, some (.const head _) => head == domain
          | .parameter, some (.fvar _) | .parameter, some (.bvar _) => true
          | _, _ => false).isSome
  (unread.map fun rule ↦
    Refusal.unreadRule s!"{rule.constant} {rule.arity}{match rule.domain with
      | .every => ""
      | .constant domain => s!" at {domain}"
      | .parameter => " at parameter"} {match rule.action with
      | .type former => s!"type {former.word}"
      | .structural part => s!"structural {part.word}"
      | .primitive primitive => s!"primitive {primitive.word}"
      | .combinator combinator => s!"combinator {combinator.word}"
      | .erase kept => s!"erase {kept}"
      | .unfold => "unfold"}") ++
    ((Core.Former.all.filter fun former ↦
      (Translation.constantsOf rules (.type former)).isEmpty).map
        fun former ↦ Refusal.ruleless "former" former.word) ++
    ((Core.Structural.all.filter fun part ↦
      (Translation.constantsOf rules (.structural part)).isEmpty).map
        fun part ↦ Refusal.ruleless "structural part" part.word) ++
    ((Core.Primitive.all.filter fun primitive ↦
      (Translation.constantsOf rules (.primitive primitive)).isEmpty).map
        fun primitive ↦ Refusal.ruleless "primitive" primitive.word) ++
    (Core.Combinator.all.filter fun combinator ↦
      (Translation.constantsOf rules (.combinator combinator)).isEmpty).map
        fun combinator ↦ Refusal.ruleless "combinator" combinator.word

end Translator.Lean

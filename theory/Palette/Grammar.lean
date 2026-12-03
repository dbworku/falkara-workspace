/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Checker.Design.Wiring
public import Lean.Meta.Basic
public import Translation.Rule

import Lean.Meta.SynthInstance

/-!
# Grammar

The module defines the grammar of the wiring of machines at the identity monad, which the image of
the checker holds and the elaboration of a diagram of signals builds its terms by, so the checker
and the program {lit}`design` build the same terms. The grammar takes every constant from the rules
of the translator: the combinators by their roles, the product, the pair and its components, the
type of one value and its value, the zip of two streams, the rational numbers, the streams, and the
stream that opens with a value and the stream of one value forever, by their actions, at the
identity monad, whose instances Lean synthesizes once, the numeral, the negation, and the fraction
of natural numbers as functions that Lean builds with the instances of the rational numbers, and the
behavior of a machine, the primitive of the palette by its name, as a design names it.

## Implementation Notes

The grammar builds its terms with the instances that Lean synthesizes and elaborates no text, so it
takes no elaborator of Lean.
-/

public section

namespace Translator.Palette

open Falkara

/-- Gives the number of the leading binders over types of a type, the type parameters of a
combinator before its monad. -/
def typeParameterCountOf : Lean.Expr → Nat
  | .forallE _ (.sort _) body _ => typeParameterCountOf body + 1
  | _ => 0

/-- Gives a combinator at a monad with the instances that Lean synthesizes at it, as a function of
its type parameters, where the rules give the combinator a constant. -/
def combinatorOf (rules : List Translation.Rule) (monad : Lean.Expr)
    (combinator : Core.Combinator) : Lean.MetaM (Option Lean.Expr) := do
  let some constant := (Translation.constantsOf rules (.combinator combinator)).head?
    | return none
  let information ← Lean.getConstInfo constant
  let function := Lean.mkConst constant (information.levelParams.map fun _ ↦ .zero)
  let type ← Lean.Meta.inferType function
  Lean.Meta.forallBoundedTelescope type (typeParameterCountOf type) fun types rest ↦ do
    -- The monad, then the two instances on it, a monad and a lawful monad.
    let .forallE _ _ afterMonad _ := rest | return none
    let .forallE _ monadClass afterMonadClass _ := afterMonad.instantiate1 monad | return none
    let some monadInstance ← Lean.Meta.synthInstance? monadClass | return none
    let .forallE _ lawfulClass _ _ := afterMonadClass.instantiate1 monadInstance | return none
    let some lawfulInstance ← Lean.Meta.synthInstance? lawfulClass | return none
    return some (← Lean.Meta.mkLambdaFVars types
      (Lean.mkAppN function (types ++ #[monad, monadInstance, lawfulInstance])))

/-- Gives the grammar of the wiring of machines at the identity monad, every constant by its rule,
the numeral, the negation, and the fraction of natural numbers by the instances of the rational
numbers, and the behavior of a machine by its name, where the rules give every constant. -/
def grammarOf (rules : List Translation.Rule) (behavior : Lean.Name) :
    Lean.MetaM (Option Wiring.Grammar) := do
  let environment ← Lean.getEnv
  let constantOf := fun (action : Translation.Action) ↦ do
    let constant ← (Translation.constantsOf rules action).head?
    let information ← environment.find? constant
    return Lean.mkConst constant (information.levelParams.map fun _ ↦ .zero)
  -- The type of one value and its value lie in a universe of their own, that of the types.
  let oneOf := fun (action : Translation.Action) ↦
    ((Translation.constantsOf rules action).head?).map (Lean.mkConst · [.succ .zero])
  let (some unit, some unitValue, some product, some pair, some first, some second, some zip,
      some monad) :=
      (oneOf (.type .unit), oneOf (.structural .unitValue), constantOf (.type .product),
        constantOf (.structural .pair), constantOf (.structural .first),
        constantOf (.structural .second), constantOf (.primitive .streamZip),
        constantOf (.type .identity))
    | return none
  let (some identity, some ofFunction, some series, some parallel, some feedback) :=
      (← combinatorOf rules monad .identity, ← combinatorOf rules monad .ofFunction,
        ← combinatorOf rules monad .series, ← combinatorOf rules monad .parallel,
        ← combinatorOf rules monad .feedback)
    | return none
  let (some rational, some stream, some cons, some constant, some behaviorInformation) :=
      (constantOf (.type .rational), constantOf (.type .stream),
        constantOf (.primitive .streamCons), constantOf (.primitive .streamConst),
        environment.find? behavior)
    | return none
  let (some boolean, some booleanTrue, some booleanFalse) :=
      (constantOf (.type .boolean), constantOf (.primitive .booleanTrue),
        constantOf (.primitive .booleanFalse))
    | return none
  let natural := Lean.mkConst ``Nat
  -- The numeral and the negation take the instances that Lean synthesizes at the rational numbers.
  let numeral ← Lean.Meta.withLocalDeclD `value natural fun value ↦ do
    let instance_ ← Lean.Meta.synthInstance (Lean.mkApp2 (Lean.mkConst ``OfNat [.zero]) rational
      value)
    Lean.Meta.mkLambdaFVars #[value]
      (Lean.mkApp3 (Lean.mkConst ``OfNat.ofNat [.zero]) rational value instance_)
  let negate ← Lean.Meta.withLocalDeclD `value rational fun value ↦ do
    let instance_ ← Lean.Meta.synthInstance (Lean.mkApp (Lean.mkConst ``Neg [.zero]) rational)
    Lean.Meta.mkLambdaFVars #[value]
      (Lean.mkApp3 (Lean.mkConst ``Neg.neg [.zero]) rational instance_ value)
  let fraction ← Lean.Meta.withLocalDeclD `numerator natural fun numerator ↦
    Lean.Meta.withLocalDeclD `denominator natural fun denominator ↦
      Lean.Meta.mkLambdaFVars #[numerator, denominator] (Lean.mkApp2 (Lean.mkConst ``mkRat)
        (Lean.mkApp (Lean.mkConst ``Int.ofNat) numerator) denominator)
  return some {
    unit := unit
    unitValue := unitValue
    product := product
    pair := pair
    first := first
    second := second
    zip := zip
    identity := identity
    ofFunction := ofFunction
    series := series
    parallel := parallel
    feedback := feedback
    behavior := Lean.mkConst behavior (behaviorInformation.levelParams.map fun _ ↦ .zero)
    rational
    natural := numeral
    negate
    fraction
    stream
    cons
    constant
    boolean
    booleanTrue
    booleanFalse }

end Translator.Palette

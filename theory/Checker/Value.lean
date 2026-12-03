/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Lean.Data.Json.Basic

meta import Mathlib.Init -- shake: keep

/-!
# Value

The module defines a value that a box of a design takes for a parameter in place of a text of
Lean, and that the kernel of Lean computes for the outputs of a diagram of signals: a rational
number by its numerator and its denominator, a boolean, a pair of two values, and the stream of the
inputs of a diagram, which opens with values and goes on with one value forever. The module defines
as well the JSON of a value, which the editor writes into the design file and reads from the answer
of the checker: an object of the numerator and the denominator as strings of decimal digits,
{lit}`true` or {lit}`false`, an object of the first and the second value, and an object of the
opening values and the value that goes on.

## Implementation Notes

The numerator and the denominator are strings in JSON, as a number of JavaScript holds an integer
exactly only up to {lit}`2 ^ 53`, while a rational number of Lean has no bound.

The reading of the JSON of a value takes fuel, a step for every level of the value, so it ends on
every text, and refuses a value nested deeper than its fuel.
-/

public section

namespace Translator

/-- A value of a parameter of a box, or of an output of a diagram of signals. -/
inductive Value where
  /-- A rational number by its numerator and its denominator. -/
  | rational (numerator : Int) (denominator : Nat)
  /-- A boolean. -/
  | boolean (value : Bool)
  /-- A pair of two values. -/
  | pair (first second : Value)
  /-- A stream that opens with values and goes on with one value forever. -/
  | stream (opening : List Value) (rest : Value)
  deriving Repr, BEq, Inhabited

/-- The number of levels of a value that the reading of its JSON reads at most. -/
def Value.depth : Nat := 64

/-- Gives the value that an object of JSON holds, reading at most as many levels as the fuel, or
refuses with the reason where it holds none. -/
def Value.ofJson : Nat → Lean.Json → Except String Value
  | 0, _ => throw s!"a value is nested deeper than {Value.depth} levels"
  | _ + 1, .bool value => pure (.boolean value)
  | fuel + 1, json =>
    match json.getObjVal? "numerator", json.getObjVal? "denominator", json.getObjVal? "first",
        json.getObjVal? "second", json.getObjVal? "opening", json.getObjVal? "rest" with
    | .ok (.str numerator), .ok (.str denominator), _, _, _, _ =>
      match numerator.toInt?, denominator.toNat? with
      | some numerator, some (denominator + 1) => pure (.rational numerator (denominator + 1))
      | _, _ => throw "a rational number takes an integer numerator and a positive denominator, \
          each as a string of decimal digits"
    | _, _, .ok first, .ok second, _, _ =>
      return .pair (← Value.ofJson fuel first) (← Value.ofJson fuel second)
    | _, _, _, _, .ok (.arr opening), .ok rest =>
      return .stream (← opening.toList.mapM (Value.ofJson fuel)) (← Value.ofJson fuel rest)
    | _, _, _, _, _, _ => throw "a value is a rational number, a boolean, a pair, or a stream"

/-- Gives the JSON of a value. -/
def Value.toJson : Value → Lean.Json
  | .rational numerator denominator =>
    .mkObj [("numerator", .str (toString numerator)), ("denominator", .str (toString denominator))]
  | .boolean value => .bool value
  | .pair first second => .mkObj [("first", first.toJson), ("second", second.toJson)]
  | .stream opening rest =>
    .mkObj [("opening", .arr (opening.map Value.toJson).toArray), ("rest", rest.toJson)]

end Translator

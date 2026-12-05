/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Palette.Operation

import Mathlib.Order.SymmDiff

/-!
# Operations

The module lists the operations of the palette of the editor in the order of the palette: the
operations of the field of the rational numbers as Mathlib states them, the addition, the
subtraction, the multiplication, and the division, those of their order, the minimum and the
maximum, the decided comparisons of two rational numbers, whether the first is less than the
second, at most the second, or equal to it, the operations of the Boolean algebra of the booleans,
the conjunction, the disjunction, and the negation, and the material implication, the exclusive or,
the equivalence, and the difference, the Heyting implication, the symmetric difference, the
bi-implication, and the difference of Mathlib, and the choice of one of two rational numbers by a
boolean, {name}`cond`. An operation whose box a module of its own under {lit}`Workspace.Box` states,
as the negation does, applies the declaration of that module, which the palette names rather than
imports, as the palette imports no mathematical module.
-/

public section

namespace Translator.Palette

/-- The operations that the palette offers, in the order of the palette. -/
def operations : List Operation :=
  let two := [("first", Operand.rational), ("second", Operand.rational)]
  let both := [("first", Operand.boolean), ("second", Operand.boolean)]
  let applied := Operation.applied
  let decided := Operation.decided
  [{ name := "add", category := .field, ports := two, value := .rational,
      description := "The sum of two rational numbers, the addition of their field.",
      body := applied ``HAdd.hAdd },
    { name := "subtract", category := .field, ports := two, value := .rational,
      description := "The difference of two rational numbers, the subtraction of their field.",
      body := applied ``HSub.hSub },
    { name := "multiply", category := .field, ports := two, value := .rational,
      description := "The product of two rational numbers, the multiplication of their field.",
      body := applied ``HMul.hMul },
    { name := "divide", category := .field, ports := two, value := .rational,
      description := "The quotient of two rational numbers, the division of their field, which is \
        0 where the divisor is 0.",
      body := applied ``HDiv.hDiv },
    { name := "minimum", category := .order, ports := two, value := .rational,
      description := "The lesser of two rational numbers, the minimum of their order.",
      body := applied ``Min.min },
    { name := "maximum", category := .order, ports := two, value := .rational,
      description := "The greater of two rational numbers, the maximum of their order.",
      body := applied ``Max.max },
    { name := "lessThan", category := .order, ports := two, value := .boolean,
      description := "Whether the first rational number is less than the second.",
      body := decided ``LT.lt },
    { name := "atMost", category := .order, ports := two, value := .boolean,
      description := "Whether the first rational number is at most the second.",
      body := decided ``LE.le },
    { name := "equal", category := .order, ports := two, value := .boolean,
      description := "Whether two rational numbers are equal.",
      body := decided ``Eq },
    { name := "and", category := .booleanAlgebra, ports := both, value := .boolean,
      description := "Whether both booleans hold, their conjunction.",
      body := applied ``Min.min },
    { name := "or", category := .booleanAlgebra, ports := both, value := .boolean,
      description := "Whether either boolean holds, their disjunction.",
      body := applied ``Max.max },
    -- The negation is the box of the complement in a module of its own,
    -- {lit}`Workspace.Box.complement`, which the palette names rather than imports, as it names
    -- every declaration of the theory, and which the rules of the translator bring into the
    -- environment the program runs in.
    { name := "not", category := .booleanAlgebra, ports := [("value", .boolean)],
      value := .boolean,
      description := "Whether a boolean does not hold, its negation.",
      body := applied `Workspace.Box.complement },
    { name := "implies", category := .booleanAlgebra, ports := both, value := .boolean,
      description := "Whether the first boolean implies the second, their material implication.",
      body := applied ``HImp.himp },
    { name := "exclusiveOr", category := .booleanAlgebra, ports := both, value := .boolean,
      description := "Whether exactly one of the booleans holds, their exclusive or.",
      body := applied ``symmDiff },
    { name := "equivalent", category := .booleanAlgebra, ports := both, value := .boolean,
      description := "Whether the booleans both hold or neither does, their equivalence.",
      body := applied ``bihimp },
    { name := "difference", category := .booleanAlgebra, ports := both, value := .boolean,
      description := "Whether the first boolean holds and the second does not, their difference.",
      body := applied ``SDiff.sdiff },
    { name := "if", category := .conditional
      ports := [("condition", .boolean), ("then", .rational), ("otherwise", .rational)]
      value := .rational,
      description := "The first of two rational numbers where a condition holds, and the second \
        where it does not.",
      body := applied ``cond }]

end Translator.Palette

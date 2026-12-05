/-
Copyright (c) 2026 Filip Falcon. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Filip Falcon
-/
module

public import Palette.Operation

/-!
# Operations

The module lists the operations of the palette of the editor in the order of the palette, each by
the box of {lit}`Workspace.Box` that states it in a module of its own: the addition, the
subtraction, the multiplication, and the division of the field of the rational numbers, the minimum
and the maximum of their order, the decided comparisons of two rational numbers, whether the first
is less than the second, at most the second, or equal to it, the conjunction, the disjunction, the
negation, the material implication, the exclusive or, the equivalence, and the difference of the
Boolean algebra of the booleans, and the choice of one of two rational numbers by a boolean. Every
operation takes everything but its place in the palette from the declaration of its box, which the
palette names rather than imports, as the palette imports no mathematical module.
-/

public section

namespace Translator.Palette

/-- The boxes of the operations that the palette offers, in the order of the palette, which the
programs bring into the environment they run in. -/
def boxes : List Lean.Name := [
  `Workspace.Box.Field.add,
  `Workspace.Box.Field.subtract,
  `Workspace.Box.Field.multiply,
  `Workspace.Box.Field.divide,
  `Workspace.Box.LinearOrder.minimum,
  `Workspace.Box.LinearOrder.maximum,
  `Workspace.Box.LinearOrder.lessThan,
  `Workspace.Box.LinearOrder.atMost,
  `Workspace.Box.LinearOrder.equal,
  `Workspace.Box.BooleanAlgebra.and,
  `Workspace.Box.BooleanAlgebra.or,
  `Workspace.Box.BooleanAlgebra.not,
  `Workspace.Box.BooleanAlgebra.implies,
  `Workspace.Box.BooleanAlgebra.exclusiveOr,
  `Workspace.Box.BooleanAlgebra.equivalent,
  `Workspace.Box.BooleanAlgebra.difference,
  `Workspace.Box.Bool.«if»]

/-- Gives the operations that the palette offers, in the order of the palette, or fails where the
declaration of a box is missing from the environment. -/
def operations : Lean.MetaM (List Operation) :=
  boxes.mapM Operation.ofBox

end Translator.Palette
